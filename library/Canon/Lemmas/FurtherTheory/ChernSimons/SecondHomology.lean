/-
The second smooth homology of a compact simply connected Lie group vanishes.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology.Contraction
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology.WallDimension
import Canon.Lemmas.Geometry.Manifold.OpenRestrict
import Canon.Lemmas.Geometry.Manifold.SimplexCollapse
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.LowDimensionalTopology.Witten.CompactModel
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.Manifold.LieGroupModel
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# The second homology of a compact simply connected Lie group

Every smooth two-cycle of a compact simply connected Lie group bounds.  The triangles of the cycle
are moved by a left translation off the conjugates of the torus points at which a root has the value
one, which have codimension three; the complement of these contracts to the identity inside the
group.  The singular chain found in this way is replaced by a smooth one.

## Main results

* `FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected`
-/

open AlgebraicTopology CategoryTheory LieStrata Manifold Set Simplicial TopologicalSpace
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.SecondHomology

section Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A singular two-cycle of a point vanishes. -/
theorem eq_zero_of_singularChainBoundary_eq_zero {c : singularChain PUnit 2}
    (hc : singularChainBoundary PUnit 2 c = 0) : c = 0 := by
  have hsub : ∀ n : ℕ, Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit)) _⦋n⦌) := fun n =>
    (TopCat.toSSetObjEquiv (TopCat.of PUnit) _).injective.subsingleton
  have := hsub 1
  have := hsub 2
  refine Finsupp.ext fun σ => ?_
  obtain ⟨m, rfl⟩ : ∃ m, c = Finsupp.single σ m :=
    ⟨c σ, Finsupp.ext fun τ => by rw [Subsingleton.elim τ σ, Finsupp.single_eq_same]⟩
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three] at hc
  have h := DFunLike.congr_fun hc ((TopCat.toSSet.obj (TopCat.of PUnit)).δ 0 σ)
  simpa [Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of PUnit)).δ 1 σ)
    ((TopCat.toSSet.obj (TopCat.of PUnit)).δ 0 σ),
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of PUnit)).δ 2 σ)
    ((TopCat.toSSet.obj (TopCat.of PUnit)).δ 0 σ)] using h

/-- The image of a singular two-cycle under the end of a homotopy that starts at a constant map
bounds. -/
theorem exists_singularChainBoundary_eq_push (K : C(unitInterval × X, Y)) {y : Y}
    (h0 : ∀ x, K (0, x) = y) {c : singularChain X 2} (hc : singularChainBoundary X 2 c = 0) :
    ∃ w, singularChainBoundary Y 3 w = singularChainPush 2 (homotopySlice K 1) c := by
  refine ⟨prismOperator K 2 c, ?_⟩
  have hz : singularChainPush 2 (homotopySlice K 0) c = 0 := by
    have h : homotopySlice K 0 = (ContinuousMap.const PUnit y).comp
        (ContinuousMap.const X PUnit.unit) := ContinuousMap.ext h0
    rw [h, singularChainPush_comp, eq_zero_of_singularChainBoundary_eq_zero
      ((singularChainBoundary_singularChainPush 2 _ c).trans (by rw [hc, map_zero])), map_zero]
  refine (singularChainBoundary_prismOperator_succ K 1 c).trans ?_
  rw [hc, map_zero, hz, sub_zero, sub_zero]

end Singular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [SimplyConnectedSpace G]

variable (I G) in
/-- A compact simply connected Lie group has an open set that contracts to the identity inside the
group and into which finitely many smooth triangles can be moved by a left translation. -/
theorem exists_contractible_opens :
    ∃ (W : Opens G) (K : C(unitInterval × W, G)), (∀ g, K (0, g) = 1) ∧ (∀ g, K (1, g) = g) ∧
      ∀ s : Finset (SmoothSimplex I G 2), ∃ a : G, ∀ σ ∈ s, ∀ t, a * σ.1 t ∈ W := by
  classical
  let := LieGroup.modelChartedSpace I G
  have := LieGroup.lieGroup_model I G
  obtain ⟨n, K, e, L, hL, hK, hform, -⟩ := LowDimensionalTopology.Witten.exists_compactModel E G
  obtain ⟨_, _, _, b, τ, -, -, hF⟩ := exists_isCompactFrame hform
  let M := KTheory.matrixSubmonoid K
  let ρ : G →* Matrix (Fin n) (Fin n) ℂ :=
    ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp K.subtype).comp e.toMulEquiv.toMonoidHom
  have hρc : Continuous ρ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous)
  have hρM : ∀ g, ρ g ∈ M := fun g => ⟨(e g : Matrix.unitaryGroup (Fin n) ℂ), (e g).2, rfl⟩
  let r : G → M := fun g => ⟨ρ g, hρM g⟩
  have hrc : Continuous r := hρc.subtype_mk _
  have hr : Function.Bijective r := by
    refine ⟨fun a c h => e.injective (Subtype.ext (Subtype.ext
      (congrArg (fun x : M => (x : Matrix (Fin n) (Fin n) ℂ)) h))), ?_⟩
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨e.symm ⟨u, hu⟩, Subtype.ext (congrArg (fun x : K =>
      ((x : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
      (e.apply_symm_apply ⟨u, hu⟩))⟩
  let h : G ≃ₜ M := hrc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hr)
  obtain ⟨C, hC0, hC1⟩ := exists_contraction hF
  let W : Opens G := ⟨h ⁻¹' nearSet hF, (isOpen_nearSet hF).preimage h.continuous⟩
  refine ⟨W, ⟨fun p => h.symm (C (p.1, ⟨h p.2, p.2.2⟩)), ?_⟩, fun g => ?_, fun g => ?_, fun s => ?_⟩
  · exact h.symm.continuous.comp (C.continuous.comp (continuous_fst.prodMk
      ((h.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
  · exact (congrArg h.symm (hC0 _)).trans (h.symm_apply_eq.2 (Subtype.ext (map_one ρ).symm))
  · exact (congrArg h.symm (hC1 _)).trans (h.symm_apply_apply _)
  have hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ ρ :=
    (LieGroup.contMDiff_comp_model_iff I G).1 (LieGroup.contMDiff_rep hρc)
  choose V f _ hsub hf hσf using fun σ : s => σ.1.exists_contMDiffOn_affine
  obtain ⟨g, hg, hgs⟩ := exists_forall_mul_notMem_wall hF (fun (σ : s) x => ρ (f σ x))
    (fun _ => affineSimplex 2) (fun _ => AffineSimplex.convex 2)
    (fun σ => (contMDiffOn_iff_contDiffOn.1 ((hρ.comp_contMDiffOn (hf σ)).mono (hsub σ))).of_le
      (by simp)) fun σ x _ => hρM _
  refine ⟨h.symm ⟨g, hg⟩, fun σ hσ t α hα h1 => ?_⟩
  have ht : Fin.tail t.1 ∈ affineSimplex 2 :=
    mem_affineSimplex_iff_barycentric.2 (by rw [barycentric_tail t.2.2]; exact t.2)
  obtain ⟨k, hk, hkg⟩ := hF.exists_conj_alcovePoint (h (h.symm ⟨g, hg⟩ * σ.1 t))
  refine hgs ⟨σ, hσ⟩ _ ht α hα k hk _ h1 (hkg.trans ?_)
  have h2 : σ.1 t = f ⟨σ, hσ⟩ (Fin.tail t.1) := by
    rw [← hσf ⟨σ, hσ⟩ _ ht, σ.affine_of_mem ht]
    exact congrArg σ.1 (Subtype.ext (barycentric_tail t.2.2).symm)
  rw [← h2]
  exact (map_mul ρ _ _).trans (congrArg (· * ρ (σ.1 t))
    (congrArg (fun x : M => (x : Matrix (Fin n) (Fin n) ℂ)) (h.apply_symm_apply ⟨g, hg⟩)))

omit [SimplyConnectedSpace G] in
variable (I G) in
/-- A compact Lie group is a smooth retract of an open subset of a Euclidean space. -/
theorem exists_retraction :
    ∃ (N : ℕ) (i : G → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → G), ContMDiff I (𝓡 N) ∞ i ∧ IsOpen U ∧
        ContMDiffOn (𝓡 N) I ∞ r U ∧ (∀ x, i x ∈ U) ∧ ∀ x, r (i x) = x := by
  have := LieGroup.boundarylessManifold I G
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, E) (𝓡 (Module.finrank ℝ E)) ∞ ψ ψ.source :=
    L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have hsrc : ∀ x : OverVectorSpace I G, chartAt E x x ∈ ψ.source := fun _ => mem_univ _
  have := ModelChange.isManifold 𝓘(ℝ, E) (𝓡 (Module.finrank ℝ E)) hψ hψ' _ hsrc
  let Φ := (OverVectorSpace.diffeomorph I G ∞).trans
    (ModelChange.diffeomorph 𝓘(ℝ, E) (𝓡 (Module.finrank ℝ E)) hψ hψ' _ hsrc)
  have := Φ.toHomeomorph.compactSpace
  have := Φ.toHomeomorph.t2Space
  have : Nonempty (ModelChange ψ (OverVectorSpace I G) hsrc) := ⟨Φ 1⟩
  obtain ⟨N, i, U, r, hi, hU, hr, hiU, hri⟩ := exists_smooth_retraction
    (n := Module.finrank ℝ E) (M := ModelChange ψ (OverVectorSpace I G) hsrc)
  exact ⟨N, i ∘ Φ, U, Φ.symm ∘ r, hi.comp Φ.contMDiff, hU, Φ.symm.contMDiff.comp_contMDiffOn hr,
    fun _ => hiU _, fun x => (congrArg Φ.symm (hri (Φ x))).trans (Φ.symm_apply_apply x)⟩

/-- **The second homology of a compact simply connected Lie group vanishes**: every smooth two-cycle
bounds. -/
theorem exists_chainBoundary_eq_of_simplyConnected (u : SmoothSimplex I G 2 →₀ ℤ)
    (hu : chainBoundary 1 u = 0) :
    ∃ c : SmoothSimplex I G 3 →₀ ℤ, chainBoundary 2 c = u := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨N, i, U, r, hi, hU, hr, hiU, hri⟩ := exists_retraction I G
  obtain ⟨W, K, hK0, hK1, hW⟩ := exists_contractible_opens I G
  obtain ⟨a, ha⟩ := hW u.support
  have hmul : ContMDiff I I ∞ fun g : G => a * g := contMDiff_mul_left
  obtain ⟨d, hd, hd0⟩ := exists_pushChain_subtypeVal_eq (W := W) (c := pushChain hmul 2 u) (k := 1)
    fun σ hσ t => by
      classical
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
      exact ha τ hτ t
  obtain ⟨w, hw⟩ := exists_singularChainBoundary_eq_push K hK0 (c := toSingularChain 2 d) (by
    rw [singularChainBoundary_toSingularChain, hd0 (by rw [chainBoundary_pushChain, hu, map_zero]),
      map_zero])
  obtain ⟨γ⟩ : Joined (1 : G) a := PathConnectedSpace.joined 1 a
  let T : C(unitInterval × G, G) :=
    ⟨fun p => γ p.1 * p.2, (γ.continuous.comp continuous_fst).mul continuous_snd⟩
  have hT0 : homotopySlice T 0 = ContinuousMap.id G := ContinuousMap.ext fun g => by
    show γ 0 * g = g
    rw [γ.source, one_mul]
  have hT1 : homotopySlice T 1 = ⟨fun g => a * g, hmul.continuous⟩ := ContinuousMap.ext fun g => by
    show γ 1 * g = a * g
    rw [γ.target]
  have hK : homotopySlice K 1 = ⟨Subtype.val, (contMDiff_subtype_val (I := I) (n := ∞)
    (U := W)).continuous⟩ := ContinuousMap.ext hK1
  have hT := singularChainBoundary_prismOperator_succ T 1 (toSingularChain 2 u)
  rw [singularChainBoundary_toSingularChain, hu, map_zero, map_zero, sub_zero, hT0, hT1,
    ← toSingularChain_pushChain hmul, ← hd, toSingularChain_pushChain, ← hK, ← hw,
    singularChainPush_id] at hT
  refine exists_chainBoundary_eq_of_singularChainBoundary_eq hi hU hr hiU hri
    (w := w - prismOperator T 2 (toSingularChain 2 u)) ?_
  rw [map_sub, hT, sub_sub_cancel]

end FurtherTheory.SecondHomology
