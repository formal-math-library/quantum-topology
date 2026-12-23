/-
Smooth Heegaard splittings carry diagrams with analytic data.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.HeegaardFloer.AnalyticOverDiagram
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.FurtherNotions.SpinAdmissible.WoundDiagram

/-!
# Diagrams with analytic data on a smooth Heegaard splitting

The surface of a smooth Heegaard splitting is diffeomorphic to a hyperelliptic curve of its genus.
On the curve lie the meridians of the two handlebodies.  An isotopy brings them to an admissible
position, and over every diagram with a complex structure there is one with analytic data.

## Main results

* `FurtherProofs.AnalyticDiagrams.exists_isSurfaceComplexStructure`: the complex structure.
* `FurtherProofs.AnalyticDiagrams.exists_meridians`: the meridians of a handlebody.
* `FurtherProofs.AnalyticDiagrams.exists_isAdmissible`: the admissible diagram.
-/

open Set Function Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Diag
  FloerAnalysis.Surgery Surface.StandardModel
open scoped Manifold ContDiff

namespace FurtherProofs.AnalyticDiagrams

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ : Set M}

/-- The surface of a smooth Heegaard splitting has a complex structure: it is diffeomorphic to a
hyperelliptic curve. -/
theorem exists_isSurfaceComplexStructure (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ ι : Hyperelliptic.Curve g → M, IsSurfaceComplexStructure o g H₁ H₂ ι := by
  have hs := h.isHeegaardSplitting
  have := hs.compactSpace
  obtain ⟨L, β, hβ, hinj, -, h1, h2, hsub⟩ := GenusBound.exists_bicollar_of_splitting
    (M := { carrier := M, orientation := o }) h
  let C : L.carrier × ℝ → M := β ∘ Prod.swap
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ) L.carrier ℝ ∞).isLocalDiffeomorph_comp_diffeomorph_iff.2 hβ
  have hCi : Injective C := hinj.comp Prod.swap_injective
  have hr : range (level C) = H₁ ∩ H₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨(h1 _).2 le_rfl, (h2 _).2 le_rfl⟩) ?_
    rintro _ hp
    obtain ⟨⟨t, x⟩, rfl, rfl⟩ := hsub hp
    exact ⟨x, rfl⟩
  have hL : Surface.IsOfType L.carrier g 0 0 := hs.isOfType_inter.of_homeomorph
    (((hC.contMDiff.continuous.comp (by fun_prop)).isClosedEmbedding
      fun x y e => congrArg Prod.fst (hCi e)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hr)).symm
  have := hL.connectedSpace
  obtain ⟨oX, hX⟩ := exists_orientation_preserves_collar L.orientation o hC
  obtain ⟨oS, hoS⟩ := exists_complexPositive_orientation (Hyperelliptic.Curve g)
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured oS oX
    (Hyperelliptic.isOfType g) hL
  have hP : (oS.prod lineOrientation).Preserves (oX.prod lineOrientation) (Prod.map Φ id) :=
    fun p => (hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
      (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
  refine ⟨_, isSurfaceComplexStructure_of_collar o hoS (oR := lineOrientation) (fun _ => rfl)
    ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC)
    (hCi.comp (Φ.injective.prodMap injective_id))
    (fun p => Manifold.Orientation.PreservesAt.comp (hX _) (hP p)
      (hC.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p))
    hs (fun p t => h1 _) (fun p t => h2 _) ?_⟩
  rw [← hr]
  rintro _ ⟨x, rfl⟩
  exact ⟨Φ.symm x, congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply x)⟩

/-- **Meridians on a complex Heegaard surface.**  A smooth handlebody with the surface as boundary
has as many disjoint smooth circles on it as its genus, with connected complement, each bounding a
disc embedded in the handlebody, of which only the rim is on the surface. -/
theorem exists_meridians {o : Manifold.Orientation (𝓡 3) M} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {ι : S → M}
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {H K : Set M} (hH : IsSmoothHandlebody g H)
    (hK : H ∩ K = frontier H) (hr : H₁ ∩ H₂ = H ∩ K) :
    ∃ a : Fin g → Circle → S, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧ IsConnected (circleSet a)ᶜ ∧
      ∀ i, ∃ D : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ H ∧
        (∀ z : Metric.closedBall (0 : ℂ) 1, D z ∈ K ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = ι (a i u) := by
  obtain ⟨f, hf, hfi, rfl⟩ := hH
  rw [IsSmoothHandlebody.frontier_eq hf hfi] at hK
  obtain ⟨_, _⟩ := h.riemannSurface_compactSpace
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  have hmem : ∀ (i : Fin g) u, standardMeridian i u ∈ carrier g := fun i u =>
    (meridianPoint_mem i (Circle.norm_coe u).le).2.2 (Circle.norm_coe u)
  have hα : ∀ i : Fin g,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (f ∘ standardMeridian i) := fun i => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
      (isSmoothEmbedding_standardMeridian i)
    have hat : ∀ u, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (standardMeridian i u) := fun u =>
      hf ⟨_, hcar (hmem i u)⟩
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨fun u => (hat u).contMDiffAt.comp u h1.contMDiffAt,
        fun u v e => h2 (hfi (hcar (hmem i u)) (hcar (hmem i v)) e), fun u => ?_⟩
    rw [mfderiv_comp u ((hat u).contMDiffAt.mdifferentiableAt (by simp))
      (h1.mdifferentiable (by simp) u),
      ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hat u) (by simp)]
    exact ((hat u).mfderivToContinuousLinearEquiv (by simp)).injective.comp (h3 u)
  choose a ha using fun (i : Fin g) u =>
    (h.range_eq.trans (hr.trans hK)).ge (mem_image_of_mem f (hmem i u))
  have hra : ∀ i, ι '' range (a i) = f '' range (standardMeridian i) := fun i => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext (ha i))
  refine ⟨a, fun i => PointedDiagram.isSmoothEmbedding_lift h (ha i) (hα i), fun i j hij => ?_, ?_,
    fun i => ?_⟩
  · refine (disjoint_image_iff h.isEmbedding.injective).1 ?_
    rw [hra, hra]
    exact (disjoint_range_standardMeridian hij).image hfi
      (range_subset_iff.2 fun u => hcar (hmem i u)) (range_subset_iff.2 fun u => hcar (hmem j u))
  · have himg : ι '' (circleSet a)ᶜ =
        f '' (carrier g \ ⋃ i, range (standardMeridian (g := g) i)) := by
      rw [image_compl_eq_range_sdiff_image h.isEmbedding.injective, h.range_eq, hr, hK,
        (hfi.mono hcar).image_sdiff_subset (iUnion_subset fun i => range_subset_iff.2 (hmem i)),
        circleSet, image_iUnion, image_iUnion]
      simp only [hra]
    have hcon := (isConnected_carrier_diff_meridians g).image f
      (hf.contMDiffOn.continuousOn.mono (sdiff_subset.trans hcar))
    rw [← himg] at hcon
    exact ⟨hcon.nonempty.of_image,
      h.isEmbedding.isInducing.isPreconnected_image.1 hcon.isPreconnected⟩
  · have hz : ∀ z : Metric.closedBall (0 : ℂ) 1, _ := fun z =>
      meridianPoint_mem i (mem_closedBall_zero_iff.1 z.2)
    refine ⟨fun z => f (meridianPoint i z), ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
    · refine ((hf.contMDiffOn.continuousOn.comp_continuous
        ((continuous_meridianPoint i).comp continuous_subtype_val)
        fun z => (hz z).1).isClosedEmbedding fun z w e => ?_).isEmbedding
      exact Subtype.ext (meridianPoint_injOn i z.2 w.2 (hfi (hz z).1 (hz w).1 e))
    · rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem f (hz z).1
    · refine Iff.trans ⟨fun hk => ?_, fun hq => (hK.ge (mem_image_of_mem f hq)).2⟩ (hz z).2
      obtain ⟨q, hq, e⟩ := hK.le ⟨mem_image_of_mem f (hz z).1, hk⟩
      exact hfi (hcar hq) (hz z).1 e ▸ hq
    · simp only [hzu, ha]
      rfl

/-- **Every smooth Heegaard splitting carries an admissible diagram with analytic data**, of any
genus and for each orientation of the manifold. -/
theorem exists_isAdmissible (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ D : AnalyticDiagram o, D.IsAdmissible ∧ D.genus = g ∧ D.lowerBody = H₁ ∧
      D.upperBody = H₂ := by
  obtain ⟨ι, hC⟩ := exists_isSurfaceComplexStructure o h
  obtain ⟨_, _⟩ := hC.riemannSurface_compactSpace
  have : LocallyConnectedSpace (Hyperelliptic.Curve g) := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨a, ha, had, hac, haD⟩ := exists_meridians hC h.isSmoothHandlebody_fst
    h.inter_eq_frontier_fst rfl
  obtain ⟨b, hb, hbd, hbc, hbD⟩ := exists_meridians hC h.isSmoothHandlebody_snd
    ((inter_comm _ _).trans h.inter_eq_frontier_snd) (inter_comm _ _)
  have hopen : ∀ {c : Fin g → Circle → Hyperelliptic.Curve g},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) → IsOpen (circleSet c)ᶜ := fun hc =>
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc i).isEmbedding.continuous).isClosed).isOpen_compl
  obtain ⟨z, hza, hzb⟩ := ((dense_compl_iUnion_range (isCurveFamily_of_isSmoothEmbedding ha
    had)).inter_of_isOpen_left (dense_compl_iUnion_range (isCurveFamily_of_isSmoothEmbedding hb
    hbd)) (hopen ha)).nonempty
  have hcomp : ∀ {c : Fin g → Circle → Hyperelliptic.Curve g}, IsConnected (circleSet c)ᶜ →
      z ∉ circleSet c → ∀ x ∉ circleSet c, z ∈ connectedComponentIn (circleSet c)ᶜ x := by
    intro c hc hz x hx
    rwa [hc.isPreconnected.connectedComponentIn hx]
  obtain ⟨L, -, Φ, hΦ⟩ := Isotopy.exists_ambientIsotopy_admissible (a := fun _ : Unit => a)
    (b := {z}) (Z := {z}) (fun _ => ha) (fun _ => had) hb hbd isClosed_singleton subset_rfl
    ((Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton z)).closure_eq ▸ subset_univ _)
    (fun _ => disjoint_singleton_left.2 hza) (disjoint_singleton_left.2 hzb)
    (fun y _ => Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (hopen hb).connectedComponentIn
      isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (finite_singleton z))
    (fun _ x hx => ⟨z, rfl, hcomp hac hza x hx⟩) fun x hx => ⟨z, rfl, hcomp hbc hzb x hx⟩
  obtain ⟨hx, hadm, -⟩ := hΦ ()
  have hfix : Φ.map 1 z = z := Φ.map_eq_self 1 z (Or.inl rfl)
  have hcs : (circleSet fun i => Φ.map 1 ∘ b i)ᶜ = Φ.map 1 '' (circleSet b)ᶜ := by
    rw [image_compl_eq (f := Φ.map 1) (Φ.map 1).bijective, circleSet_comp (Φ.map 1)]
  have hzc : z ∈ (circleSet fun i => Φ.map 1 ∘ b i)ᶜ := hcs ▸ ⟨z, hzb, hfix⟩
  have hD := hC.isComplexHeegaardDiagram (k := 1) (w := fun _ => z) (a := a)
    (b := fun i => Φ.map 1 ∘ b i) ha had (fun i => (hb i).diffeomorph_comp (Φ.map 1))
    (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (Φ.map 1).injective (hbd hij))
    hx haD (fun i => hC.exists_disc_map_one Φ (hbD i)) one_pos (injective_of_subsingleton _)
    (fun _ => by rintro (hz | hz); exacts [hza hz, hzc hz])
    (fun x hx => ⟨0, hcomp hac hza x hx, fun _ _ => Subsingleton.elim _ _⟩)
    (fun x hx => ⟨0, hcomp (hcs ▸ hbc.image _ (Φ.map 1).continuous.continuousOn) hzc x hx,
      fun _ _ => Subsingleton.elim _ _⟩)
  obtain ⟨D, rfl, rfl, hD', hz⟩ := hD.exists_analyticDiagram
  refine ⟨D, ?_, congrArg Sigma.fst hD', rfl, rfl⟩
  rw [← isAdmissibleDiagram_image_iff hC.isEmbedding, image_univ, hC.range_eq, image_singleton,
    ← show _ = ι z from hz] at hadm
  exact (congrArg (fun p : (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) ×
    (Fin (n + 1 - 1) → Circle → M) => Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
      p.2.1 p.2.2 {D.inclusion D.basepoint}) hD').mpr hadm

end FurtherProofs.AnalyticDiagrams
