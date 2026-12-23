/-
Closed ribbon graphs in cubes off the graph of a cobordism.
-/
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.FreeCube
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement

/-!
# Closed ribbon graphs in free cubes

Every nonempty open set of a bordism contains a cube off a given ribbon graph, and closed ribbon
graphs drawn in disjoint cubes off the graph can be added to it.  A Reshetikhin–Turaev theory sees
each of them as its value, a scalar.

## Main results

* `FurtherNotions.FreeCubes.exists_freeCube`: there are cubes off the graph.
* `FurtherNotions.FreeCubes.exists_figure_eq_iSup`: closed ribbon graphs can be added there.
* `FurtherNotions.FreeCubes.map_eq_prod_smul_map`: they multiply the map by their values.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning DefectTQFT
open LatticeConjectures.Skein (IsSpaceChart exists_lineSquash)

noncomputable section

universe v u

namespace FurtherNotions.FreeCubes

/-! ### Cubes off a graph -/

/-- An open set with an inner point contains an oriented cube. -/
theorem exists_isOrientedCube {X Y : ClosedOrientedManifold 2} (W : BordismB X Y)
    {O : Set W.carrier} (hO : IsOpen O) {x : W.carrier} (hx : x ∈ O)
    (hxi : (𝓡∂ (2 + 1)).IsInteriorPoint x) :
    ∃ β : ℝ × ℝ × ℝ → W.carrier, IsOrientedCube W.orientation β ∧ ∀ p, β p ∈ O := by
  let U : TopologicalSpace.Opens W.carrier := ⟨O, hO⟩
  obtain ⟨i, hi, hinj⟩ := Manifold.exists_interiorBallChart (I := 𝓡∂ (2 + 1)) (M := U)
    ((Skein.isInteriorPoint_opens_iff (⟨x, hx⟩ : U)).2 hxi)
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    spaceCoord.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let f : ℝ × ℝ × ℝ → W.carrier := fun p => (i (L p)).1
  have hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f := fun p =>
    ((L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (hi _)).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ (2 + 1)) U _)
  have hfi : Function.Injective f := Subtype.val_injective.comp (hinj.comp L.injective)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) W.orientation
    (f := f) (n := ∞) (by simp) isPreconnected_univ (fun p _ => hf p) with h | h
  · exact ⟨f, ⟨hf.contMDiff, fun p => h p trivial, hfi.injOn⟩, fun p => (i (L p)).2⟩
  · have hneg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => -p) := contDiff_neg
    refine ⟨f ∘ fun p => -p, ⟨hf.contMDiff.comp hneg.contMDiff, fun p => ?_,
      (hfi.comp neg_injective).injOn⟩, fun p => (i (L (-p))).2⟩
    refine (h (-p) trivial).of_neg_right.comp ?_ ((hf _).mdifferentiableAt (by simp))
      (hneg.differentiable (by simp) p).mdifferentiableAt
    have hd : fderiv ℝ (fun p : ℝ × ℝ × ℝ => -p) p = -ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
      rw [fderiv_fun_neg, fderiv_fun_id]
    refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left
      (not_preservesAt_space_of_det3_neg ?_)
    · rw [mfderiv_eq_fderiv, hd]
      exact (neg_involutive : Function.Involutive fun p : ℝ × ℝ × ℝ => -p).bijective
    · rw [hd]
      simp [det3]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {β : ℝ × ℝ × ℝ → W.carrier}

/-- **A free cube**: every nonempty open set contains a cube off the graph. -/
theorem exists_freeCube (G : CobordismGraph W) {O : Set W.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ β : ℝ × ℝ × ℝ → W.carrier, IsOrientedCube W.orientation β ∧ β '' Icc 0 1 ⊆ O ∧
      Disjoint G.support (β '' Icc 0 1) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨Ω, hΩ, ⟨y, hy⟩, hΩt, hΩm⟩ :=
    (𝓡∂ (2 + 1)).exists_isOpen_symm_mem_interior x (hO.mem_nhds hx)
  have hopen := Manifold.isOpen_extChartAt_symm_image (I := 𝓡∂ (2 + 1)) x
    (interior_maximal hΩt hΩ) hΩ
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hG⟩ := SkeinStructure.GraphBasis.exists_notMem_support G hopen
    ⟨_, y, hy, rfl⟩ fun z ⟨y, hy, e⟩ => e ▸ (hΩm y hy).2
  obtain ⟨β, hβ, hβO⟩ := exists_isOrientedCube W (hO.inter G.isClosed_support.isOpen_compl)
    ⟨(hΩm y₀ hy₀).1, hG⟩ (hΩm y₀ hy₀).2
  exact ⟨β, hβ, image_subset_iff.2 fun p _ => (hβO p).1,
    disjoint_right.2 fun _ ⟨p, _, e⟩ => e ▸ (hβO p).2⟩

/-! ### Closed ribbon graphs added in cubes -/

/-- A closed diagram drawn in a cube is a graph without free ends. -/
theorem exists_cubeGraph (hβ : IsOrientedCube W.orientation β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W,
      T.figure = Figure.image (𝓡∂ (2 + 1)) β D.figure ∧
        ∀ h, ∀ p ∈ T.nhd, T.chart h p ∈ β '' Icc 0 1 := by
  have hD := support_subset_openCube_of_pts_eq_empty D Boundary.empty_pts Boundary.empty_pts
  have hsub : openCube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    openCube_subset_interior_cube.trans interior_subset
  let T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := openCube
      chart := fun _ => β
      isOpen_nhd := isOpen_openCube
      support_subset_nhd := inter_subset_right
      contMDiffOn_chart := fun _ => hβ.1.contMDiffOn
      injOn_chart := fun _ => hβ.2.2.mono hsub
      preservesAt_chart := fun _ p _ => hβ.2.1 p
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : T.nhd.Nonempty := ⟨((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)), by
    simp only [T, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num⟩
  refine ⟨T, ?_, fun _ p hp => ⟨p, hsub hp, rfl⟩⟩
  show ⨆ _ : T.nhd.Nonempty, _ = _
  rw [iSup_pos hne]
  refine congrArg _ (Prod.ext (Set.ext fun z => ⟨And.left, fun hz => ⟨hz, ?_⟩⟩) rfl)
  exact hD (D.fst_mem_support_of_mem_figure hz)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a cube are inner points. -/
theorem isInteriorPoint_of_isOrientedCube (hβ : IsOrientedCube W.orientation β) (p : ℝ × ℝ × ℝ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (β p) := by
  obtain ⟨A, hA, -⟩ := hβ.2.1 p
  refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    ((hβ.1 p).mdifferentiableAt (by simp)) (fun w => ?_) BoundarylessManifold.isInteriorPoint
  obtain ⟨u, hu⟩ := A.surjective w
  exact ⟨u, (hA u).symm.trans hu⟩

/-- A closed ribbon graph can be added in a cube off the graph. -/
theorem exists_figure_eq_sup (G : CobordismGraph W) (hβ : IsOrientedCube W.orientation β)
    (hG : Disjoint G.support (β '' Icc 0 1))
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ R : CobordismGraph W, R.figure = G.figure ⊔ Figure.image (𝓡∂ (2 + 1)) β E.figure := by
  obtain ⟨D, hD⟩ := E.isDrawn
  obtain ⟨G', hG', hoff⟩ := SkeinStructure.GraphBasis.exists_chart_notMem G
    (isCompact_Icc.image hβ.1.continuous).isClosed
    (by rintro _ ⟨p, -, rfl⟩; exact isInteriorPoint_of_isOrientedCube hβ p) hG
  obtain ⟨T, hT, hin⟩ := exists_cubeGraph (S := S) (S' := S') hβ D
  obtain ⟨R, h1, h2⟩ := G'.exists_union T fun h h' a ha b hb e =>
    hoff h a ha (e ▸ hin h' b hb)
  exact ⟨R, by rw [← hG', ← hD]; exact (Prod.ext h1 h2).trans (congrArg _ hT)⟩

section Family

variable {ι : Type*} {s : Finset ι} {β : ι → ℝ × ℝ × ℝ → W.carrier}
  {E : ι → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}

/-- With closed ribbon graphs added in cubes off a set, a graph off this set is still off it. -/
theorem disjoint_support_of_figure_eq {G R : CobordismGraph W}
    (hR : R.figure = G.figure ⊔ ⨆ i ∈ s, Figure.image (𝓡∂ (2 + 1)) (β i) (E i).figure)
    {K : Set W.carrier} (hG : Disjoint G.support K) (hK : ∀ i ∈ s, Disjoint (β i '' Icc 0 1) K) :
    Disjoint R.support K := by
  have hE : ∀ i, (∀ z ∈ (E i).figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ (E i).figure.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun i => by
    obtain ⟨D, hD⟩ := (E i).isDrawn
    rw [← hD]
    exact ⟨D.figure_subset_cube.1, fun w hw q =>
      interior_subset (openCube_subset_interior_cube (D.figure_subset_cube.2 w hw q))⟩
  refine disjoint_left.2 ?_
  rintro x ((hx | hx) | hx) hxK
  · rw [R.iUnion_chart_image_support_eq, hR] at hx
    have hGs : ∀ y ∈ Sigma.fst '' G.figure.1 ∪ ⋃ w ∈ G.figure.2, range w.1, y ∉ K := fun y hy =>
      disjoint_left.1 hG (Or.inl (Or.inl (G.iUnion_chart_image_support_eq ▸ hy)))
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
        mem_iUnion] at hz
      obtain hz | ⟨i, hi, z₀, hz₀, rfl⟩ := hz
      · exact hGs _ (Or.inl (mem_image_of_mem _ hz)) hxK
      · exact disjoint_left.1 (hK i hi) (mem_image_of_mem _ ((hE i).1 z₀ hz₀)) hxK
    · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
      simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
        mem_iUnion] at hw
      obtain hw | ⟨i, hi, w₀, hw₀, -, hs⟩ := hw
      · exact hGs _ (Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)) hxK
      · rw [hs.range_eq] at hx
        obtain ⟨q, rfl⟩ := hx
        exact disjoint_left.1 (hK i hi) (mem_image_of_mem _ ((hE i).2 w₀ hw₀ q)) hxK
  · exact disjoint_left.1 hG (Or.inl (Or.inr hx)) hxK
  · exact disjoint_left.1 hG (Or.inr hx) hxK

variable (s E) in
/-- **Closed ribbon graphs added in free cubes.** -/
theorem exists_figure_eq_iSup (hβ : ∀ i, IsOrientedCube W.orientation (β i))
    (hd : Pairwise (Function.onFun Disjoint fun i => β i '' Icc 0 1)) (G : CobordismGraph W)
    (hG : ∀ i, Disjoint G.support (β i '' Icc 0 1)) :
    ∃ R : CobordismGraph W,
      R.figure = G.figure ⊔ ⨆ i ∈ s, Figure.image (𝓡∂ (2 + 1)) (β i) (E i).figure := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G, by simp⟩
  | insert j s hj ih =>
    obtain ⟨R₁, h₁⟩ := ih
    obtain ⟨R, hR⟩ := exists_figure_eq_sup R₁ (hβ j) (disjoint_support_of_figure_eq h₁ (hG j)
      fun i hi => hd fun e => hj (e ▸ hi)) (E j)
    exact ⟨R, by rw [hR, h₁, Finset.iSup_insert, sup_assoc, sup_comm (⨆ i ∈ s, _)]⟩

end Family

/-! ### Their values -/

/-- A squash of the heights into the unit interval that keeps a compact part of its interior. -/
theorem exists_heightSquash {K : Set ℝ} (hK : IsCompact K) (hK' : K ⊆ Ioo 0 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∈ K, g =ᶠ[𝓝 t] id) ∧
      ∀ t, g t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hK'
  obtain ⟨σ, hσ, hd, hid, hr⟩ := exists_lineSquash hδ
  have hL : 0 < 1 + 2 * δ := by linarith
  have hσd : ∀ t, HasDerivAt (fun t => (σ ((1 + 2 * δ) * t - δ) + δ) / (1 + 2 * δ))
      (deriv σ ((1 + 2 * δ) * t - δ)) t := fun t => by
    have h1 : HasDerivAt (fun t => (1 + 2 * δ) * t - δ) (1 + 2 * δ) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 + 2 * δ)).sub_const δ
    refine (((hσ.differentiable (by simp) _).hasDerivAt.comp t h1).add_const δ
      |>.div_const (1 + 2 * δ)).congr_deriv ?_
    field_simp
  refine ⟨fun t => (σ ((1 + 2 * δ) * t - δ) + δ) / (1 + 2 * δ), by fun_prop,
    fun t => (hσd t).deriv ▸ hd _, fun t ht => ?_, fun t => ?_⟩
  · have h1 : t - δ ∈ Ioo (0 : ℝ) 1 := h (Metric.mem_cthickening_of_dist_le _ t _ _ ht (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]))
    have h2 : t + δ ∈ Ioo (0 : ℝ) 1 := h (Metric.mem_cthickening_of_dist_le _ t _ _ ht (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]))
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo δ (1 - δ) from
      ⟨by linarith [h1.1], by linarith [h2.2]⟩)] with s hs
    rw [hid _ ⟨by nlinarith [hs.1], by nlinarith [hs.2, hs.1]⟩, sub_add_cancel,
      mul_div_cancel_left₀ _ hL.ne', id]
  · obtain ⟨h1, h2⟩ := hr ((1 + 2 * δ) * t - δ)
    exact ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by linarith)⟩

/-- A closed diagram in a cube is drawn by a chart of the column over the cube that keeps the
column in this cube. -/
theorem exists_isSpaceChart_column (hβ : IsOrientedCube W.orientation β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ χ U, IsSpaceChart W.orientation χ U ∧ column ⊆ U ∧ χ '' column ⊆ β '' Icc 0 1 ∧
      Figure.image (𝓡∂ (2 + 1)) χ D.figure = Figure.image (𝓡∂ (2 + 1)) β D.figure := by
  have hD := support_subset_openCube_of_pts_eq_empty D Boundary.empty_pts Boundary.empty_pts
  obtain ⟨g, hg, hgd, hgid, hgr⟩ := exists_heightSquash
    (D.isCompact_support.image (continuous_snd.comp continuous_snd)) (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hD hp).2)
  set s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, g p.2.2)
  have hs : ContDiff ℝ ∞ s :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hg.comp contDiff_snd.snd))
  have hβd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β :=
    fun p => (hβ.1 p).mdifferentiableAt (by simp)
  have hsid : ∀ p ∈ D.support, s =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [(hgid _ ⟨p, hp, rfl⟩).comp_tendsto
      (continuous_snd.comp continuous_snd).continuousAt] with q hq
    exact Prod.ext rfl (Prod.ext rfl hq)
  have hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation (β ∘ s) p := fun p => by
    refine (hβ.2.1 (s p)).comp (preservesAt_space_of_det3_pos ?_) (hβd _)
      (hs.differentiable (by simp) p).mdifferentiableAt
    have hd := (hg.differentiable (by simp) p.2.2).hasDerivAt.hasFDerivAt
    rw [show fderiv ℝ s p = _ from (hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        (hd.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)))).fderiv]
    simpa [det3] using hgd p.2.2
  have hsc : ∀ p ∈ column, s p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    ⟨⟨hp.1.1.1, hp.1.2.1, (hgr _).1⟩, hp.1.1.2, hp.1.2.2, (hgr _).2⟩
  have hsi : Function.Injective s := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    exact Prod.ext h1 (Prod.ext h2 ((strictMono_of_deriv_pos hgd).injective h3))
  have hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (β ∘ s) := hβ.1.comp hs.contMDiff
  have hinj : InjOn (β ∘ s) column := hβ.2.2.comp hsi.injOn hsc
  obtain ⟨N, hN, hNi⟩ := hinj.exists_mem_nhdsSet isCompact_column
    (fun p _ => hχ.continuous.continuousAt) fun p _ => by
      obtain ⟨Φ, h, e⟩ := (hpos p).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (.of_forall fun q => hχ q)
      exact ⟨Φ.source, Φ.open_source.mem_nhds h, (Φ.toPartialEquiv.injOn.congr e.symm)⟩
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  refine ⟨β ∘ s, U, ⟨hU, hχ.contMDiffOn, hNi.mono hUN, fun p _ => hpos p⟩, hcU, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem β (hsc p hp)
  · rw [← Figure.image_map hβd (hs.differentiable (by simp)), Figure.map_eq_self]
    · intro z hz
      have h := hsid _ (D.fst_mem_support_of_mem_figure hz)
      exact ⟨h.self_of_nhds, h.fderiv_eq.trans fderiv_id⟩
    · exact fun w hw q => (hsid _ (D.apply_mem_support_of_mem_figure hw q)).self_of_nhds

/-- A closed diagram is not continued in the column. -/
theorem drawingColumn_figure
    (D : Diagram (C := C) (RibbonDiagramB.boundary FreeMonoidalCategory.unit)
      (RibbonDiagramB.boundary FreeMonoidalCategory.unit)) :
    RT.drawingColumn (RibbonDiagramB.boundary FreeMonoidalCategory.unit)
      (RibbonDiagramB.boundary FreeMonoidalCategory.unit) D.figure = D.figure := by
  have he : ∀ a : ℝ, ((RibbonDiagramB.boundary (C := C) FreeMonoidalCategory.unit).cylinder.map
      (shift a)).1 = ∅ := fun a => by
    simp [Boundary.cylinder, RibbonDiagramB.boundary, Boundary.empty, Figure.map]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [RT.drawingColumn, he, empty_union, union_empty, mem_ofPred_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := support_subset_openCube_of_pts_eq_empty D Boundary.empty_pts
    Boundary.empty_pts (D.fst_mem_support_of_mem_figure h)
  exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by linarith [h3.1], by linarith [h3.2]⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface}

/-- **A closed ribbon graph in a free cube is a scalar**, its value. -/
theorem map_eq_smul_map (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {β : ℝ × ℝ × ℝ → W.carrier}
    (hβ : IsOrientedCube W.orientation β)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (hE : RibbonDiagramB.eval θ E = x • 𝟙 (𝟙_ C)) {G R : CobordismGraph W}
    (hG : Disjoint G.support (β '' Icc 0 1))
    (hR : R.figure = G.figure ⊔ Figure.image (𝓡∂ (2 + 1)) β E.figure) (n : ℤ) :
    Z.map (⟨W, R, n⟩ : DecoratedCobordism S S') =
      x • Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') := by
  let E₁ : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
    RibbonDiagramB.id FreeMonoidalCategory.unit
  obtain ⟨D, hD⟩ := E.isDrawn
  obtain ⟨D₁, hD₁⟩ := E₁.isDrawn
  obtain ⟨χ, U, hχ, hcU, hcol, himg⟩ := exists_isSpaceChart_column hβ D
  have hoff : ∀ p ∈ column, χ p ∉ G.support := fun p hp h =>
    disjoint_left.1 hG h (hcol (mem_image_of_mem χ hp))
  have := FieldTheoryResults.Orbifold.Local.smul_map_eq_smul_map Z
    (RibbonDiagramB.isCentred_boundary FreeMonoidalCategory.unit)
    (RibbonDiagramB.isCentred_boundary FreeMonoidalCategory.unit) hθ hr (c₀ := 1) (c₁ := x)
    (d₀ := D) (d₁ := D₁) (fun c q hq => RibbonDiagramB.fderiv_plaque_of_figure hD c hq)
    (fun c q hq => RibbonDiagramB.fderiv_plaque_of_figure hD₁ c hq)
    ((one_smul k _).trans ((RibbonDiagramB.hasValue_presentedVal hθ.1.2 E D hD).trans
      (Eq.trans ?_ (congrArg (x • ·)
        (RibbonDiagramB.hasValue_presentedVal hθ.1.2 E₁ D₁ hD₁)).symm)))
    (W₀ := ⟨W, R, n⟩) (W₁ := ⟨W, G, n⟩) (n := n) (B := W) (rest := G.figure) hχ hcU ?_ ?_
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W, rfl,
      (BordismFigure.map_id_eq R.figure).trans ?_⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W, rfl,
      (BordismFigure.map_id_eq G.figure).trans ?_⟩
  · simpa using this
  · have key : ∀ {A : C} (e : A ≅ 𝟙_ C), e.hom ≫ (x • 𝟙 (𝟙_ C)) ≫ e.inv =
        x • (e.hom ≫ 𝟙 _ ≫ e.inv) := fun e => by rw [Linear.smul_comp, Linear.comp_smul]
    rw [hE]
    exact key (RibbonDiagramB.rowEval FreeMonoidalCategory.unit)
  · rintro z hz ⟨p, hp, e⟩
    exact hoff p (columnSlab_subset_column hp) (e ▸ (G.fst_mem_of_mem_figure hz).1)
  · rintro w hw q ⟨p, hp, e⟩
    refine hoff p hp (e ▸ Or.inl (Or.inl ?_))
    rw [G.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
  · refine hR.trans (congrArg (G.figure ⊔ ·) ?_)
    rw [drawingColumn_figure]
    exact (congrArg _ hD.symm).trans himg.symm
  · have he : E₁.figure = (∅, ∅) := by
      simp [E₁, RibbonDiagramB.figure, Boundary.cylinder, RibbonDiagramB.boundary, Boundary.empty]
    rw [drawingColumn_figure, hD₁, he, Figure.image_empty]
    exact (sup_eq_left.2 (Prod.le_def.2 ⟨empty_subset _, empty_subset _⟩)).symm

/-- **Closed ribbon graphs in free cubes are scalars**, the product of their values. -/
theorem map_eq_prod_smul_map {ι : Type*} (s : Finset ι) (Z : RTTheory k θ r)
    (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    {β : ι → ℝ × ℝ × ℝ → W.carrier} (hβ : ∀ i, IsOrientedCube W.orientation (β i))
    (hd : Pairwise (Function.onFun Disjoint fun i => β i '' Icc 0 1))
    {E : ι → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : ι → k}
    (hE : ∀ i, RibbonDiagramB.eval θ (E i) = x i • 𝟙 (𝟙_ C)) {G R : CobordismGraph W}
    (hG : ∀ i, Disjoint G.support (β i '' Icc 0 1))
    (hR : R.figure = G.figure ⊔ ⨆ i ∈ s, Figure.image (𝓡∂ (2 + 1)) (β i) (E i).figure) (n : ℤ) :
    Z.map (⟨W, R, n⟩ : DecoratedCobordism S S') =
      (∏ i ∈ s, x i) • Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    rw [Finset.prod_empty, one_smul]
    exact FieldTheoryResults.Orbifold.Local.map_eq_of_figure_map Z R G (Diffeomorph.refl _ _ _)
      (CGP.isBordismEquiv_refl W) ((BordismFigure.map_id_eq _).trans (by simpa using hR)) n
  | insert j s hj ih =>
    obtain ⟨R₁, h₁⟩ := exists_figure_eq_iSup s E hβ hd G hG
    rw [map_eq_smul_map Z hθ hr (hβ j) (hE j) (disjoint_support_of_figure_eq h₁ (hG j)
      fun i hi => hd fun e => hj (e ▸ hi)) (R := R) ?_ n, ih h₁, smul_smul, Finset.prod_insert hj]
    rw [hR, h₁, Finset.iSup_insert, sup_assoc, sup_comm (⨆ i ∈ s, _)]

end FurtherNotions.FreeCubes

end
