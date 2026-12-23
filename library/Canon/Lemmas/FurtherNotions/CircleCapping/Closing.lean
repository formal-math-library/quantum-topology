/-
Annuli of a surface with ends and of the capped surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing

/-!
# Annuli in a capped surface

A surface with ends is a part of a capped surface. Its components are the components of the capped
surface without half discs, and annuli at its ends are annuli of the capped surface and conversely.

## Main definitions

* `FurtherNotions.CircleCapping.IsClosing`: the surface as a part of the capped surface.

## Main results

* `FurtherNotions.CircleCapping.IsAnnuli.map`
* `FurtherNotions.CircleCapping.IsAnnuli.exists_lift`: annuli of the capped surface in the surface.
* `FurtherNotions.CircleCapping.IsAnnuli.exists_of_isEnds`: annuli are annuli of other wide ends.
-/

open Set Filter Function Topology Manifold OpenClosedTFT StatementNotions.OpenModuli
open scoped ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

/-- An embedding carries a component of a space to a component, if the latter lies in its range. -/
theorem image_connectedComponent_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {x : X} (h : connectedComponent (f x) ⊆ range f) :
    f '' connectedComponent x = connectedComponent (f x) := by
  refine (hf.continuous.image_connectedComponent_subset x).antisymm ?_
  have h1 : f '' (f ⁻¹' connectedComponent (f x)) = connectedComponent (f x) := by
    rw [image_preimage_eq_inter_range, inter_eq_left.2 h]
  rw [← h1]
  exact image_mono ((hf.isInducing.isPreconnected_image.1
    (h1.symm ▸ isPreconnected_connectedComponent)).subset_connectedComponent mem_connectedComponent)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type}

/-- A surface with ends is a capped surface without the half discs of radius `1`. -/
structure IsClosing (o : Manifold.Orientation (𝓡∂ 2) S) (e : ι → EuclideanHalfSpace 2 → S) (r : ℝ)
    (M : CappedSurface ι) (j : S → M.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j
  injective : Injective j
  preserves : o.Preserves M.orientation j
  range_eq : range j = M.opened
  apply_end : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ r → j (e i z) = M.cap i z

variable {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} {r t : ℝ}
  {M : CappedSurface ι} {j : S → M.carrier}

namespace IsClosing

theorem isOpenEmbedding (h : IsClosing o e r M j) : IsOpenEmbedding j :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- The points of a half plane chart outside the half disc of radius `1` belong to the surface. -/
theorem cap_mem_range_iff (h : IsClosing o e r M j) {i : ι} {y : EuclideanHalfSpace 2} :
    M.cap i y ∈ range j ↔ 1 < ‖y.1‖ := by
  rw [h.range_eq, CappedSurface.opened, mem_compl_iff, mem_iUnion, ← not_le]
  refine not_congr ⟨fun ⟨i', y', hy', h'⟩ => ?_, fun hy => ⟨i, y, hy, rfl⟩⟩
  obtain rfl : i' = i := by
    by_contra hi
    exact disjoint_left.1 (M.disjoint_cap hi) ⟨y', h'⟩ ⟨y, rfl⟩
  exact M.injective_cap i' h' ▸ hy'

/-- The half discs are the ends. -/
theorem preimage_discs (h : IsClosing o e r M j) (ht : t ≤ r) :
    j ⁻¹' discs M t = ⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < t} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
    have h1 := h.cap_mem_range_iff.1 ⟨x, hyx.symm⟩
    refine mem_iUnion.2 ⟨i, y, ⟨h1, hy⟩, h.injective ?_⟩
    rw [h.apply_end i y h1 ((show ‖y.1‖ < t from hy).le.trans ht), hyx]
  · intro hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, z, hz.2, (h.apply_end i z hz.1 (hz.2.le.trans ht)).symm⟩

/-- The complement of the surface lies in the half discs. -/
theorem compl_range_subset (h : IsClosing o e r M j) (ht : 1 < t) {K : Set M.carrier}
    (hK : discs M t ⊆ K) : (range j)ᶜ ⊆ interior K := by
  have h1 : IsOpen (discs M t) := isOpen_iUnion fun i =>
    (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_subtype_val.norm continuous_const)
  refine Subset.trans ?_ (interior_maximal hK h1)
  rw [h.range_eq, CappedSurface.opened, compl_compl]
  exact iUnion_mono fun i => image_mono fun y hy => (show ‖y.1‖ ≤ 1 from hy).trans_lt ht

/-- A component of the capped surface without half discs is a component of the surface. -/
theorem exists_image_connectedComponent (h : IsClosing o e r M j) (x : M.carrier) :
    (∃ i, M.cap i ((𝓡∂ 2).symm 0) ∈ connectedComponent x) ∨
      ∃ y, j y = x ∧ j '' connectedComponent y = connectedComponent x := by
  refine or_iff_not_imp_left.2 fun hx => ?_
  push Not at hx
  have h1 : connectedComponent x ⊆ range j := fun w hw => by
    by_contra hwj
    rw [h.range_eq, CappedSurface.opened, notMem_compl_iff] at hwj
    obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 hwj
    refine hx i ?_
    rw [connectedComponent_eq hw]
    exact (isPreconnected_range (M.isLocalDiffeomorph_cap i).contMDiff.continuous
      ).subset_connectedComponent (mem_range_self y) (mem_range_self _)
  obtain ⟨y, rfl⟩ := h1 mem_connectedComponent
  exact ⟨y, rfl, image_connectedComponent_of_subset h.isOpenEmbedding.isEmbedding h1⟩

end IsClosing

/-- Wide ends are narrower ends. -/
theorem isEnds_mono {R : ℝ} (h : IsEnds R o e) (hr : r ≤ R) : IsEnds r o e where
  isLocalDiffeomorphAt i z h1 h2 := h.isLocalDiffeomorphAt i z h1 (h2.trans_le hr)
  preservesAt i z h1 h2 := h.preservesAt i z h1 (h2.trans_le hr)
  eq_of_eq i k z w h1 h2 h3 h4 := h.eq_of_eq i k z w h1 (h2.trans_le hr) h3 (h4.trans_le hr)
  tendsto := h.tendsto
  isCompact t h1 h2 := h.isCompact t h1 (h2.trans_le hr)

variable {s : κ → ι} {R R' ρ : ℝ}

/-- Open embeddings that preserve orientation and carry ends to ends carry annuli to annuli. -/
theorem IsAnnuli.map {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [IsManifold (𝓡∂ 2) ∞ T] {o' : Manifold.Orientation (𝓡∂ 2) T} {e' : ι → EuclideanHalfSpace 2 → T}
    {g : κ → EuclideanHalfSpace 2 → S} (hg : IsAnnuli o R ρ e s g) {j : S → T}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hjo : o.Preserves o' j)
    (h : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ r → j (e i z) = e' i z) (hr : 8 ≤ r) (hR : R' ≤ R)
    (hR' : R' ≤ r) : IsAnnuli o' R' ρ e' s fun k => j ∘ g k where
  isLocalDiffeomorphAt k x hx := IsLocalDiffeomorphAt.comp _ _ (hg.isLocalDiffeomorphAt k x hx)
    (hj _)
  preservesAt k x hx := (hjo _).comp (hg.preservesAt k x hx) ((hj _).mdifferentiableAt (by simp))
    ((hg.isLocalDiffeomorphAt k x hx).mdifferentiableAt (by simp))
  eq_of_eq k k' x hx x' hx' hxx' := hg.eq_of_eq k k' x hx x' hx' (hji hxx')
  eq_end k z hz hz' := (congrArg j (hg.eq_end k z hz hz')).trans (h _ z hz (hz'.trans hr))
  ne_end k x hx i hi z hz hz' hxz := hg.ne_end k x hx i hi z hz (hz'.trans_le hR)
    (hji (hxz.trans (h i z hz (hz'.le.trans hR')).symm))

/-- Annuli of the capped surface are annuli of the surface, if they lie in it. -/
theorem IsAnnuli.exists_lift {g : κ → EuclideanHalfSpace 2 → M.carrier}
    (hg : IsAnnuli M.orientation R ρ M.cap s g) (hg' : ∀ k, ∀ x ∈ annulus ρ, g k x ∈ M.opened)
    (h : IsClosing o e r M j) (hr : 8 ≤ r) (hR : R' ≤ R) (hR' : R' ≤ r)
    (hρ : ρ < 11) : ∃ f : κ → EuclideanHalfSpace 2 → S, IsAnnuli o R' ρ e s f ∧
      ∀ k, ∀ x ∈ annulus ρ, j (f k x) = g k x := by
  have h1 : ∀ k x, ∃ y, x ∈ annulus ρ → j y = g k x := fun k x => by
    by_cases hx : x ∈ annulus ρ
    · obtain ⟨y, hy⟩ := h.range_eq.ge (hg' k x hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨e (s k) x, fun h => absurd h hx⟩
  choose f hf using h1
  have hev : ∀ k, ∀ x ∈ annulus ρ, g k =ᶠ[𝓝 x] j ∘ f k := fun k x hx => by
    filter_upwards [(isOpen_annulus ρ).mem_nhds hx] with y hy using (hf k y hy).symm
  have hl : ∀ k, ∀ x ∈ annulus ρ, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f k) x := fun k x hx =>
    isLocalDiffeomorphAt_of_comp_left h.injective (h.isLocalDiffeomorph _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hg.isLocalDiffeomorphAt k x hx) (hev k x hx))
  refine ⟨f, ⟨hl, fun k x hx => ?_, fun k k' x hx x' hx' hxx' => ?_, fun k z hz hz' => ?_,
    fun k x hx i hi z hz hz' hxz => ?_⟩, hf⟩
  · exact .of_comp_left (h.preserves _)
      ((hg.preservesAt k x hx).congr_of_eventuallyEq (hev k x hx))
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hl k x hx).mdifferentiableAt (by simp))
  · exact hg.eq_of_eq k k' x hx x' hx' (by rw [← hf k x hx, hxx', hf k' x' hx'])
  · refine h.injective ?_
    rw [hf k _ (dilate_halfTurn_mem hρ hz hz'), h.apply_end _ z hz (hz'.trans hr)]
    exact hg.eq_end k z hz hz'
  · exact hg.ne_end k x hx i hi z hz (hz'.trans_le hR)
      (by rw [← hf k x hx, hxz, h.apply_end i z hz (hz'.le.trans hR')])

section Change

variable [T2Space S] {o' : Manifold.Orientation (𝓡∂ 2) S} {e' : ι → EuclideanHalfSpace 2 → S}
  {g : κ → EuclideanHalfSpace 2 → S}

/-- Wide ends that agree up to radius `8` agree at radius `8`. -/
theorem eq_end_of_le (he : IsEnds R o e) (hR : 8 < R) (he' : IsEnds R' o' e') (hR' : 8 < R')
    (h : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → e i z = e' i z) (i : ι) {z : EuclideanHalfSpace 2}
    (hz : 1 < ‖z.1‖) (hz' : ‖z.1‖ ≤ 8) : e i z = e' i z := by
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨|t| • z.1, mul_nonneg (abs_nonneg t) z.2⟩
  have hγ : Continuous γ := by fun_prop
  have hγ1 : γ 1 = z := Subtype.ext (by simp [γ])
  have hn : ∀ t, ‖(γ t).1‖ = |t| * ‖z.1‖ := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_abs]
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), e i (γ t) = e' i (γ t) := by
    have h2 : ∀ᶠ t in 𝓝 (1 : ℝ), 1 < ‖(γ t).1‖ :=
      (continuous_subtype_val.norm.comp hγ).continuousAt.eventually_const_lt
        (by rwa [comp_apply, hγ1])
    filter_upwards [nhdsWithin_le_nhds h2, Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht ht'
    refine h i _ ht ?_
    rw [hn, abs_of_pos ht'.1]
    nlinarith [ht'.2]
  have hc : ∀ {f : EuclideanHalfSpace 2 → S}, ContinuousAt f z →
      Tendsto (fun t => f (γ t)) (𝓝[<] 1) (𝓝 (f z)) := fun {f} hf => by
    have h2 : ContinuousAt (f ∘ γ) 1 := ContinuousAt.comp (by rwa [hγ1]) hγ.continuousAt
    have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [comp_apply, hγ1] at h3
  exact tendsto_nhds_unique ((hc (he.isLocalDiffeomorphAt i z hz
    (hz'.trans_lt hR)).contMDiffAt.continuousAt).congr' h1)
    (hc (he'.isLocalDiffeomorphAt i z hz (hz'.trans_lt hR')).contMDiffAt.continuousAt)

/-- Annuli are annuli of other wide ends. -/
theorem IsAnnuli.exists_of_isEnds [Finite ι] (hg : IsAnnuli o' R' ρ e' s g) (hρ : ρ < 11)
    (he : IsEnds R o e) (hR : 8 < R) (he' : IsEnds R' o' e') (hR' : 8 < R')
    (h : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → e i z = e' i z) :
    ∃ t > 8, t ≤ R ∧ IsAnnuli o t ρ e s g := by
  have h8 := fun i z => eq_end_of_le (z := z) he hR he' hR' h i
  have hn : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1‖ := continuous_subtype_val.norm
  -- the other ends
  obtain ⟨t, ht, htR, hte⟩ : ∃ t > 8, t ≤ R ∧ ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < t →
      e i z ∈ e' i '' {w | 1 < ‖w.1‖ ∧ ‖w.1‖ < R'} := by
    have hcl : IsClosedMap fun z : EuclideanHalfSpace 2 => ‖z.1‖ := by
      refine (isProperMap_iff_isCompact_preimage.2 ⟨hn, fun K hK => ?_⟩).isClosedMap
      obtain ⟨b, hb⟩ := hK.bddAbove
      exact (CappedSurface.isCompact_halfPlane b).of_isClosed_subset (hK.isClosed.preimage hn)
        fun z hz => hb hz
    have h1 := hcl.eventually_nhds_fiber 8
      (p := fun z => ∀ i, e i z ∈ e' i '' {w | 1 < ‖w.1‖ ∧ ‖w.1‖ < R'})
      fun z hz => eventually_all.2 fun i => ?_
    · obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨min (8 + ε) R, lt_min (by linarith) hR, min_le_right _ _, fun i z hz hz' => ?_⟩
      rcases le_or_gt ‖z.1‖ 8 with h3 | h3
      · exact ⟨z, ⟨hz, h3.trans_lt hR'⟩, (h8 i z hz h3).symm⟩
      · refine h2 (y := ‖z.1‖) ?_ z rfl i
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [lt_min_iff.1 hz']
    · have hz : ‖z.1‖ = 8 := hz
      have h1 : 1 < ‖z.1‖ := by rw [hz]; norm_num
      refine (he.isLocalDiffeomorphAt i z h1 (hz.trans_lt hR)).contMDiffAt.continuousAt
        (IsOpen.mem_nhds ?_ ⟨z, ⟨h1, hz.trans_lt hR'⟩, (h8 i z h1 hz.le).symm⟩)
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [← (he'.isLocalDiffeomorphAt i w hw.1 hw.2).map_nhds_eq']
      exact image_mem_map (((isOpen_lt continuous_const hn).inter
        (isOpen_lt hn continuous_const)).mem_nhds hw)
  refine ⟨t, ht, htR, hg.isLocalDiffeomorphAt, fun k x hx => ?_, hg.eq_of_eq, fun k z hz hz' => ?_,
    fun k x hx i hi z hz hz' => ?_⟩
  · obtain ⟨z, hz, hz'⟩ : ∃ z : EuclideanHalfSpace 2, 1 < ‖z.1‖ ∧ ‖z.1‖ < 8 :=
      ⟨_, (middlePoint 0).2⟩
    have hx₀ := dilate_halfTurn_mem hρ hz hz'.le
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (isPreconnected_annulus hρ) (hg.isLocalDiffeomorphAt k) hx₀ ?_ hx
    -- the orientations agree at a point of the end
    obtain ⟨A, hA, hAo⟩ := (he.preservesAt (s k) z hz (hz'.trans hR)).congr_of_eventuallyEq
      (g := e' (s k)) (by
        filter_upwards [hn.continuousAt.eventually_const_lt hz,
          hn.continuousAt.eventually_lt_const hz'] with w hw hw' using h _ w hw hw')
    obtain ⟨A', hA', hA'o⟩ := he'.preservesAt (s k) z hz (hz'.trans hR')
    obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    obtain ⟨B, hB, hBo⟩ := hg.preservesAt k _ hx₀
    refine ⟨B, hB, hBo.trans ?_⟩
    rw [hg.eq_end k z hz hz'.le]
    exact hA'o.symm.trans hAo
  · exact (hg.eq_end k z hz hz').trans (h8 _ z hz hz').symm
  · obtain ⟨w, hw, hwz⟩ := hte i z hz hz'
    exact hwz ▸ hg.ne_end k x hx i hi w hw.1 hw.2

end Change

end FurtherNotions.CircleCapping
