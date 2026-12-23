/-
Fields of length one on the bifolds of links in framed three-manifolds.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Exists
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.TangentField
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.UnitField

/-!
# Unit fields on the bifold of a link

In the coordinates of a box around a link a field tangent to the levels of the two functions has
only its first component, which the branched double cover does not change, so the field lifts
smoothly to the chart.  The lifts are carried into each other by the changes of charts, as this
holds at the free points, which are dense.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.nonempty_orbifoldField_linkAtlas`: from a global frame a field of
  length one for every metric on the atlas of boxes.
* `GaugeAnalysis.TwistedLinkAtlas.exists_bifold_field`: a link in a framed manifold has a positive
  atlas on which every metric has such a field.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}

section Coordinates

variable {φ : OpenPartialHomeomorph Y (Coord 3)} {V : (y : Y) → TangentSpace (𝓡 3) y}

variable (φ V) in
/-- The components of a field in coordinates. -/
def fieldCoord (r : Coord 3) : Coord 3 :=
  mfderiv (𝓡 3) (𝓡 3) φ (φ.symm r) (V (φ.symm r))

theorem contDiffOn_fieldCoord (hφ : IsPosChart o φ)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) :
    ContDiffOn ℝ ∞ (fieldCoord φ V) φ.target := by
  have h1 := hφ.smooth.contMDiffOn_tangentMapWithin (m := ∞) le_rfl φ.open_source.uniqueMDiffOn
  have h2 := h1.comp (hV.comp_contMDiffOn hφ.smooth_symm) fun r hr => φ.map_target hr
  refine contMDiffOn_iff_contDiffOn.1 fun r hr => ?_
  have h3 := (Bundle.contMDiffWithinAt_totalSpace.1 (h2 r hr)).2
  refine h3.congr (fun q hq => ?_) ?_
  all_goals
    rw [trivializationAt_model_space_apply]
    simp only [fieldCoord, Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_isOpen φ.open_source (φ.map_target (by assumption))]

theorem mfderiv_symm_fieldCoord (hφ : IsPosChart o φ) {r : Coord 3} (hr : r ∈ φ.target) :
    mfderiv (𝓡 3) (𝓡 3) φ.symm r (fieldCoord φ V r) = V (φ.symm r) := by
  have h := OpenPartialHomeomorph.MDifferentiable.symm_comp_deriv (I := 𝓡 3) (I' := 𝓡 3) (e := φ)
    ⟨hφ.smooth.mdifferentiableOn (by simp), hφ.smooth_symm.mdifferentiableOn (by simp)⟩
    (φ.map_target hr)
  rw [φ.right_inv hr] at h
  exact DFunLike.congr_fun h (V (φ.symm r))

theorem fieldCoord_ne_zero (hφ : IsPosChart o φ) (hV0 : ∀ y, V y ≠ 0) {r : Coord 3}
    (hr : r ∈ φ.target) : fieldCoord φ V r ≠ 0 := fun h =>
  hV0 (φ.symm r) (by
    rw [← mfderiv_symm_fieldCoord (V := V) hφ hr, h]
    exact map_zero _)

end Coordinates

variable {V : (y : Y) → TangentSpace (𝓡 3) y} (i : LinkBox o K f g ⊕ FreeBox o K)

variable (V) in
open Classical in
/-- The components of a field in the chart of a box. -/
def boxField (x : Coord 3) : Coord 3 :=
  if IsFree (boxAxes i) x then
    (fderiv ℝ (boxMap i) x).inverse (fieldCoord (boxCoord i) V (boxMap i x))
  else fieldCoord (boxCoord i) V (boxMap i x)

theorem isInvertible_fderiv_boxMap {x : Coord 3} (hx : IsFree (boxAxes i) x) :
    (fderiv ℝ (boxMap i) x).IsInvertible :=
  ⟨(fderiv ℝ (boxMap i) x).toContinuousLinearEquivOfDetNeZero (det_fderiv_boxMap_pos i hx).ne',
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩

theorem fderiv_boxMap_boxField {x : Coord 3} (hx : IsFree (boxAxes i) x) :
    fderiv ℝ (boxMap i) x (boxField V i x) = fieldCoord (boxCoord i) V (boxMap i x) := by
  rw [boxField, if_pos hx]
  exact (isInvertible_fderiv_boxMap i hx).self_apply_inverse _

theorem boxField_ne_zero (hV0 : ∀ y, V y ≠ 0) {x : Coord 3} (hx : x ∈ boxDomain i) :
    boxField V i x ≠ 0 := by
  have hne := fieldCoord_ne_zero (isPos_boxCoord i) hV0 (boxMap_mem i hx)
  by_cases hf : IsFree (boxAxes i) x
  · intro h
    rw [← fderiv_boxMap_boxField i hf, h, map_zero] at hne
    exact hne rfl
  · rwa [boxField, if_neg hf]

/-- The chart carries the components to the field at the free points. -/
theorem mfderiv_boxChart_boxField {x : Coord 3} (hx : x ∈ boxDomain i)
    (hf : IsFree (boxAxes i) x) :
    mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (boxField V i x) = V (boxChart i x) := by
  have h := mfderiv_symm_fieldCoord (V := V) (isPos_boxCoord i) (boxMap_mem i hx)
  rw [show boxChart i = (boxCoord i).symm ∘ boxMap i from rfl, mfderiv_comp x
    (((isPos_boxCoord i).smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((boxCoord i).open_target.mem_nhds (boxMap_mem i hx)))
    ((contDiff_boxMap i).differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
  refine Eq.trans ?_ h
  rw [← fderiv_boxMap_boxField i hf]
  rfl

theorem contDiffOn_boxField (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y))
    (hlink : ∀ p ∈ K, ∀ᶠ y in 𝓝 p,
      mfderiv (𝓡 3) 𝓘(ℝ) f y (V y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (V y) = 0) :
    ContDiffOn ℝ ∞ (boxField V i) (boxDomain i) := by
  intro x hx
  have hW : ContDiffAt ℝ ∞ (fun q => fieldCoord (boxCoord i) V (boxMap i q)) x :=
    ((contDiffOn_fieldCoord (isPos_boxCoord i) hV).contDiffAt
      ((boxCoord i).open_target.mem_nhds (boxMap_mem i hx))).comp x (contDiff_boxMap i).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hfree : IsFree (boxAxes i) x
  · refine (((isInvertible_fderiv_boxMap i hfree).contDiffAt_map_inverse.comp x
      ((contDiff_boxMap i).fderiv_right (m := ∞) le_rfl).contDiffAt).clm_apply
        hW).congr_of_eventuallyEq ?_
    filter_upwards [(GaugeAnalysis.isOpen_setOf_isFree (boxAxes i)).mem_nhds hfree] with q hq
    rw [boxField, if_pos hq]
    rfl
  · refine hW.congr_of_eventuallyEq ?_
    cases i with
    | inr b => exact absurd (WebAtlas.isFree_iff.2 fun k hk => by simp [boxAxes] at hk) hfree
    | inl b =>
      have hc : ContinuousAt (fun q => b.φ.symm (WebAtlas.sq q)) x :=
        (contMDiffOn_boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K)).continuousOn.continuousAt
          ((isOpen_boxDomain _).mem_nhds hx)
      filter_upwards [hc.eventually (hlink _ ((boxChart_mem_iff (.inl b) hx).2 hfree)),
        (isOpen_boxDomain (.inl b : LinkBox o K f g ⊕ FreeBox o K)).mem_nhds hx] with q hq hqd
      have ht : WebAtlas.sq q ∈ b.φ.target := boxMap_mem (.inl b) hqd
      obtain ⟨h1, h2⟩ := hq
      rw [← mfderiv_symm_fieldCoord (V := V) b.isPos ht] at h1 h2
      rw [mfderiv_coord b.isPos hf (fun y hy => (b.coord y hy).1) ht] at h1
      rw [mfderiv_coord b.isPos hg (fun y hy => (b.coord y hy).2) ht] at h2
      replace h1 : fieldCoord b.φ V (WebAtlas.sq q) 1 = (0 : ℝ) := h1
      replace h2 : fieldCoord b.φ V (WebAtlas.sq q) 2 = (0 : ℝ) := h2
      by_cases hqf : IsFree (boxAxes (.inl b : LinkBox o K f g ⊕ FreeBox o K)) q
      · rw [boxField, if_pos hqf, (isInvertible_fderiv_boxMap _ hqf).inverse_apply_eq]
        show fieldCoord b.φ V (WebAtlas.sq q) =
          fderiv ℝ WebAtlas.sq q (fieldCoord b.φ V (WebAtlas.sq q))
        rw [fderiv_sq_apply]
        ext k
        fin_cases k <;> simp [h1, h2]
      · rw [boxField, if_neg hqf]

omit i

section Over

variable {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (Coord 3) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {K' : Set Y'} {f' g' : Y' → ℝ}
  {V' : (y : Y') → TangentSpace (𝓡 3) y}

/-- Maps of charts that lie over a map of manifolds carrying one field to another carry their
components into each other. -/
theorem fderiv_boxField_of_over {i : LinkBox o K f g ⊕ FreeBox o K}
    {j : LinkBox o' K' f' g' ⊕ FreeBox o' K'} (hi : ContDiffOn ℝ ∞ (boxField V i) (boxDomain i))
    (hj : ContDiffOn ℝ ∞ (boxField V' j) (boxDomain j)) {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hU : IsOpen U) (hUi : U ⊆ boxDomain i)
    (hmaps : MapsTo ψ U (boxDomain j)) (hψ : ContDiffOn ℝ ∞ ψ U) {e : Y → Y'}
    (hover : ∀ r ∈ U, boxChart j (ψ r) = e (boxChart i r))
    (hK : ∀ r ∈ U, e (boxChart i r) ∈ K' → boxChart i r ∈ K)
    (he : ∀ r ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) e (boxChart i r))
    (hV : ∀ r ∈ U, mfderiv (𝓡 3) (𝓡 3) e (boxChart i r) (V (boxChart i r)) =
      V' (e (boxChart i r))) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r (boxField V i r) = boxField V' j (ψ r) := by
  refine WebAtlas.eqOn_of_free (S := boxAxes i) hU
    ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply (hi.continuousOn.mono hUi))
    (hj.continuousOn.comp hψ.continuousOn hmaps) (fun q hq hfree => ?_) hr
  have hqi : q ∈ boxDomain i := hUi hq
  have hqj : ψ q ∈ boxDomain j := hmaps hq
  have hfree' : IsFree (boxAxes j) (ψ q) := by
    by_contra hn
    have h1 := (boxChart_mem_iff j hqj).2 hn
    rw [hover q hq] at h1
    exact (boxChart_mem_iff i hqi).1 (hK q hq h1) hfree
  refine (bijective_mfderiv_boxChart j hqj hfree').1 ?_
  have hev : e ∘ boxChart i =ᶠ[𝓝 q] boxChart j ∘ ψ := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact (hover p hp).symm
  have hcomp := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp q (he q hq) (((contMDiffOn_boxChart i).mdifferentiableOn (by simp)
      |>.mdifferentiableAt ((isOpen_boxDomain i).mem_nhds hqi))),
    mfderiv_comp q ((contMDiffOn_boxChart j).mdifferentiableOn (by simp)
      |>.mdifferentiableAt ((isOpen_boxDomain j).mem_nhds hqj))
      ((hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).mdifferentiableAt,
      mfderiv_eq_fderiv] at hcomp
  refine Eq.trans ?_ (mfderiv_boxChart_boxField j hqj hfree').symm
  refine (DFunLike.congr_fun hcomp (boxField V i q)).symm.trans ?_
  exact ((congrArg (mfderiv (𝓡 3) (𝓡 3) e (boxChart i q))
    (mfderiv_boxChart_boxField i hqi hfree)).trans (hV q hq)).trans (congrArg V' (hover q hq).symm)

end Over

/-- The changes of charts carry the components into each other. -/
theorem fderiv_lift_boxField (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y))
    (hlink : ∀ p ∈ K, ∀ᶠ y in 𝓝 p,
      mfderiv (𝓡 3) 𝓘(ℝ) f y (V y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (V y) = 0)
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    {i j : LinkBox o K f g ⊕ FreeBox o K} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : (linkAtlas hcov).IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r (boxField V i r) = boxField V j (ψ r) :=
  fderiv_boxField_of_over (contDiffOn_boxField i hf hg hV hlink)
    (contDiffOn_boxField j hf hg hV hlink) h.1 h.2.1 h.2.2.1 h.2.2.2.1 (e := id) h.2.2.2.2
    (fun _ _ => id) (fun _ _ => mdifferentiableAt_id) (fun _ _ => by rw [mfderiv_id]; rfl) hr

/-- **A unit field on the atlas of boxes.**  From a global frame of the manifold a field of length
one for any metric on the atlas. -/
theorem nonempty_orbifoldField_linkAtlas [T2Space Y] [CompactSpace Y]
    (hK : InstantonFloer.IsSmoothLink K) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) (m : BifoldMetric (linkAtlas hcov)) :
    Nonempty (OrbifoldField m) := by
  obtain ⟨V, hV, hV0, hlink⟩ := exists_tangentField hK hf hg hcov he
  exact nonempty_orbifoldField_of_ne_zero (boxField V)
    (fun i => contDiffOn_boxField i hf hg hV hlink) (fun i _ hx => boxField_ne_zero i hV0 hx)
    (fun _ _ _ _ h _ hr => fderiv_lift_boxField hf hg hV hlink hcov h hr) m

/-- **The bifold of a link in a framed manifold.**  A positive atlas with convex domains that has
a metric, and on which every metric has a field of length one. -/
theorem exists_bifold_field [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hK : InstantonFloer.IsSmoothLink K) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) :
    ∃ A : BifoldAtlas 3 (𝓡 3) Y K, IsPositiveAtlas o A ∧ A.IsOriented ∧
      (∀ i, Convex ℝ (A.domain i)) ∧ Nonempty (BifoldMetric A) ∧
        ∀ m : BifoldMetric A, Nonempty (OrbifoldField m) := by
  obtain ⟨f, g, hf, hg, hcov⟩ := exists_boxCover o hK
  exact ⟨linkAtlas hcov, isPositive_linkAtlas hcov,
    isOriented_of_isPositiveAtlas (isPositive_linkAtlas hcov), fun i => convex_boxDomain i,
    nonempty_metric_linkAtlas hcov, nonempty_orbifoldField_linkAtlas hK hf hg hcov he⟩

end GaugeAnalysis.TwistedLinkAtlas

end
