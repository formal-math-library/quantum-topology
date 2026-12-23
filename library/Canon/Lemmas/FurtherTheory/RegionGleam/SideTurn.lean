/-
The turning of curves of pushed points about a sheet, in two charts.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideMatching
import Canon.Lemmas.FurtherTheory.RegionGleam.SideTube

/-!
# Turnings in two sheet charts

Near a part of the surface that two sheet charts share, the side coordinate of a curve in the
second chart turns as often as the one in the first times the sign of the map of the sheet, up to
the difference at the ends of one function of the points.

## Main definitions

* `FurtherTheory.RegionGleam.sideValue`: a side coordinate as a function on the manifold.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_turn_transition`: the comparison.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The side coordinate of sign `σ` in the patch `g` of a point of the manifold. -/
def sideValue {E : Type*} (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (σ : ℝ) (e : E) : ℂ :=
  sideCoord κ σ (cubeCoord g e)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3}
  {O O' : Set E} {N N' : Set V} {e : E} {z : V}

/-- The coordinates in two patches of a point of both differ by the change of patches. -/
theorem IsSidePatch.transition_coord (h : IsSidePatch ω X g κ O) (he : e ∈ O ∩ W.space) :
    sideTransition g g' (cubeCoord g e) = cubeCoord g' e := by
  rw [sideTransition, (h.coord_spec he).1]

/-- Curves in a patch have continuous side values. -/
theorem IsSidePatch.continuousOn_sideValue (h : IsSidePatch ω X g κ O) (σ : ℝ) :
    ContinuousOn (sideValue g κ σ) (O ∩ W.space) :=
  (continuous_sideCoord κ σ).comp_continuousOn (h.continuousOn_coord.mono h.inter_subset_image)

/-- A condition on the coordinates holding near the coordinates of a point holds near it. -/
theorem IsSidePatch.eventually_coord (h : IsSidePatch ω X g κ O) (he : e ∈ O ∩ W.space)
    {p : (Fin 4 → ℝ) → Prop} (hp : ∀ᶠ x in 𝓝 (cubeCoord g e), p x) :
    ∀ᶠ x in 𝓝[W.space] e, x ∈ O ∧ p (cubeCoord g x) := by
  have hO : O ∈ 𝓝[W.space] e := mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds he.1)
  have hi : g '' Icc (-1) 1 ∈ 𝓝[W.space] e :=
    mem_of_superset (inter_mem hO self_mem_nhdsWithin) h.inter_subset_image
  filter_upwards [hO, nhdsWithin_le_of_mem hi
    ((h.continuousOn_coord e (h.inter_subset_image he)).eventually hp)] with x hxO hx
  exact ⟨hxO, hx⟩

namespace IsSheetChart

/-- **The turning in two charts.**  Over a compact part `A` of the surface in two sheet charts
whose coordinates differ on it by the affine map `a`, the sides being matched by `η`, the turning
of a side value along a curve in the second chart is the sign of `a` times that in the first, up
to the difference of one function at the ends. -/
theorem exists_turn_transition (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f) {η : ℝ}
    {A : Set V} (hA : IsCompact A) (hAN : A ⊆ N ∩ N') (hAc : Convex ℝ (sheetParam g f '' A))
    (hmatch : ∀ z ∈ A, SidesMatch g g' κ κ' (sheetParam g f z) η) {z₀ : V} (hz₀ : z₀ ∈ A)
    (hz₀B : z₀ ∉ (C.boundary 2).space)
    (hint : sheetParam g f z₀ ∈ interior (sheetParam g f '' A)) (a : ℂ →ᵃ[ℝ] ℂ)
    (ha : LinearMap.det a.linear ≠ 0)
    (hparam : ∀ z ∈ A, sheetParam g' f z = a (sheetParam g f z)) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ (U : Set E) (Λ : E → ℝ), U ⊆ O ∩ O' ∩ W.space ∧ (∀ z ∈ A, U ∈ 𝓝[W.space] f z) ∧
      (∀ e ∈ U, sideValue g κ σ e ≠ 0 → sideValue g' κ' (η * σ) e ≠ 0) ∧
      ∀ γ : unitInterval → E, Continuous γ → (∀ t, γ t ∈ U ∧ sideValue g κ σ (γ t) ≠ 0) →
        (Complex.logChange fun t => sideValue g' κ' (η * σ) (γ t)).im =
          (if 0 < LinearMap.det a.linear then 1 else -1 : ℝ) *
            (Complex.logChange fun t => sideValue g κ σ (γ t)).im + (Λ (γ 1) - Λ (γ 0)) := by
  -- where the graphs correspond
  obtain ⟨U₁, hU₁, hU₁sub, hAU₁, hzero⟩ : ∃ U₁ : Set (Fin 4 → ℝ), IsOpen U₁ ∧
      U₁ ⊆ overlap g O O' ∧ (∀ z ∈ A, sheetPoint (sheetParam g f z) ∈ U₁) ∧
        ∀ q ∈ U₁, sideCoord κ' (η * σ) (sideTransition g g' q) = 0 → sideCoord κ σ q = 0 := by
    refine ⟨interior {q | q ∈ overlap g O O' ∧
        (sideCoord κ' (η * σ) (sideTransition g g' q) = 0 → sideCoord κ σ q = 0)}, isOpen_interior,
      fun q hq => (interior_subset hq).1, fun z hz => mem_interior_iff_mem_nhds.2 ?_,
      fun q hq => (interior_subset hq).2⟩
    filter_upwards [(hc.patch.isOpen_overlap hc'.patch).mem_nhds
      (hc.transition_param hc' (hAN hz).1 (hAN hz).2).1, hmatch z hz σ hσ] with q h1 h2
    exact ⟨h1, h2.2⟩
  -- a convex neighbourhood in the plane
  set K₀ := sheetParam g f '' A
  have hK₀ : IsCompact K₀ :=
    hA.image_of_continuousOn ((hc.continuousOn_param h).mono fun z hz => (hAN hz).1)
  obtain ⟨δ, hδ, hδU⟩ := hK₀.exists_cthickening_subset_open
    (hU₁.preimage (continuous_graphPoint κ σ)) (by
      rintro _ ⟨z, hz, rfl⟩
      show graphPoint κ σ (sheetParam g f z) ∈ U₁
      rw [IsSidePatch.graphPoint_eq_sheetPoint (hc.param_spec (hAN hz).1).2.2.1]
      exact hAU₁ z hz)
  have hcore : sheetParam g f z₀ ∈ sheetCore κ :=
    not_not.1 fun hn => hz₀B ((hc.mem_boundary_iff h (hAN hz₀).1).2 hn)
  have hcore' : a (sheetParam g f z₀) ∈ sheetCore κ' := hparam z₀ hz₀ ▸
    not_not.1 fun hn => hz₀B ((hc'.mem_boundary_iff h (hAN hz₀).2).2 hn)
  have hplane : ∀ᶠ u in 𝓝 (sheetParam g f z₀),
      sideTransition g g' (sheetPoint u) = sheetPoint (a u) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with u ⟨z, hz, hzu⟩
    rw [← hzu, (hc.transition_param hc' (hAN hz).1 (hAN hz).2).2, hparam z hz]
  obtain ⟨r, hr, Λ, hne, hlaw⟩ := exists_sideTube hc.patch hc'.patch hU₁ hU₁sub hzero
    (hK₀.cthickening (r := δ)) (hAc.cthickening δ) (fun u hu => hδU hu)
    (interior_mono (self_subset_cthickening _) hint) hcore a ha hcore' hplane
  -- the part of the manifold
  let U : Set E := {e | (e ∈ O ∧ e ∈ O') ∧ e ∈ W.space ∧
    planeCoord (cubeCoord g e) ∈ cthickening δ K₀ ∧ ‖sideValue g κ σ e‖ < r}
  have hnon : ∀ e ∈ U, sideValue g κ σ e ≠ 0 →
      planeCoord (cubeCoord g e) ∈ cthickening δ K₀ ∧
        sideValue g κ σ e ∈ ball (0 : ℂ) r \ {0} :=
    fun e he h0 => ⟨he.2.2.1, mem_ball_zero_iff.2 he.2.2.2, h0⟩
  have hH : ∀ e ∈ U, sideValue g' κ' (η * σ) e =
      sideCoord κ' (η * σ) (sideTransition g g' (cubeCoord g e)) := fun e he => by
    rw [sideValue, hc.patch.transition_coord ⟨he.1.1, he.2.1⟩]
  refine ⟨U, fun e => Λ (cubeCoord g e), fun e he => ⟨he.1, he.2.1⟩, fun z hz => ?_,
    fun e he h0 => ?_, fun γ hγ hmem => ?_⟩
  · obtain ⟨hco, -, hφ, -⟩ := hc.param_spec (hAN hz).1
    have hfz : f z ∈ O ∩ W.space :=
      ⟨(hc.mem z (hAN hz).1).1.1, hc.patch.subset (hc.mem z (hAN hz).1).1.2⟩
    have hev : ∀ᶠ q in 𝓝 (cubeCoord g (f z)),
        planeCoord q ∈ cthickening δ K₀ ∧ ‖sideCoord κ σ q‖ < r := by
      rw [hco]
      refine ((continuous_planeCoord.tendsto' _ _ (planeCoord_sheetPoint _)).eventually_mem
        (mem_of_superset (isOpen_thickening.mem_nhds
          (self_subset_thickening hδ K₀ (mem_image_of_mem _ hz)))
          (thickening_subset_cthickening δ K₀))).and
        ((continuous_sideCoord κ σ).norm.continuousAt.eventually_lt_const ?_)
      rw [← IsSidePatch.graphPoint_eq_sheetPoint hφ σ]
      show ‖sideCoord κ σ (graphPoint κ σ (sheetParam g f z))‖ < r
      rw [sideCoord_eq_zero_iff.2 ⟨rfl, rfl⟩, norm_zero]
      exact hr
    filter_upwards [hc.patch.eventually_coord hfz hev, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hc'.patch.isOpen.mem_nhds (hc'.mem z (hAN hz).2).1.1)]
      with e he heW he'
    exact ⟨⟨he.1, he'⟩, heW, he.2⟩
  · rw [hH e he]
    exact (hne _ (hnon e he h0).1 (hnon e he h0).2).2
  · have hcoord : Continuous fun t => cubeCoord g (γ t) :=
      hc.patch.continuousOn_coord.comp_continuous hγ fun t =>
        hc.patch.inter_subset_image ⟨(hmem t).1.1.1, (hmem t).1.2.1⟩
    rw [show (fun t => sideValue g' κ' (η * σ) (γ t)) =
      fun t => sideCoord κ' (η * σ) (sideTransition g g' (cubeCoord g (γ t))) from
      funext fun t => hH _ (hmem t).1]
    exact hlaw _ hcoord fun t => hnon _ (hmem t).1 (hmem t).2

end IsSheetChart

end FurtherTheory.RegionGleam

end
