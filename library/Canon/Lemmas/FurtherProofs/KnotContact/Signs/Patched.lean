/-
Maps with other maps in their place near some points and far out.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Patched maps

Near given points a map is replaced by others, and far out by another one.  The result depends
smoothly on all data, although the map may be singular at the points.

## Main definitions

* `KnotContact.patched f x F g κ r`: the map `f` with the maps `F i` in its place near the points
  `x i` and the map `g` far out.
* `KnotContact.IsApart x κ r`: the parts that are replaced are apart.

## Main results

* `KnotContact.IsApart.patched_eq_piece`, `KnotContact.IsApart.patched_eq_top`,
  `KnotContact.IsApart.patched_eq`, `KnotContact.IsApart.patched_eq_outer`: the values.
* `KnotContact.contDiffOn_patched`: joint smoothness.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {ι X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `f` with `F i` in its place up to the distance `κ i` from the point `x i`, and with `g`
in its place beyond the distance `r⁻¹` from zero. -/
def patched [Fintype ι] (f : X → V) (x : ι → X) (F : ι → X → V) (g : X → V) (κ : ι → ℝ) (r : ℝ)
    (s : X) : V :=
  f s + ∑ i, Real.smoothTransition (2 - ‖s - x i‖ / κ i) • (F i s - f s) +
    Real.smoothTransition (2 * ‖s‖ * r - 1) • (g s - f s)

theorem innerCutOff_eq_one {u κ : ℝ} (hκ : 0 < κ) (h : u ≤ κ) :
    Real.smoothTransition (2 - u / κ) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hκ).2 h])

theorem innerCutOff_eq_zero {u κ : ℝ} (hκ : 0 < κ) (h : 2 * κ ≤ u) :
    Real.smoothTransition (2 - u / κ) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hκ).2 h])

/-- The parts that are replaced are apart from each other, and the outer one from the others. -/
structure IsApart (x : ι → X) (κ : ι → ℝ) (r : ℝ) : Prop where
  pos : ∀ i, 0 < κ i
  nonneg : 0 ≤ r
  add_le : ∀ i j, i ≠ j → 2 * κ i + 2 * κ j ≤ ‖x i - x j‖
  outer : ∀ i, 2 * (‖x i‖ + 2 * κ i) * r ≤ 1

namespace IsApart

variable {f g : X → V} {x : ι → X} {F : ι → X → V} {κ : ι → ℝ} {r : ℝ} {s : X} (h : IsApart x κ r)

include h

/-- At most one piece is seen at a point. -/
theorem le_norm_sub {i j : ι} (hij : i ≠ j) (hs : ‖s - x i‖ ≤ 2 * κ i) : 2 * κ j ≤ ‖s - x j‖ := by
  have h1 := h.add_le i j hij
  have h2 := norm_sub_le_norm_sub_add_norm_sub (x i) s (x j)
  rw [norm_sub_rev (x i) s] at h2
  linarith

/-- The outer part is not seen near the points. -/
theorem outer_le {i : ι} (hs : ‖s - x i‖ ≤ 2 * κ i) : 2 * ‖s‖ * r ≤ 1 := by
  refine le_trans ?_ (h.outer i)
  have h1 : ‖s‖ ≤ ‖x i‖ + 2 * κ i := by
    have := norm_sub_norm_le s (x i)
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) h.nonneg

variable [Fintype ι]

/-- Near a point there are one piece and the map. -/
theorem patched_eq {i : ι} (hs : ‖s - x i‖ ≤ 2 * κ i) : patched f x F g κ r s =
    f s + Real.smoothTransition (2 - ‖s - x i‖ / κ i) • (F i s - f s) := by
  rw [patched, Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => (hi (Finset.mem_univ i)).elim,
    Real.smoothTransition.zero_of_nonpos (x := 2 * ‖s‖ * r - 1) (by linarith [h.outer_le hs]),
    zero_smul, add_zero]
  rw [innerCutOff_eq_zero (h.pos j) (h.le_norm_sub hj.symm hs), zero_smul]

/-- Off the pieces there are the map and the outer one. -/
theorem patched_eq_outer (hs : ∀ i, 2 * κ i ≤ ‖s - x i‖) : patched f x F g κ r s =
    f s + Real.smoothTransition (2 * ‖s‖ * r - 1) • (g s - f s) := by
  rw [patched, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [innerCutOff_eq_zero (h.pos i) (hs i), zero_smul]

/-- Near a point the piece is in the place of the map. -/
theorem patched_eq_piece {i : ι} (hs : ‖s - x i‖ ≤ κ i) : patched f x F g κ r s = F i s := by
  rw [h.patched_eq (i := i) (by linarith [h.pos i]), innerCutOff_eq_one (h.pos i) hs, one_smul,
    add_sub_cancel]

/-- Far out the outer map is in the place of the map. -/
theorem patched_eq_top (hs : 1 ≤ ‖s‖ * r) : patched f x F g κ r s = g s := by
  rw [h.patched_eq_outer fun i => ?_, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel]
  by_contra hi
  linarith [h.outer_le (le_of_not_ge hi)]

end IsApart

variable [InnerProductSpace ℝ X]

/-- The inner cut-off is smooth. -/
theorem contDiffAt_innerCutOff {κ : ℝ} (hκ : 0 < κ) (u : X) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => Real.smoothTransition (2 - ‖p.1‖ / p.2)) (u, κ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p : X × ℝ in 𝓝 (0, κ), ‖p.1‖ < p.2 :=
      (isOpen_lt continuous_fst.norm continuous_snd).mem_nhds (by simpa using hκ)
    filter_upwards [h1] with p hp
    exact innerCutOff_eq_one ((norm_nonneg _).trans_lt hp) hp.le
  · exact Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_const.sub
      ((contDiffAt_fst.norm ℝ hu).div contDiffAt_snd hκ.ne'))

/-- The outer cut-off is smooth. -/
theorem contDiffAt_outerCutOff (r : ℝ) (u : X) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => Real.smoothTransition (2 * ‖p.1‖ * p.2 - 1)) (u, r) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p : X × ℝ in 𝓝 (0, r), 2 * ‖p.1‖ * p.2 < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [h1] with p hp
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact Real.smoothTransition.contDiff.contDiffAt.comp _ (((contDiffAt_const.mul
      (contDiffAt_fst.norm ℝ hu)).mul contDiffAt_snd).sub contDiffAt_const)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- **Patched maps are smooth**, also in the parameters. -/
theorem contDiffOn_patched {S : Set X} {f g : X → V} {x : ι → X}
    (hf : ContDiffOn ℝ ∞ f (S \ range x)) (hg : ContDiffOn ℝ ∞ g S)
    {F : ι → Y → X → V} (hF : ∀ i, ContDiffOn ℝ ∞ (fun p : Y × X => F i p.1 p.2) (univ ×ˢ S))
    {κ : ι → Y → ℝ} (hκ : ∀ i, ContDiff ℝ ∞ (κ i)) {r : Y → ℝ} (hr : ContDiff ℝ ∞ r)
    (h : ∀ y, IsApart x (fun i => κ i y) (r y)) : ContDiffOn ℝ ∞
      (fun p : Y × X => patched f x (fun i => F i p.1) g (fun i => κ i p.1) (r p.1) p.2)
      (univ ×ˢ S) := by
  rintro ⟨y, s⟩ ⟨-, hs⟩
  by_cases hx : s ∈ range x
  · obtain ⟨i, rfl⟩ := hx
    have h1 : ∀ᶠ p : Y × X in 𝓝 (y, x i), ‖p.2 - x i‖ < κ i p.1 :=
      (isOpen_lt (by fun_prop) ((hκ i).continuous.comp continuous_fst)).mem_nhds
        (by simpa using (h y).pos i)
    refine (hF i (y, x i) ⟨mem_univ _, hs⟩).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with p hp using (h p.1).patched_eq_piece hp.le
    · exact (h y).patched_eq_piece h1.self_of_nhds.le
  · have h1 : univ ×ˢ (S \ range x) ∈ 𝓝[univ ×ˢ S] (y, s) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod Filter.univ_mem (inter_mem_nhdsWithin S
        ((finite_range x).isClosed.isOpen_compl.mem_nhds hx))
    have h2 : ContDiffWithinAt ℝ ∞ (fun p : Y × X => f p.2) (univ ×ˢ S) (y, s) :=
      ((hf s ⟨hs, hx⟩).comp (y, s) contDiffWithinAt_snd fun p hp => hp.2).mono_of_mem_nhdsWithin h1
    refine (h2.add (ContDiffWithinAt.sum fun i _ => ContDiffWithinAt.smul ?_
      ((hF i _ ⟨mem_univ _, hs⟩).sub h2))).add (ContDiffWithinAt.smul ?_
      (((hg s hs).comp (y, s) contDiffWithinAt_snd fun p hp => hp.2).sub h2))
    · exact ((contDiffAt_innerCutOff ((h y).pos i) (s - x i)).comp (y, s)
        (f := fun p : Y × X => (p.2 - x i, κ i p.1)) ((contDiffAt_snd.sub contDiffAt_const).prodMk
          ((hκ i).contDiffAt.comp _ contDiffAt_fst))).contDiffWithinAt
    · exact ((contDiffAt_outerCutOff (r y) s).comp (y, s) (f := fun p : Y × X => (p.2, r p.1))
        (contDiffAt_snd.prodMk (hr.contDiffAt.comp _ contDiffAt_fst))).contDiffWithinAt

end KnotContact

end
