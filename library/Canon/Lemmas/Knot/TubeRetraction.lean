/-
The complement of a knot retracts onto the exterior of each of its tubes.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.SolidTorusOpen
import Mathlib.Topology.UnitInterval

/-!
# The exterior of a tube of a knot

For a tube `ν` of a subset `K` of a Hausdorff space charted on Euclidean `3`-space, the
complement of `K` deformation retracts onto the complement of the open solid torus by sliding the
points of the punctured solid torus radially onto the boundary torus.

## Main results

* `Knot.IsTube.exists_radial_retraction`: the deformation retraction.
-/

open Metric Set Topology
open scoped unitInterval

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The complement of the core of a tube deformation retracts onto the exterior: there is a
homotopy from the identity of the complement, stationary on the exterior, to a map into the
exterior. -/
theorem exists_radial_retraction [T2Space M] (h : IsTube K ν) :
    ∃ H : C(I × ↥Kᶜ, ↥Kᶜ), (∀ y, H (0, y) = y) ∧
      (∀ y, (H (1, y) : M) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ) ∧
      ∀ (t : I) (y : ↥Kᶜ), (y : M) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → H (t, y) = y := by
  classical
  set A : Set M := range ν
  let e := h.1.toHomeomorph
  let q : A → Circle × closedBall (0 : ℂ) 1 := e.symm
  have hνq : ∀ y : A, ν (q y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  -- the radial slide of the punctured disc
  let slideMap : I → ℂ → ℂ := fun t w => ((1 - (t : ℝ) + (t : ℝ) / ‖w‖ : ℝ) : ℂ) * w
  have hnorm : ∀ (t : I) (w : ℂ), w ≠ 0 → ‖slideMap t w‖ = (1 - (t : ℝ)) * ‖w‖ + t :=
      fun t w hw => by
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hc : 0 ≤ 1 - (t : ℝ) + (t : ℝ) / ‖w‖ :=
      add_nonneg (sub_nonneg.2 t.2.2) (div_nonneg t.2.1 hw'.le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, add_mul, div_mul_cancel₀ _ hw'.ne']
  have hσle : ∀ (t : I) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → ‖slideMap t w‖ ≤ 1 := fun t w hw hw1 => by
    rw [hnorm t w hw]
    nlinarith [t.2.1, t.2.2]
  have hσpos : ∀ (t : I) (w : ℂ), w ≠ 0 → slideMap t w ≠ 0 := fun t w hw h0 => by
    have := hnorm t w hw
    rw [h0, norm_zero] at this
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · rw [h1] at this; linarith
    · nlinarith [t.2.1, norm_pos_iff.2 hw]
  have hq0 : ∀ y : A, (y : M) ∉ K → ((q y).2 : ℂ) ≠ 0 := fun y hy h0 =>
    hy (h.2.1 ▸ ⟨q y, h0, hνq y⟩)
  let B : Set (I × ↥Kᶜ) := {x | (x.2 : M) ∈ A}
  let slide : B → M := fun x =>
    ν ((q ⟨_, x.2⟩).1, ⟨slideMap x.1.1 (q ⟨_, x.2⟩).2, mem_closedBall_zero_iff.2
      (hσle _ _ (hq0 _ x.1.2.2) (mem_closedBall_zero_iff.1 (q ⟨_, x.2⟩).2.2))⟩)
  have hqc : Continuous fun x : B => q ⟨_, x.2⟩ :=
    e.symm.continuous.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have hslide : Continuous slide := by
    have hw : Continuous fun x : B => ((q ⟨_, x.2⟩).2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp hqc)
    have ht : Continuous fun x : B => (x.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    refine h.1.continuous.comp ((continuous_fst.comp hqc).prodMk (Continuous.subtype_mk ?_ _))
    exact (Complex.continuous_ofReal.comp ((continuous_const.sub ht).add
      (ht.div hw.norm fun x => norm_ne_zero_iff.2 (hq0 _ x.1.2.2)))).mul hw
  have hfix : ∀ x : B, (x.1.2 : M) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → slide x = x.1.2 := by
    intro x hx
    have h1 : ‖((q ⟨_, x.2⟩).2 : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 (q ⟨_, x.2⟩).2.2)
        (not_lt.1 fun hlt => hx ⟨_, hlt, hνq _⟩)
    conv_rhs => rw [← hνq ⟨_, x.2⟩]
    refine congrArg ν (Prod.ext rfl (Subtype.ext ?_))
    simp [slideMap, h1]
  let F : I × ↥Kᶜ → M := fun x => if hx : x ∈ B then slide ⟨x, hx⟩ else x.2
  have hFB : ∀ x (hx : x ∈ B), F x = slide ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFfix : ∀ x : I × ↥Kᶜ, (x.2 : M) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → F x = x.2 :=
    fun x hx => by
      by_cases hx' : x ∈ B
      · rw [hFB x hx']; exact hfix ⟨x, hx'⟩ hx
      · exact dif_neg hx'
  have hc : Continuous fun x : I × ↥Kᶜ => (x.2 : M) := continuous_subtype_val.comp continuous_snd
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (I × ↥Kᶜ)) = B ∪
      (fun x => (x.2 : M)) ⁻¹' (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ from
        (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx hx' =>
          hx (image_subset_range _ _ hx')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (hc.continuousOn.congr fun x hx => hFfix x hx)
      ((isCompact_range h.1.continuous).isClosed.preimage hc)
      ((isOpen_image_openSolidTorus_of_chartedSpace h.1.continuous
        h.1.injective).isClosed_compl.preimage hc)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hslide.congr fun x => (hFB x.1 x.2).symm
  have hFK : ∀ x, F x ∉ K := fun x => by
    by_cases hx : x ∈ B
    · rw [hFB x hx]
      intro hk
      obtain ⟨p, hp, hpx⟩ := (Set.ext_iff.1 h.2.1 _).2 hk
      rw [h.1.injective hpx] at hp
      exact hσpos _ _ (hq0 ⟨_, hx⟩ x.2.2) hp
    · rw [show F x = x.2 from dif_neg hx]
      exact x.2.2
  refine ⟨⟨fun x => ⟨F x, hFK x⟩, hFc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => ?_,
    fun t y hy => Subtype.ext (hFfix (t, y) hy)⟩
  · change F (0, y) = y
    by_cases hx : ((0 : I), y) ∈ B
    · rw [hFB _ hx]
      conv_rhs => rw [← hνq ⟨_, hx⟩]
      refine congrArg ν (Prod.ext rfl (Subtype.ext ?_))
      simp [slideMap]
    · exact dif_neg hx
  · change F (1, y) ∉ ν '' {p | ‖(p.2 : ℂ)‖ < 1}
    by_cases hx : ((1 : I), y) ∈ B
    · rw [hFB _ hx]
      rintro ⟨p, hp, hpx⟩
      rw [h.1.injective hpx] at hp
      have := hnorm 1 _ (hq0 ⟨_, hx⟩ y.2)
      simp only [mem_ofPred_eq] at hp
      simp at this
      exact absurd (this ▸ hp) (lt_irrefl _)
    · rw [show F (1, y) = y from dif_neg hx]
      exact fun hy => hx (image_subset_range _ _ hy)

end Knot.IsTube
