/-
The faces along the circle in the diagrams of a turned pair.
-/
import Canon.Lemmas.Diagram.MarkedFaces
import Canon.Lemmas.Khovanov.Mutation.TurnedPairEnds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Faces along the wall

The open sector between two neighbouring points of the circle, cut by a thin annulus about the
circle, misses the diagram and touches the outer stretch at the first point and the inner stretch
at the second on their right.  So every flow has one face potential that agrees at these two
darts, for all four sectors.

## Main results

* `Knot.TurnedPair.exists_potential`: the face potential.
* `Knot.TurnedPair.exists_colouring`: the checkerboard colouring.
* `Knot.TurnedPair.sameCycle_or_not_reflTransGen`: neighbouring ends in one piece lie on one face.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace Knot

/-- Neighbouring points on the wall are a positively oriented pair of area one. -/
theorem planeDet_wallPoint_succ (k : ZMod 4) :
    planeDet (vertProj (wallPoint k)) (vertProj (wallPoint (k + 1))) = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k <;>
    simp +decide [planeDet, vertProj, wallPoint] <;> linarith

/-- Neighbouring points on the wall are orthonormal. -/
theorem norm_add_wallPoint (α β : ℝ) (k : ZMod 4) :
    ‖α • vertProj (wallPoint k) + β • vertProj (wallPoint (k + 1))‖ =
      Real.sqrt (α ^ 2 + β ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k <;>
    simp +decide [EuclideanSpace.norm_eq, Fin.sum_univ_two, vertProj, wallPoint] <;>
    congr 1 <;> ring_nf <;> simp [h2] <;> ring

/-- The part of the open sector between two neighbouring points that is near the circle. -/
def wallSector (ρ : ℝ) (k : ZMod 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x : ℝ × ℝ => (x.1 * Real.cos x.2) • vertProj (wallPoint k) +
    (x.1 * Real.sin x.2) • vertProj (wallPoint (k + 1))) ''
      (Ioo (1 - ρ) (1 + ρ) ×ˢ Ioo 0 (Real.pi / 2))

/-- The sector is connected. -/
theorem isPreconnected_wallSector (ρ : ℝ) (k : ZMod 4) : IsPreconnected (wallSector ρ k) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (Continuous.continuousOn (by fun_prop))

/-- The sector contains the points just beside its first point, towards the second. -/
theorem eventually_add_mem_wallSector {ρ : ℝ} (hρ : 0 < ρ) (k : ZMod 4) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      vertProj (wallPoint k) + ε • vertProj (wallPoint (k + 1)) ∈ wallSector ρ k := by
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith
  have hu : Real.sqrt (1 + ε ^ 2) ≤ 1 + ε := by
    rw [Real.sqrt_le_left (by linarith [hε.1])]
    nlinarith [hε.1]
  refine ⟨(Real.sqrt (1 + ε ^ 2), Real.arctan ε),
    ⟨⟨by linarith, by linarith [hε.2]⟩, Real.arctan_pos.2 hε.1, Real.arctan_lt_pi_div_two ε⟩, ?_⟩
  have h0 : Real.sqrt (1 + ε ^ 2) ≠ 0 := by positivity
  simp only [Real.cos_arctan, Real.sin_arctan, mul_div_cancel₀ _ h0, one_smul]

/-- The sector contains the points just beside its second point, towards the first. -/
theorem eventually_add_mem_wallSector' {ρ : ℝ} (hρ : 0 < ρ) (k : ZMod 4) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      vertProj (wallPoint (k + 1)) + ε • vertProj (wallPoint k) ∈ wallSector ρ k := by
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith
  have hu : Real.sqrt (1 + ε ^ 2) ≤ 1 + ε := by
    rw [Real.sqrt_le_left (by linarith [hε.1])]
    nlinarith [hε.1]
  refine ⟨(Real.sqrt (1 + ε ^ 2), Real.pi / 2 - Real.arctan ε),
    ⟨⟨by linarith, by linarith [hε.2]⟩, by linarith [Real.arctan_lt_pi_div_two ε],
      by linarith [Real.arctan_pos.2 hε.1]⟩, ?_⟩
  have h0 : Real.sqrt (1 + ε ^ 2) ≠ 0 := by positivity
  simp only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan,
    mul_div_cancel₀ _ h0, one_smul]
  exact add_comm _ _

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {P : PD} {o : P.Orientation}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  (hD : D.IsProjectionOf L)
  (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)

include hM hD in
/-- The sectors miss the diagram. -/
theorem notMem_wallSector (k : ZMod 4) (j : Fin n) (t : ℝ) :
    D j t ∉ wallSector hM.width k := by
  rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, he⟩
  have hr0 : 0 < r := by linarith [hr.1, hM.width_lt]
  have hn : ‖D j t‖ = r := by
    rw [← he, norm_add_wallPoint, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sqrt_sq hr0.le]
  have habs : |‖vertProj (L j t)‖ - 1| ≤ hM.width := by
    rw [← hD.1, hn, abs_le]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨m, hm⟩ := (hM.mem_wall _ habs).1 (mem_iUnion.2 ⟨j, mem_range_self t⟩)
  have h' := congrArg vertProjL hm
  rw [map_smul, vertProjL_apply, vertProjL_apply, ← hD.1, hn] at h'
  have e := he.trans h'
  have e1 := congrArg (fun v => planeDet v (vertProj (wallPoint (k + 1)))) e
  have e2 := congrArg (fun v => planeDet (vertProj (wallPoint k)) v) e
  have lin₁ : ∀ (a b : ℝ) (u v w : EuclideanSpace ℝ (Fin 2)),
      planeDet (a • u + b • v) w = a * planeDet u w + b * planeDet v w := fun a b u v w => by
    simp [planeDet]; ring
  have lin₂ : ∀ (a b : ℝ) (u v w : EuclideanSpace ℝ (Fin 2)),
      planeDet w (a • u + b • v) = a * planeDet w u + b * planeDet w v := fun a b u v w => by
    simp [planeDet]; ring
  have sm₁ : ∀ (a : ℝ) (u w : EuclideanSpace ℝ (Fin 2)),
      planeDet (a • u) w = a * planeDet u w ∧ planeDet w (a • u) = a * planeDet w u :=
    fun a u w => by constructor <;> simp [planeDet] <;> ring
  have hself : ∀ u : EuclideanSpace ℝ (Fin 2), planeDet u u = 0 := fun u => by
    simp [planeDet]; ring
  simp only [lin₁, lin₂, sm₁, hself, planeDet_wallPoint_succ, mul_one, mul_zero, add_zero,
    zero_add] at e1 e2
  have hcos : 0 < r * Real.cos θ := mul_pos hr0 (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hsin : 0 < r * Real.sin θ := mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1
    (by linarith [hθ.2, Real.pi_pos]))
  have h3 := planeDet_wallPoint_succ (k + 3)
  have h1 := planeDet_wallPoint_succ (k + 1)
  rw [show k + 3 + 1 = k from by rw [add_assoc, show (3 : ZMod 4) + 1 = 0 from by decide,
    add_zero], planeDet_swap] at h3
  rw [show k + 1 + 1 = k + 2 from by rw [add_assoc]; rfl, planeDet_swap] at h1
  obtain rfl | rfl | rfl | rfl : m = k ∨ m = k + 1 ∨ m = k + 2 ∨ m = k + 3 :=
    (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3) k m
  · rw [hself, mul_zero] at e2; linarith
  · rw [hself, mul_zero] at e1; linarith
  · rw [show planeDet (vertProj (wallPoint (k + 2))) (vertProj (wallPoint (k + 1))) = -1 by
      linarith] at e1
    linarith
  · rw [show planeDet (vertProj (wallPoint k)) (vertProj (wallPoint (k + 3))) = -1 by
      linarith] at e2
    linarith

include hM hD hcross in
/-- A stretch that ends on the wall runs outward exactly when it starts inside. -/
theorem exists_direction_of_isWallEnd (h : P.IsMarking o D comp par) {e : P.Dart} {k : ZMod 4}
    (he : IsWallEnd L o D comp par e k) :
    ∃ (i : Fin n) (a s c : ℝ), P.Reaches o D comp par e i a s ∧ D i s ∉ D.crossings ∧
      D i s = vertProj (wallPoint k) ∧
      o.sgn e • deriv (D i) s = c • vertProj (wallPoint k) ∧
      (if ‖vertProj (L (comp e) (par e))‖ < 1 then 0 < c else c < 0) := by
  obtain ⟨i, a, s, hs, hr⟩ := he
  obtain ⟨c, hc, hd, hev⟩ := exists_radial_crossing hM.width_pos hM.mem_wall hs
  refine ⟨i, a, s, o.sgn e * c, hr, hM.notMem_crossings_of_wallPoint hD hs,
    by rw [hD.1, hs], ?_, ?_⟩
  · rw [← hD.vertProj_deriv, hd, ← vertProjL_apply, map_smul, vertProjL_apply, smul_smul]
  · have hiff := hM.norm_lt_one_iff_of_reaches hD hcross h hs hr hev
    have ho := hr.2.2.1
    unfold PD.Orientation.sgn
    rcases hc.lt_or_gt with hc | hc <;> cases hoe : o.out e <;>
      simp only [hoe, Bool.false_eq_true, false_iff, true_iff] at ho <;>
      simp only [ho, hc, hc.asymm, iff_true, iff_false, not_true] at hiff <;>
      simp [hiff, hc]

include hM hD hcross in
/-- **One face potential for the four sectors.** -/
theorem exists_potential (h : P.IsMarking o D comp par) (z : P.Dart → ℤ)
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) ∧
      (∀ d, (z d : ℚ) = g d - g (P.edge d)) ∧
      ∀ k e e', ¬ ‖vertProj (L (comp e) (par e))‖ < 1 → IsWallEnd L o D comp par e k →
        ‖vertProj (L (comp e') (par e'))‖ < 1 → IsWallEnd L o D comp par e' (k + 1) →
        g e = g e' := by
  obtain ⟨g, hg1, hg2, hg⟩ := h.exists_potential_of_region z hz hc
  refine ⟨g, hg1, hg2, fun k e e' hout he hin he' => ?_⟩
  obtain ⟨i, a, s, c, hr, hs, hp, hd, hsgn⟩ := hM.exists_direction_of_isWallEnd hD hcross h he
  obtain ⟨i', a', s', c', hr', hs', hp', hd', hsgn'⟩ :=
    hM.exists_direction_of_isWallEnd hD hcross h he'
  rw [if_neg hout] at hsgn
  rw [if_pos hin] at hsgn'
  have sm : ∀ (a : ℝ) (u w : EuclideanSpace ℝ (Fin 2)),
      planeDet (a • u) w = a * planeDet u w := fun a u w => by simp [planeDet]; ring
  refine hg (u := vertProj (wallPoint (k + 1))) (u' := vertProj (wallPoint k)) hr hr' hs hs' ?_ ?_
    (isPreconnected_wallSector hM.width k) (hM.notMem_wallSector hD k) ?_ ?_
  · rwa [hd, sm, planeDet_wallPoint_succ, mul_one]
  · rw [hd', sm, planeDet_swap, planeDet_wallPoint_succ]
    linarith
  · rw [hp]
    exact eventually_add_mem_wallSector hM.width_pos k
  · rw [hp']
    exact eventually_add_mem_wallSector' hM.width_pos k

include hM hD hcross in
/-- **A checkerboard colouring agrees along the segments of the circle.** -/
theorem exists_colouring (h : P.IsMarking o D comp par) :
    ∃ χ : P.Dart → Bool, (∀ d, χ (P.rot (P.edge d)) = χ d) ∧ (∀ d, χ (P.edge d) = !χ d) ∧
      ∀ k e e', ¬ ‖vertProj (L (comp e) (par e))‖ < 1 → IsWallEnd L o D comp par e k →
        ‖vertProj (L (comp e') (par e'))‖ < 1 → IsWallEnd L o D comp par e' (k + 1) →
        χ e = χ e' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hM.exists_potential hD hcross h
    (fun d => if o.out d then 1 else -1) (fun d => by rw [o.out_edge]; cases o.out d <;> simp)
    (fun c => by
      have o2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
      have o3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
      show ∑ i : Fin 4, (if o.out (c, i) then (1 : ℤ) else -1) = 0
      rw [Fin.sum_univ_four]
      show (if o.out (c, 0) then (1 : ℤ) else -1) + (if o.out (c, 1) then 1 else -1) +
        (if o.out (c, 2) then 1 else -1) + (if o.out (c, 3) then 1 else -1) = 0
      rw [o2, o3]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp)
  refine ⟨fun d => decide (Odd ⌊g d⌋), fun d => by simp only [hg1], fun d => ?_,
    fun k e e' h1 h2 h3 h4 => by simp only [hg3 k e e' h1 h2 h3 h4]⟩
  show decide (Odd ⌊g (P.edge d)⌋) = !decide (Odd ⌊g d⌋)
  have := hg2 d
  cases ho : o.out d <;> simp only [ho, Bool.false_eq_true, if_false, if_true] at this
  · push_cast at this
    rw [show g (P.edge d) = g d + 1 by linarith]
    simp [← Int.not_even_iff_odd, Int.floor_add_one]
  · push_cast at this
    rw [show g d = g (P.edge d) + 1 by linarith]
    simp [← Int.not_even_iff_odd, Int.floor_add_one]

include hM hD hcross in
/-- **Neighbouring ends that lie in one piece lie on one face.** -/
theorem sameCycle_or_not_reflTransGen (h : P.IsMarking o D comp par) {k : ZMod 4} {e e' : P.Dart}
    (hout : ¬ ‖vertProj (L (comp e) (par e))‖ < 1) (he : IsWallEnd L o D comp par e k)
    (hin : ‖vertProj (L (comp e') (par e'))‖ < 1) (he' : IsWallEnd L o D comp par e' (k + 1)) :
    (P.rotPerm * P.edgePerm).SameCycle e e' ∨
      ¬ Relation.ReflTransGen (fun c c' => ∃ i, (P.edge (c, i)).1 = c') e.1 e'.1 := by
  by_cases hp : Relation.ReflTransGen (fun c c' => ∃ i, (P.edge (c, i)).1 = c') e.1 e'.1
  · refine Or.inl (PD.sameCycle_of_forall_potential (fun z hz hc => ?_) hp)
    obtain ⟨g, hg1, hg2, hg3⟩ := hM.exists_potential hD hcross h z hz hc
    exact ⟨g, hg1, hg2, hg3 k e e' hout he hin he'⟩
  · exact Or.inr hp

end TurnedPair

end Knot
