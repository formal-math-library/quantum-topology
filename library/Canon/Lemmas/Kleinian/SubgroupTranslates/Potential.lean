/-
The potentials of a free orbit with invariant weights.
-/
import Canon.Lemmas.Kleinian.SubgroupTranslates.Kernel
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Potentials of an orbit

Let `G` act on a closed set `Λ` and let `v` be a point of a wandering disc off `Λ`.  A bounded
weight `χ` on `G` gives for `q ≥ 3` a potential on `Λ`: the sum over the orbit of the kernels at
its points.  The potential is equivariant and changes by interpolation when the nodes change.

## Main definitions

* `Kleinian.SubgroupTranslates.IsFreeOrbit`: the properties of the orbit and the set used.
* `Kleinian.SubgroupTranslates.potential`: the potential.
-/

open Finset Polynomial
open Kleinian.Deformation
open scoped MatrixGroups

noncomputable section

namespace Kleinian.SubgroupTranslates

/-- The orbit of `v` stays in a bounded part of the plane, off the bounded invariant set `Λ` by
at least a fixed multiple of the derivative, the squares of the derivatives are summable, and only
`1` and `-1` fix `v`. -/
structure IsFreeOrbit (G : Subgroup SL(2, ℂ)) (Λ : Set ℂ) (v : ℂ) (K : ℝ) : Prop where
  /-- The constant is large. -/
  one_le : 1 ≤ K
  /-- The orbit misses the point at infinity. -/
  denomAt_ne : ∀ g ∈ G, denomAt g v ≠ 0
  /-- The orbit is bounded. -/
  norm_orbit : ∀ g ∈ G, ‖moebiusMap g v‖ ≤ K
  /-- The set is bounded. -/
  norm_mem : ∀ a ∈ Λ, ‖a‖ ≤ K
  /-- The set is sent into the plane. -/
  denomAt_mem : ∀ g ∈ G, ∀ a ∈ Λ, denomAt g a ≠ 0
  /-- The set is invariant. -/
  mapsTo : ∀ g ∈ G, ∀ a ∈ Λ, moebiusMap g a ∈ Λ
  /-- The orbit points are far from the set compared with the derivatives there. -/
  le_dist : ∀ g ∈ G, ∀ a ∈ Λ, 1 ≤ K * ‖moebiusMap g v - a‖ * ‖denomAt g v‖ ^ 2
  /-- The squared derivatives are summable. -/
  summable : Summable fun g : G => (‖denomAt (g : SL(2, ℂ)) v‖ ^ 4)⁻¹
  /-- Only the scalars fix the point. -/
  eq_or_eq_neg : ∀ g ∈ G, moebiusMap g v = v → g = 1 ∨ g = -1

variable {G : Subgroup SL(2, ℂ)} {Λ : Set ℂ} {v : ℂ} {K : ℝ}

/-- A term of the potential. -/
def term (G : Subgroup SL(2, ℂ)) (v : ℂ) (q : ℕ) (B : Finset ℂ) (a : ℂ) (g : G) : ℂ :=
  kernelAt B a (moebiusMap (g : SL(2, ℂ)) v) * (denomAt (g : SL(2, ℂ)) v ^ (2 * q))⁻¹

/-- The potential at `a` with nodes `B` and weight `χ`. -/
def potential (G : Subgroup SL(2, ℂ)) (v : ℂ) (q : ℕ) (χ : G → ℂ) (B : Finset ℂ) (a : ℂ) : ℂ :=
  ∑' g : G, χ g * term G v q B a g

namespace IsFreeOrbit

variable (hG : IsFreeOrbit G Λ v K)
include hG

/-- An orbit point is not in the set. -/
theorem moebiusMap_ne {g : SL(2, ℂ)} (hg : g ∈ G) {a : ℂ} (ha : a ∈ Λ) : moebiusMap g v ≠ a :=
  fun e => by
    have := hG.le_dist g hg a ha
    rw [e, sub_self, norm_zero, mul_zero, zero_mul] at this
    linarith

/-- An orbit point is off a finite subset of the set. -/
theorem notMem {g : SL(2, ℂ)} (hg : g ∈ G) {B : Finset ℂ} (hB : ↑B ⊆ Λ) : moebiusMap g v ∉ B :=
  fun h => hG.moebiusMap_ne hg (hB h) rfl

/-- Inverse distances are bounded by the squared denominators. -/
theorem inv_dist_le {g : SL(2, ℂ)} (hg : g ∈ G) {a : ℂ} (ha : a ∈ Λ) :
    ‖moebiusMap g v - a‖⁻¹ ≤ K * ‖denomAt g v‖ ^ 2 := by
  have hd : 0 < ‖moebiusMap g v - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (hG.moebiusMap_ne hg ha))
  rw [inv_le_iff_one_le_mul₀ hd]
  linarith [hG.le_dist g hg a ha]

/-- The derivatives are bounded. -/
theorem exists_bound : ∃ D, 1 ≤ D ∧ ∀ g : G, ‖denomAt (g : SL(2, ℂ)) v‖⁻¹ ≤ D := by
  refine ⟨max 1 (∑' g : G, (‖denomAt (g : SL(2, ℂ)) v‖ ^ 4)⁻¹), le_max_left _ _, fun g => ?_⟩
  have h := hG.summable.le_tsum g fun _ _ => by positivity
  rw [← inv_pow] at h
  rcases le_or_gt ‖denomAt (g : SL(2, ℂ)) v‖⁻¹ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact (le_self_pow₀ h1.le (by norm_num)).trans (h.trans (le_max_right _ _))

/-- The series of a kernel converges absolutely. -/
theorem summable_norm_term {q : ℕ} (hq : 3 ≤ q) {B : Finset ℂ} (hB : ↑B ⊆ Λ) {a : ℂ}
    (ha : a ∈ Λ) : Summable fun g : G => ‖term G v q B a g‖ := by
  by_cases hab : a ∈ B
  · simp [term, kernelAt_of_mem hab, summable_zero]
  set F := insert a B
  have hF : ↑F ⊆ Λ := by simp [F, Set.insert_subset_iff, ha, hB]
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ ‖x - y‖ := by
    rcases (F.offDiag).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx y hy hxy => absurd
        (mem_offDiag.2 ⟨hx, hy, hxy⟩ : (x, y) ∈ F.offDiag) (by simp [h])⟩
    obtain ⟨p, hp, hmin⟩ := exists_min_image F.offDiag (fun p => ‖p.1 - p.2‖) h
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (mem_offDiag.1 hp).2.2),
      fun x hx y hy hxy => hmin (x, y) (mem_offDiag.2 ⟨hx, hy, hxy⟩)⟩
  obtain ⟨D, hD1, hD⟩ := hG.exists_bound
  set n := F.card
  set P := ‖∏ b ∈ B, (a - b)‖
  refine Summable.of_nonneg_of_le (fun g => norm_nonneg _) (fun g => ?_)
    (hG.summable.mul_left (P * (K + D ^ 2) * (2 / δ + 1) ^ n * D ^ (2 * q - 6)))
  obtain ⟨g, hg⟩ := g
  set w := ‖denomAt g v‖ with hw_def
  have hw : 0 < w := norm_pos_iff.2 (hG.denomAt_ne g hg)
  set u := moebiusMap g v
  obtain ⟨c, hc, hcmin⟩ := exists_min_image F (fun x => ‖u - x‖) ⟨a, mem_insert_self a B⟩
  have hfar : ∀ x ∈ F.erase c, ‖u - x‖⁻¹ ≤ 2 / δ + 1 := by
    intro x hx
    rw [mem_erase] at hx
    have h1 := hsep x hx.2 c hc hx.1
    have h2 := hcmin x hx.2
    have h3 : δ / 2 ≤ ‖u - x‖ := by
      have : ‖x - c‖ ≤ ‖u - c‖ + ‖u - x‖ := by
        rw [show x - c = (u - c) - (u - x) by ring]
        exact norm_sub_le _ _
      linarith
    calc ‖u - x‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by linarith) h3
      _ = 2 / δ := inv_div δ 2
      _ ≤ 2 / δ + 1 := by linarith
  have hprod : ∏ x ∈ F, ‖u - x‖⁻¹ ≤ (K + D ^ 2) * w ^ 2 * (2 / δ + 1) ^ n := by
    rw [← mul_prod_erase F _ hc]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun x _ => by positivity)
      (mul_nonneg (by linarith [hG.one_le, sq_nonneg D]) (sq_nonneg w))
    · calc ‖u - c‖⁻¹ ≤ K * w ^ 2 := hG.inv_dist_le hg (hF hc)
        _ ≤ (K + D ^ 2) * w ^ 2 := by gcongr; linarith [sq_nonneg D]
    · calc ∏ x ∈ F.erase c, ‖u - x‖⁻¹ ≤ ∏ _x ∈ F.erase c, (2 / δ + 1) :=
          prod_le_prod (fun x _ => by positivity) hfar
        _ = (2 / δ + 1) ^ (F.erase c).card := prod_const _
        _ ≤ (2 / δ + 1) ^ n := pow_le_pow_right₀
          (by linarith [div_pos two_pos hδ]) (card_erase_le (a := c))
  have hK : ‖kernelAt B a u‖ = P * ∏ x ∈ F, ‖u - x‖⁻¹ := by
    rw [kernelAt, norm_div, norm_mul, div_eq_mul_inv, mul_inv, prod_insert hab, norm_prod _ fun b =>
      u - b, prod_inv_distrib]
    ring
  have hpow : w ^ 2 * (w ^ (2 * q))⁻¹ ≤ D ^ (2 * q - 6) * (w ^ 4)⁻¹ := by
    rw [show 2 * q = 6 + (2 * q - 6) by omega, pow_add, mul_inv, ← inv_pow w (2 * q - 6),
      show 6 + (2 * q - 6) - 6 = 2 * q - 6 by omega, show (w ^ 6)⁻¹ = (w ^ 2)⁻¹ * (w ^ 4)⁻¹ by
        rw [← mul_inv, ← pow_add], ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hw.ne'),
      one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hD ⟨g, hg⟩) _)
      (by positivity)
  calc ‖term G v q B a ⟨g, hg⟩‖ = P * (∏ x ∈ F, ‖u - x‖⁻¹) * (w ^ (2 * q))⁻¹ := by
        rw [term, norm_mul, norm_inv, norm_pow, hK]
    _ ≤ P * ((K + D ^ 2) * w ^ 2 * (2 / δ + 1) ^ n) * (w ^ (2 * q))⁻¹ := by gcongr
    _ = P * (K + D ^ 2) * (2 / δ + 1) ^ n * (w ^ 2 * (w ^ (2 * q))⁻¹) := by ring
    _ ≤ P * (K + D ^ 2) * (2 / δ + 1) ^ n * (D ^ (2 * q - 6) * (w ^ 4)⁻¹) := by
      have : 0 ≤ K + D ^ 2 := by linarith [hG.one_le, sq_nonneg D]
      gcongr
    _ = _ := by ring

/-- The series of the potential converges. -/
theorem summable_mul_term {q : ℕ} (hq : 3 ≤ q) {B : Finset ℂ} (hB : ↑B ⊆ Λ) {a : ℂ}
    (ha : a ∈ Λ) {χ : G → ℂ} {C : ℝ} (hχ : ∀ g, ‖χ g‖ ≤ C) :
    Summable fun g : G => χ g * term G v q B a g :=
  Summable.of_norm_bounded ((hG.summable_norm_term hq hB ha).mul_left C) fun g => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hχ g) (norm_nonneg _)

/-- **Equivariance of the potential.** -/
theorem potential_map {q : ℕ} (hq : 1 ≤ q) {B : Finset ℂ} (hB : ↑B ⊆ Λ) (hcard : B.card = 2 * q - 1)
    {a : ℂ} (ha : a ∈ Λ) (h : G) (χ : G → ℂ) :
    potential G v q (fun g => χ (h⁻¹ * g)) (B.image (moebiusMap (h : SL(2, ℂ))))
        (moebiusMap (h : SL(2, ℂ)) a) * denomAt (h : SL(2, ℂ)) a ^ (2 * q - 2) =
      potential G v q χ B a := by
  rw [potential, potential, ← tsum_mul_right]
  conv_lhs => rw [← (Equiv.mulLeft h).tsum_eq]
  refine tsum_congr fun g => ?_
  have hh : (h : SL(2, ℂ)) ∈ G := h.2
  have hg := hG.denomAt_ne g g.2
  have hu : denomAt (h : SL(2, ℂ)) (moebiusMap (g : SL(2, ℂ)) v) ≠ 0 :=
    left_ne_zero_of_mul (denomAt_mul (h : SL(2, ℂ)) g hg ▸ hG.denomAt_ne _ (mul_mem hh g.2))
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, term, Subgroup.coe_mul,
    moebiusMap_mul _ _ hg, denomAt_mul _ _ hg]
  rw [← kernelAt_map (h : SL(2, ℂ)) hq hcard (fun b hb => hG.denomAt_mem _ hh b (hB hb))
    (hG.denomAt_mem _ hh a ha) hu, mul_pow, mul_inv]
  ring

/-- **Change of nodes in the potential.** -/
theorem potential_change {q : ℕ} (hq : 3 ≤ q) {B B' : Finset ℂ} (hB : ↑B ⊆ Λ) (hB' : ↑B' ⊆ Λ)
    (hcard : B.card = B'.card) (hne : B.Nonempty) {a : ℂ} (ha : a ∈ Λ) {χ : G → ℂ} {C : ℝ}
    (hχ : ∀ g, ‖χ g‖ ≤ C) :
    potential G v q χ B a = potential G v q χ B' a +
      ∑ b ∈ B', (Lagrange.basis B' id b).eval a * potential G v q χ B b := by
  have hs : ∀ b ∈ B', Summable fun g : G =>
      (Lagrange.basis B' id b).eval a * (χ g * term G v q B b g) := fun b hb =>
    (hG.summable_mul_term hq hB (hB' hb) hχ).mul_left _
  simp only [potential, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs,
    ← (hG.summable_mul_term hq hB' ha hχ).tsum_add (summable_sum hs)]
  refine tsum_congr fun g => ?_
  rw [term, kernelAt_change hcard hne (hG.notMem g.2 hB) (hG.notMem g.2 hB')
    (hG.moebiusMap_ne g.2 ha), term, add_mul, mul_add, sum_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun b _ => by rw [term]; ring

/-- A combination of potentials whose weights annihilate the polynomials of low degree is the
series of the rational differential with these residues. -/
theorem sum_mul_potential {q : ℕ} (hq : 3 ≤ q) {B A : Finset ℂ} (hB : ↑B ⊆ Λ) (hA : ↑A ⊆ Λ)
    (hne : B.Nonempty) {χ : G → ℂ} {C : ℝ} (hχ : ∀ g, ‖χ g‖ ≤ C) {r : ℂ → ℂ}
    (hr : ∀ p : ℂ[X], p.natDegree < B.card → ∑ x ∈ A, r x * p.eval x = 0) :
    ∑ x ∈ A, r x * potential G v q χ B x =
      ∑' g : G, χ g * (∑ x ∈ A, r x / (moebiusMap (g : SL(2, ℂ)) v - x)) *
        (denomAt (g : SL(2, ℂ)) v ^ (2 * q))⁻¹ := by
  have hs : ∀ x ∈ A, Summable fun g : G => r x * (χ g * term G v q B x g) := fun x hx =>
    (hG.summable_mul_term hq hB (hA hx) hχ).mul_left _
  simp only [potential, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun g => ?_
  rw [← sum_kernelAt hr hne (hG.notMem g.2 hB) (hG.notMem g.2 hA), mul_sum, sum_mul]
  exact sum_congr rfl fun x _ => by rw [term]; ring

end IsFreeOrbit

end Kleinian.SubgroupTranslates
