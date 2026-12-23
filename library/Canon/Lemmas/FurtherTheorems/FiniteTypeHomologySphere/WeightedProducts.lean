/-
Functions on a group which vanish on products of many differences in its group ring.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.NoncommRing

/-!
# Products of differences in a group with an N-series

Let `H 1 ⊇ H 2 ⊇ ⋯` be subgroups of `G` with `[H i, H j] ⊆ H (i + j)`.  The products
`w (1 - x₁) ⋯ (1 - x_m)` in the group ring, with `w` in `H 1`, `x_i` in `H d_i` and
`d₁ + ⋯ + d_m ≥ N`, span a group.  A function on `G` vanishes on it when `N ≥ n`, if `H n` is
trivial and every element of `H d` is, up to `H (d + 1)`, a product of elements under which the
function is invariant on one side and of a central one which adds a constant.

## Main definitions

* `FurtherTheorems.FiniteTypeHomologySphere.weighted H m N`: the span.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.lift_eq_zero_of_mem_weighted`.
-/

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open FreeAbelianGroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The span of the products `w (1 - x₁) ⋯ (1 - x_m)` in the group ring with `w ∈ H 1`,
`x_i ∈ H d_i` for some `d_i ≥ 1` and `d₁ + ⋯ + d_m ≥ N`. -/
def weighted (H : ℕ → Subgroup G) : ℕ → ℕ → AddSubgroup (FreeAbelianGroup G)
  | 0, N => if N = 0 then AddSubgroup.closure (of '' (H 1 : Set G)) else ⊥
  | m + 1, N => AddSubgroup.closure {y | ∃ N' d, 1 ≤ d ∧ N ≤ N' + d ∧
      ∃ u ∈ weighted H m N', ∃ x ∈ H d, y = u * (1 - of x)}

variable {H : ℕ → Subgroup G} {m n N : ℕ} {u : FreeAbelianGroup G}

/-- Elements of the first subgroup are empty products. -/
theorem of_mem_weighted {w : G} (hw : w ∈ H 1) : of w ∈ weighted H 0 0 := by
  rw [weighted, if_pos rfl]
  exact AddSubgroup.subset_closure ⟨w, hw, rfl⟩

/-- One more difference. -/
theorem mul_one_sub_mem_weighted {d M : ℕ} (hu : u ∈ weighted H m N) (hd : 1 ≤ d) {x : G}
    (hx : x ∈ H d) (hM : M ≤ N + d) : u * (1 - of x) ∈ weighted H (m + 1) M :=
  AddSubgroup.subset_closure ⟨N, d, hd, hM, u, hu, x, hx, rfl⟩

/-- Enough weight leaves nothing when the series ends. -/
theorem eq_zero_of_mem_weighted (hanti : ∀ i j, 1 ≤ i → i ≤ j → H j ≤ H i) (hn : H n = ⊥)
    (hn' : 1 ≤ n) : ∀ (m N : ℕ) (u : FreeAbelianGroup G), u ∈ weighted H m N → m * n ≤ N →
      1 ≤ N → u = 0
  | 0, N, u, hu, _, hN => by
    rwa [weighted, if_neg (by omega), AddSubgroup.mem_bot] at hu
  | m + 1, N, u, hu, h, hN => by
    induction hu using AddSubgroup.closure_induction with
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | neg a _ ha => rw [ha, neg_zero]
    | mem y hy =>
      obtain ⟨N', d, hd, hN', u, hu, x, hx, rfl⟩ := hy
      rw [Nat.succ_mul] at h
      by_cases hdn : n ≤ d
      · have := hanti n d hn' hdn hx
        rw [hn, Subgroup.mem_bot] at this
        rw [this, of_one, sub_self, mul_zero]
      · rw [eq_zero_of_mem_weighted hanti hn hn' m N' u hu (by omega) (by omega), zero_mul]

/-- Products with a difference have augmentation zero. -/
theorem liftMonoid_one_eq_zero (hu : u ∈ weighted H (m + 1) N) :
    liftMonoid (1 : G →* ℤ) u = 0 := by
  induction hu using AddSubgroup.closure_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | neg a _ ha => rw [map_neg, ha, neg_zero]
  | mem y hy =>
    obtain ⟨N', d, -, -, u, -, x, -, rfl⟩ := hy
    rw [map_mul, map_sub (liftMonoid (1 : G →* ℤ)), map_one (liftMonoid (1 : G →* ℤ)),
      liftMonoid_coe, lift_apply_of, MonoidHom.one_apply, sub_self, mul_zero]

/-- A homomorphism of groups with series keeps products. -/
theorem map_mem_weighted {G' : Type*} [Group G'] {H' : ℕ → Subgroup G'} (f : G →* G')
    (hf : ∀ d, ∀ x ∈ H d, f x ∈ H' d) : ∀ (m N : ℕ) (u : FreeAbelianGroup G),
      u ∈ weighted H m N → map f u ∈ weighted H' m N
  | 0, N, u, hu => by
    by_cases hN : N = 0
    · rw [weighted, if_pos hN] at hu ⊢
      induction hu using AddSubgroup.closure_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | neg a _ ha => rw [map_neg]; exact neg_mem ha
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        rw [map_of_apply]
        exact AddSubgroup.subset_closure ⟨_, hf 1 w hw, rfl⟩
    · rw [weighted, if_neg hN, AddSubgroup.mem_bot] at hu ⊢
      rw [hu, map_zero]
  | m + 1, N, u, hu => by
    induction hu using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
    | mem y hy =>
      obtain ⟨N', d, hd, hN', u, hu, x, hx, rfl⟩ := hy
      have e : map f (u * (1 - of x)) = map f u * (1 - of (f x)) := by
        have h := map_mul (liftMonoid (ofMulHom.comp f)) u (1 - of x)
        rw [map_sub (liftMonoid (ofMulHom.comp f)), map_one (liftMonoid (ofMulHom.comp f)),
          liftMonoid_coe, lift_apply_of] at h
        exact h
      rw [e]
      exact mul_one_sub_mem_weighted (map_mem_weighted f hf m N' u hu) hd (hf d x hx) hN'

section

variable (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → ∀ x ∈ H i, ∀ y ∈ H j, ⁅x, y⁆ ∈ H (i + j))

include hcomm

/-- Two elements commute up to a factor of more weight. -/
theorem of_mul_sub {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : G} (hx : x ∈ H i) (hy : y ∈ H j) :
    ∃ c ∈ H (i + j), of x * of y - of y * of x = -(of (y * x) * (1 - of c)) := by
  refine ⟨⁅x⁻¹, y⁻¹⁆, hcomm i j hi hj _ (inv_mem hx) _ (inv_mem hy), ?_⟩
  rw [mul_sub, mul_one, neg_sub, ← of_mul, ← of_mul, ← of_mul, commutatorElement_def]
  simp [mul_assoc]

variable (hanti : ∀ i j, 1 ≤ i → i ≤ j → H j ≤ H i)

include hanti

/-- Conjugation keeps the weight. -/
theorem conj_mem {d : ℕ} (hd : 1 ≤ d) {g x : G} (hg : g ∈ H 1) (hx : x ∈ H d) :
    g * x * g⁻¹ ∈ H d := by
  have h := mul_mem (hanti d (1 + d) hd (by omega) (hcomm 1 d le_rfl hd g hg x hx)) hx
  rwa [commutatorElement_def, inv_mul_cancel_right] at h

/-- Group elements on the right keep the weight. -/
theorem mul_of_mem_weighted {g : G} (hg : g ∈ H 1) : ∀ (m N : ℕ) (u : FreeAbelianGroup G),
    u ∈ weighted H m N → u * of g ∈ weighted H m N
  | 0, N, u, hu => by
    by_cases hN : N = 0
    · rw [weighted, if_pos hN] at hu ⊢
      induction hu using AddSubgroup.closure_induction with
      | zero => rw [zero_mul]; exact zero_mem _
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
      | neg a _ ha => rw [neg_mul]; exact neg_mem ha
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        rw [← of_mul]
        exact AddSubgroup.subset_closure ⟨_, mul_mem hw hg, rfl⟩
    · rw [weighted, if_neg hN, AddSubgroup.mem_bot] at hu ⊢
      rw [hu, zero_mul]
  | m + 1, N, u, hu => by
    induction hu using AddSubgroup.closure_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | neg a _ ha => rw [neg_mul]; exact neg_mem ha
    | mem y hy =>
      obtain ⟨N', d, hd, hN', u, hu, x, hx, rfl⟩ := hy
      have e : u * (1 - of x) * of g = u * of g * (1 - of (g⁻¹ * x * g)) := by
        simp only [mul_sub, sub_mul, mul_one, mul_assoc, ← of_mul, mul_inv_cancel_left]
      rw [e]
      refine mul_one_sub_mem_weighted (mul_of_mem_weighted hg m N' u hu) hd ?_ hN'
      simpa using conj_mem hcomm hanti hd (inv_mem hg) hx

/-- A group element moves across a product up to products of more weight or fewer factors. -/
theorem commute_mem_weighted {d : ℕ} (hd : 1 ≤ d) {b : G} (hb : b ∈ H d) :
    ∀ (m N : ℕ) (u : FreeAbelianGroup G), u ∈ weighted H m N →
      of b * u - u * of b ∈ weighted H m (N + d) ⊔ weighted H (m + 1) (N + d + 1)
  | 0, N, u, hu => by
    by_cases hN : N = 0
    · subst hN
      rw [weighted, if_pos rfl] at hu
      refine AddSubgroup.mem_sup_right ?_
      induction hu using AddSubgroup.closure_induction with
      | zero => rw [zero_mul, mul_zero, sub_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem hx hy
      | neg a _ ha => rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub]; exact neg_mem ha
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        obtain ⟨c, hc, e⟩ := of_mul_sub hcomm hd le_rfl hb hw
        rw [e]
        exact neg_mem (mul_one_sub_mem_weighted
          (of_mem_weighted (mul_mem hw (hanti 1 d le_rfl hd hb))) (by omega) hc (by omega))
    · rw [weighted, if_neg hN, AddSubgroup.mem_bot] at hu
      rw [hu, mul_zero, zero_mul, sub_zero]
      exact zero_mem _
  | m + 1, N, u, hu => by
    induction hu using AddSubgroup.closure_induction with
    | zero => rw [zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem hx hy
    | neg a _ ha => rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub]; exact neg_mem ha
    | mem y hy =>
      obtain ⟨N', e, he, hN', u, hu, x, hx, rfl⟩ := hy
      obtain ⟨c, hc, ec⟩ := of_mul_sub hcomm he hd hx hb
      have key : of b * (u * (1 - of x)) - u * (1 - of x) * of b =
          (of b * u - u * of b) * (1 - of x) + u * (of x * of b - of b * of x) := by
        noncomm_ring
      rw [key, ec, mul_neg, ← mul_assoc]
      refine add_mem ?_ (AddSubgroup.mem_sup_left (neg_mem (mul_one_sub_mem_weighted
        (mul_of_mem_weighted hcomm hanti (mul_mem (hanti 1 d le_rfl hd hb)
          (hanti 1 e le_rfl he hx)) m N' u hu) (by omega) hc (by omega))))
      obtain ⟨y, hy, z, hz, h⟩ := AddSubgroup.mem_sup.1 (commute_mem_weighted hd hb m N' u hu)
      rw [← h, add_mul]
      exact AddSubgroup.add_mem_sup (mul_one_sub_mem_weighted hy he hx (by omega))
        (mul_one_sub_mem_weighted hz he hx (by omega))

/-- **Functions that split vanish on products of much weight.**  Let `H n` be trivial and let every
element of `H d` be a product `y' l z r` of elements of `H d`, with `y'` in `H (d + 1)`, such that
`φ` is invariant under `l` on the left and under `r` on the right, and `z` is central and adds a
constant to `φ`.  Then `φ` vanishes on products of differences of weight at least `n`. -/
theorem lift_eq_zero_of_mem_weighted {A : Type*} [AddCommGroup A] (φ : G → A) (hn : H n = ⊥)
    (hn' : 1 ≤ n)
    (hφ : ∀ d, 1 ≤ d → ∀ x ∈ H d, ∃ y ∈ H (d + 1), ∃ l ∈ H d, ∃ z ∈ H d, ∃ r ∈ H d,
      x = y * l * z * r ∧ (∀ g, φ (l * g) = φ g) ∧ (∀ g, φ (g * r) = φ g) ∧
        (∀ g, g * z = z * g) ∧ ∃ a, ∀ g, φ (g * z) = φ g + a) :
    ∀ (m N : ℕ) (u : FreeAbelianGroup G), u ∈ weighted H m N → n ≤ N → lift φ u = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  suffices key : ∀ j N, m * n ≤ N + j → ∀ u ∈ weighted H m N, n ≤ N → lift φ u = 0 from
    fun N u hu hN => key (m * n) N (by omega) u hu hN
  intro j
  induction j with
  | zero =>
    intro N h u hu hN
    rw [eq_zero_of_mem_weighted hanti hn hn' m N u hu h (by omega), map_zero]
  | succ j ihj =>
    intro N h u hu hN
    rcases m with _ | _ | m
    · rw [eq_zero_of_mem_weighted hanti hn hn' 0 N u hu (by omega) (by omega), map_zero]
    · rw [eq_zero_of_mem_weighted hanti hn hn' 1 N u hu (by omega) (by omega), map_zero]
    induction hu using AddSubgroup.closure_induction with
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
    | mem v hv =>
      obtain ⟨N', d, hd, hN', u, hu, x, hx, rfl⟩ := hv
      obtain ⟨y, hy, l, hl, z, hz, r, hr, rfl, hφl, hφr, hzc, a, hza⟩ := hφ d hd x hx
      have hl1 := hanti 1 d le_rfl hd hl
      have hz1 := hanti 1 d le_rfl hd hz
      have hr1 := hanti 1 d le_rfl hd hr
      have e : u * (1 - of (y * l * z * r)) = (u - u * of r) + (u * of r - u * of r * of z) +
          (u * of (z * r) - of l * (u * of (z * r))) +
          (of l * u - u * of l) * of (z * r) + u * (1 - of y) * of (l * z * r) := by
        have hzr : of z * of r = of r * of z := by rw [← of_mul, ← of_mul, hzc r]
        simp only [of_mul, mul_assoc, sub_mul, mul_sub, mul_one, hzr]
        noncomm_ring
      have hl' : ∀ v, lift φ (of l * v) = lift φ v := fun v => by
        induction v using FreeAbelianGroup.induction_on with
        | zero => rw [mul_zero]
        | of g => rw [← of_mul, lift_apply_of, lift_apply_of, hφl]
        | neg g h => rw [mul_neg, map_neg, map_neg, h]
        | add v w hv hw => rw [mul_add, map_add, map_add, hv, hw]
      have hr' : ∀ v, lift φ (v * of r) = lift φ v := fun v => by
        induction v using FreeAbelianGroup.induction_on with
        | zero => rw [zero_mul]
        | of g => rw [← of_mul, lift_apply_of, lift_apply_of, hφr]
        | neg g h => rw [neg_mul, map_neg, map_neg, h]
        | add v w hv hw => rw [add_mul, map_add, map_add, hv, hw]
      have hz' : ∀ v, lift φ (v * of z) = lift φ v + liftMonoid (1 : G →* ℤ) v • a := fun v => by
        induction v using FreeAbelianGroup.induction_on with
        | zero => simp
        | of g => rw [← of_mul, lift_apply_of, lift_apply_of, hza]; simp
        | neg g h => rw [neg_mul, map_neg, map_neg, map_neg, h, neg_smul, neg_add]
        | add v w hv hw =>
          rw [add_mul, map_add, map_add, map_add, hv, hw, add_smul, add_add_add_comm]
      have hlu : lift φ ((of l * u - u * of l) * of (z * r)) = 0 := by
        obtain ⟨v, hv, w, hw, h'⟩ :=
          AddSubgroup.mem_sup.1 (commute_mem_weighted hcomm hanti hd hl (m + 1) N' u hu)
        rw [← h', add_mul, map_add,
          ihm (m + 1) (by omega) (N' + d) _ (mul_of_mem_weighted hcomm hanti (mul_mem hz1 hr1)
            _ _ v hv) (by omega),
          ihj (N' + d + 1) (by omega) _ (mul_of_mem_weighted hcomm hanti (mul_mem hz1 hr1)
            _ _ w hw) (by omega), add_zero]
      have hy' : lift φ (u * (1 - of y) * of (l * z * r)) = 0 :=
        ihj (N' + d + 1) (by omega) _ (mul_of_mem_weighted hcomm hanti
          (mul_mem (mul_mem hl1 hz1) hr1) _ _ _
            (mul_one_sub_mem_weighted hu (by omega) hy (by omega))) (by omega)
      rw [e, map_add, map_add, map_add, map_add, hlu, hy', map_sub, map_sub, map_sub, hr', hl',
        hz', map_mul (liftMonoid (1 : G →* ℤ)) u, liftMonoid_one_eq_zero hu, hr']
      simp

end

end FurtherTheorems.FiniteTypeHomologySphere
