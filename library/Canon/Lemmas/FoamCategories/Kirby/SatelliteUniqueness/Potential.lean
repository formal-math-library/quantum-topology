import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Potentials on an upward closed set of tuples of multiplicities

Units on the unit steps of an upward closed set in `ℕ^r`, one copy for each label, that commute
around every square, are the differences of a potential. If two labels are joined by edges along
which the units agree and that continue upwards, the potential can be taken equal at their ends.
The potential is the germ at infinity of the product along upward paths, so nothing is asked of
the part of `ℕ^r` outside the set.

## Main results

* `FoamCat.exists_potential`.
-/

namespace FoamCat

variable {G : Type*} [CommGroup G] {r : ℕ} {T : Type*}

/-- One step in the direction `i`. -/
def stepUp (s : Fin r → ℕ) (i : Fin r) : Fin r → ℕ := s + Pi.single i 1

/-- The steps in two directions commute. -/
theorem stepUp_comm (s : Fin r → ℕ) (i j : Fin r) :
    stepUp (stepUp s i) j = stepUp (stepUp s j) i :=
  add_right_comm _ _ _

/-- The number of steps left to `N`. -/
def deficit (s N : Fin r → ℕ) : ℕ := ∑ i, (N i - s i)

/-- A step in a direction with room is one step fewer to go. -/
theorem deficit_stepUp {s N : Fin r → ℕ} {i : Fin r} (h : s i < N i) :
    deficit (stepUp s i) N + 1 = deficit s N := by
  classical
  unfold deficit
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => N j - s j) (Finset.mem_univ i)]
  have hrest : ∀ j ∈ Finset.univ.erase i, N j - stepUp s i j = N j - s j := fun j hj => by
    simp [stepUp, Finset.ne_of_mem_erase hj]
  rw [Finset.sum_congr rfl hrest]
  simp [stepUp]
  omega

open Classical in
/-- The product of the units along an upward path to `N`. -/
noncomputable def pathProd (c : Fin r → T → (Fin r → ℕ) → G) (τ : T) (s N : Fin r → ℕ) : G :=
  if h : ∃ i, s i < N i then c h.choose τ s * pathProd c τ (stepUp s h.choose) N else 1
termination_by deficit s N
decreasing_by have := deficit_stepUp h.choose_spec; omega

variable (c : Fin r → T → (Fin r → ℕ) → G) (U : T → (Fin r → ℕ) → Prop)

/-- A path may begin in any direction with room. -/
theorem pathProd_step (hU : ∀ τ s i, U τ s → U τ (stepUp s i))
    (hsq : ∀ τ s i j, U τ s → c i τ s * c j τ (stepUp s i) = c j τ s * c i τ (stepUp s j))
    (τ : T) {s N : Fin r → ℕ} (hs : U τ s) {j : Fin r} (hj : s j < N j) :
    pathProd c τ s N = c j τ s * pathProd c τ (stepUp s j) N := by
  induction h : deficit s N using Nat.strong_induction_on generalizing s j with
  | _ d ih =>
    have hex : ∃ i, s i < N i := ⟨j, hj⟩
    rw [pathProd, dif_pos hex]
    obtain ⟨i, hi, hieq⟩ : ∃ i, s i < N i ∧ hex.choose = i := ⟨_, hex.choose_spec, rfl⟩
    rw [hieq]
    rcases eq_or_ne i j with rfl | hne
    · rfl
    have hi' : stepUp s j i < N i := by simpa [stepUp, hne] using hi
    have hj' : stepUp s i j < N j := by simpa [stepUp, hne.symm] using hj
    rw [ih _ (by have := deficit_stepUp hi; omega) (hU τ s i hs) hj' rfl,
      ih _ (by have := deficit_stepUp hj; omega) (hU τ s j hs) hi' rfl, ← mul_assoc, ← mul_assoc,
      hsq τ s i j hs, stepUp_comm s i j]

/-- Along an edge between two labels that continues upwards the products agree. -/
theorem pathProd_eq_of_edge {R : T → T → (Fin r → ℕ) → Prop}
    (hR : ∀ τ τ' s, R τ τ' s → ∀ i, R τ τ' (stepUp s i) ∧ c i τ s = c i τ' s)
    {τ τ' : T} {s N : Fin r → ℕ} (h : R τ τ' s) : pathProd c τ s N = pathProd c τ' s N := by
  induction hd : deficit s N using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    rw [pathProd.eq_def c τ, pathProd.eq_def c τ']
    split_ifs with hex
    · rw [(hR τ τ' s h _).2,
        ih _ (by have := deficit_stepUp hex.choose_spec; omega) (hR τ τ' s h _).1 rfl]
    · rfl

/-- **Potentials exist**: units on the steps of an upward closed set that commute around squares
are differences of a potential, equal at the two ends of every edge between labels that
continues upwards with the same units. -/
theorem exists_potential (hU : ∀ τ s i, U τ s → U τ (stepUp s i))
    (hsq : ∀ τ s i j, U τ s → c i τ s * c j τ (stepUp s i) = c j τ s * c i τ (stepUp s j))
    (R : T → T → (Fin r → ℕ) → Prop)
    (hR : ∀ τ τ' s, R τ τ' s → ∀ i, R τ τ' (stepUp s i) ∧ c i τ s = c i τ' s) :
    ∃ f : T → (Fin r → ℕ) → G, (∀ τ s i, U τ s → f τ (stepUp s i) = c i τ s * f τ s) ∧
      ∀ τ τ' s, U τ s → U τ' s → R τ τ' s → f τ' s = f τ s := by
  classical
  -- two points are related when their germs differ by a constant
  let rel (x y : T × (Fin r → ℕ)) : Prop :=
    ∃ a : G, ∃ N₀ : Fin r → ℕ, ∀ N, N₀ ≤ N → pathProd c x.1 x.2 N = a * pathProd c y.1 y.2 N
  have refl : ∀ x, rel x x := fun x => ⟨1, 0, fun N _ => (one_mul _).symm⟩
  have symm : ∀ {x y}, rel x y → rel y x := fun ⟨a, N₀, h⟩ =>
    ⟨a⁻¹, N₀, fun N hN => by rw [h N hN, inv_mul_cancel_left]⟩
  have trans : ∀ {x y z}, rel x y → rel y z → rel x z := fun ⟨a, N₀, h⟩ ⟨b, N₁, h'⟩ =>
    ⟨a * b, N₀ ⊔ N₁, fun N hN => by
      rw [h N (le_trans le_sup_left hN), h' N (le_trans le_sup_right hN), mul_assoc]⟩
  let S : Setoid (T × (Fin r → ℕ)) := ⟨rel, ⟨refl, symm, trans⟩⟩
  let rep (x : T × (Fin r → ℕ)) : T × (Fin r → ℕ) := (Quotient.mk S x).out
  have hrep : ∀ x, rel x (rep x) := fun x => symm (Quotient.exact ((Quotient.mk S x).out_eq))
  let g (x : T × (Fin r → ℕ)) : G := (hrep x).choose
  have hg : ∀ x, ∃ N₀ : Fin r → ℕ, ∀ N, N₀ ≤ N →
      pathProd c x.1 x.2 N = g x * pathProd c (rep x).1 (rep x).2 N :=
    fun x => (hrep x).choose_spec
  have key : ∀ {x y} (a : G) (N₀ : Fin r → ℕ),
      (∀ N, N₀ ≤ N → pathProd c x.1 x.2 N = a * pathProd c y.1 y.2 N) → g x = a * g y := by
    intro x y a N₀ h
    have hxy : rep x = rep y := congrArg Quotient.out (Quotient.sound ⟨a, N₀, h⟩)
    obtain ⟨N₁, h₁⟩ := hg x
    obtain ⟨N₂, h₂⟩ := hg y
    have e := h₁ (N₀ ⊔ N₁ ⊔ N₂) (le_trans le_sup_right le_sup_left)
    rw [h _ (le_trans le_sup_left le_sup_left), h₂ _ le_sup_right, hxy, ← mul_assoc] at e
    exact (mul_right_cancel e).symm
  refine ⟨fun τ s => (g (τ, s))⁻¹, fun τ s i hs => ?_, fun τ τ' s hs hs' h => ?_⟩
  · have := key (x := (τ, s)) (y := (τ, stepUp s i)) (c i τ s) (stepUp s i) fun N hN =>
      pathProd_step c U hU hsq τ hs (lt_of_lt_of_le (by simp [stepUp]) (hN i))
    change (g (τ, stepUp s i))⁻¹ = c i τ s * (g (τ, s))⁻¹
    rw [this, mul_inv, mul_inv_cancel_left]
  · have := key (x := (τ, s)) (y := (τ', s)) 1 0 fun N _ => by
      rw [one_mul]; exact pathProd_eq_of_edge c hR h
    change (g (τ', s))⁻¹ = (g (τ, s))⁻¹
    rw [this, one_mul]

end FoamCat
