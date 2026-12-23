/-
Elimination of a triangular matching from an endomorphism whose square is a scalar.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Order
import Mathlib.Order.WellFounded
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Ring

/-!
# Elimination of a matching

Let a square matrix `D` have a set of rows `low`, matched by `p` with columns, such that the block
from `low` to the partners is triangular in a rank with invertible diagonal.  Then the remaining
indices carry a reduced matrix `J` with an intertwiner `I` from them: `I * D = J * I`, the row of
`I` at `v` being the vector `v` corrected on `low`.  If `D * D` is a scalar, `J * J` is the same
scalar, and a grading of the entries that is multiplicative passes to `I` and `J`.

## Main results

* `Matrix.exists_triangular_elimination`.
-/

namespace Matrix

variable {R ι β : Type*} [CommRing R] [Fintype ι] [LinearOrder β]

open Finset

/-- A row supported on `low` that kills all partners is zero. -/
theorem eq_zero_of_triangular {D : Matrix ι ι R} {low : ι → Prop} {p : ι → ι} {rank : ι → β}
    {e : ι → R} (he : ∀ x, low x → e x * D x (p x) = 1)
    (hlt : ∀ x x', low x → low x' → x' ≠ x → D x' (p x) ≠ 0 → rank x < rank x') {f : ι → R}
    (hf : ∀ x, ¬ low x → f x = 0) (h : ∀ x, low x → ∑ y, f y * D y (p x) = 0) : f = 0 := by
  classical
  have hwf : WellFounded fun a b : ι => rank b < rank a :=
    haveI : IsTrans ι fun a b => rank b < rank a := ⟨fun _ _ _ h h' => h'.trans h⟩
    haveI : Std.Irrefl fun a b : ι => rank b < rank a := ⟨fun a => lt_irrefl _⟩
    Finite.wellFounded_of_trans_of_irrefl _
  funext x
  induction x using hwf.induction with
  | h x ih =>
    by_cases hx : low x
    · have h1 := h x hx
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (fun hn => absurd (mem_univ x) hn)] at h1
      · calc f x = e x * D x (p x) * f x := by rw [he x hx, one_mul]
          _ = e x * (f x * D x (p x)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      · by_cases hy' : low y
        · by_cases hD : D y (p x) = 0
          · rw [hD, mul_zero]
          · rw [ih y (hlt x y hx hy' hy hD), Pi.zero_apply, zero_mul]
        · rw [hf y hy', zero_mul]
    · exact hf x hx

/-- **Elimination.**  The indices are the kept ones, the lower and their partners. -/
theorem exists_triangular_elimination [DecidableEq ι] (D : Matrix ι ι R) (keep low : ι → Prop)
    (p : ι → ι) (rank : ι → β) (e : ι → R)
    (hcover : ∀ x, keep x ∨ low x ∨ ∃ x', low x' ∧ p x' = x)
    (hkl : ∀ x, low x → ¬ keep x) (hkp : ∀ x, low x → ¬ keep (p x))
    (hlp : ∀ x, low x → ¬ low (p x))
    (he : ∀ x, low x → e x * D x (p x) = 1)
    (hlt : ∀ x x', low x → low x' → x' ≠ x → D x' (p x) ≠ 0 → rank x < rank x')
    (T : ℤ → ι → ι → AddSubgroup R) (hone : ∀ x, keep x → (1 : R) ∈ T 0 x x)
    (hmul : ∀ a b x y z, ∀ r ∈ T a x y, ∀ s ∈ T b y z, r * s ∈ T (a + b) x z)
    (hD : ∀ x y, D x y ∈ T 1 x y) (hT : ∀ x, low x → e x ∈ T (-1) (p x) x)
    {ω : R} (hDD : D * D = ω • 1) :
    ∃ I J : Matrix ι ι R, (∀ v, keep v → I v v = 1) ∧
      (∀ v x, I v x ≠ 0 → keep v ∧ (x = v ∨ low x)) ∧
      (∀ v u, J v u ≠ 0 → keep v ∧ keep u) ∧ I * D = J * I ∧
      (∀ v u, keep v → keep u → (J * J) v u = (ω • (1 : Matrix ι ι R)) v u) ∧
      (∀ v x, I v x ∈ T 0 v x) ∧ ∀ v u, J v u ∈ T 1 v u := by
  classical
  have hwf : WellFounded fun a b : ι => rank b < rank a :=
    haveI : IsTrans ι fun a b => rank b < rank a := ⟨fun _ _ _ h h' => h'.trans h⟩
    haveI : Std.Irrefl fun a b : ι => rank b < rank a := ⟨fun a => lt_irrefl _⟩
    Finite.wellFounded_of_trans_of_irrefl _
  -- the corrections
  obtain ⟨L, hL⟩ : ∃ L : ι → ι → R, ∀ v x, L v x = if keep v ∧ low x then
      -(D v (p x) + ∑ y, if low y ∧ rank x < rank y then L v y * D y (p x) else 0) * e x
      else 0 := by
    let F : ι → ∀ x : ι, (∀ y, rank x < rank y → R) → R := fun v x L =>
      if keep v ∧ low x then
        -(D v (p x) + ∑ y, if h : low y ∧ rank x < rank y then L y h.2 * D y (p x) else 0) * e x
      else 0
    refine ⟨fun v => hwf.fix (F v), fun v x => ?_⟩
    dsimp only
    rw [hwf.fix_eq]
    simp only [F, dite_eq_ite]
  set I : Matrix ι ι R := Matrix.of fun v x =>
    (if keep v ∧ x = v then 1 else 0) + L v x with hI
  have hL0 : ∀ v x, ¬ (keep v ∧ low x) → L v x = 0 := fun v x h => by rw [hL, if_neg h]
  have hupper : ∀ v x, keep v → low x → (I * D) v (p x) = 0 := by
    intro v x hv hx
    rw [mul_apply]
    simp only [hI, of_apply, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, hv, true_and,
      sum_ite_eq', mem_univ, if_true]
    rw [← Finset.add_sum_erase _ _ (mem_univ x)]
    have herase : ∑ y ∈ univ.erase x, L v y * D y (p x) =
        ∑ y, if low y ∧ rank x < rank y then L v y * D y (p x) else 0 := by
      rw [← Finset.add_sum_erase univ
        (fun y => if low y ∧ rank x < rank y then L v y * D y (p x) else 0) (mem_univ x),
        if_neg (fun h => lt_irrefl _ h.2), zero_add]
      refine sum_congr rfl fun y hy => ?_
      split_ifs with h
      · rfl
      · by_cases hy' : low y
        · by_contra hne
          exact h ⟨hy', hlt x y hx hy' (mem_erase.1 hy).1 (right_ne_zero_of_mul hne)⟩
        · rw [hL0 v y (fun h => hy' h.2), zero_mul]
    rw [herase, hL v x, if_pos ⟨hv, hx⟩, mul_assoc (-_), he x hx, mul_one]
    ring
  set J : Matrix ι ι R := Matrix.of fun v u => if keep v ∧ keep u then (I * D) v u else 0 with hJ
  have hIkeep : ∀ v u, keep u → I v u = if keep v ∧ u = v then 1 else 0 := fun v u hu => by
    rw [hI, of_apply, hL0 v u fun h => hkl u h.2 hu, add_zero]
  have hIrow : ∀ v x, ¬ keep v → I v x = 0 := fun v x hv => by
    rw [hI, of_apply, hL0 v x fun h => hv h.1, if_neg fun h => hv h.1, add_zero]
  have hIv : ∀ v x, I v x ≠ 0 → keep v ∧ (x = v ∨ low x) := fun v x h => by
    by_contra hc
    refine h ?_
    rw [hI, of_apply, hL0 v x fun hh => hc ⟨hh.1, Or.inr hh.2⟩,
      if_neg fun hh => hc ⟨hh.1, Or.inl hh.2⟩, add_zero]
  have hJzero : ∀ v u, ¬ (keep v ∧ keep u) → J v u = 0 := fun v u h => by
    rw [hJ, of_apply, if_neg h]
  -- the difference is supported on the lower indices and kills the partners
  have hJI : ∀ v u, keep u → (J * I) v u = J v u := fun v u hu => by
    rw [mul_apply, sum_eq_single u]
    · rw [hIkeep u u hu, if_pos ⟨hu, rfl⟩, mul_one]
    · intro w _ hw
      rw [hIkeep w u hu, if_neg fun h => hw h.2.symm, mul_zero]
    · exact fun h => absurd (mem_univ u) h
  have hJIp : ∀ v x, low x → (J * I) v (p x) = 0 := fun v x hx => by
    rw [mul_apply]
    refine sum_eq_zero fun w _ => ?_
    by_contra h
    obtain ⟨hw, h1 | h1⟩ := hIv w (p x) (right_ne_zero_of_mul h)
    · exact hkp x hx (h1 ▸ hw)
    · exact hlp x hx h1
  have hIDrow : ∀ v x, ¬ keep v → (I * D) v x = 0 := fun v x hv => by
    rw [mul_apply]
    exact sum_eq_zero fun w _ => by rw [hIrow v w hv, zero_mul]
  have hcomm : I * D = J * I := by
    refine Matrix.ext fun v x => sub_eq_zero.1 ?_
    have hX : (fun y => (I * D) v y - (J * I) v y) = (0 : ι → R) := by
      refine eq_zero_of_triangular he hlt (fun y hy => ?_) fun y hy => ?_
      · rcases hcover y with h | h | ⟨y', hy', rfl⟩
        · rw [hJI v y h, hJ, of_apply]
          by_cases hv : keep v
          · rw [if_pos ⟨hv, h⟩, sub_self]
          · rw [if_neg fun hh => hv hh.1, hIDrow v y hv, sub_self]
        · exact absurd h hy
        · rw [hJIp v y' hy', sub_zero]
          by_cases hv : keep v
          · exact hupper v y' hv hy'
          · exact hIDrow v _ hv
      · have h1 : ((I * D - J * I) * D) v (p y) = 0 := by
          rw [sub_mul, Matrix.mul_assoc, hDD, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one,
            sub_apply, smul_apply, smul_eq_mul, mul_apply]
          have hIp : I v (p y) = 0 := by
            by_contra h
            obtain ⟨hv, h1 | h1⟩ := hIv v (p y) h
            · exact hkp y hy (h1 ▸ hv)
            · exact hlp y hy h1
          rw [hIp, mul_zero, zero_sub, neg_eq_zero]
          refine sum_eq_zero fun w _ => ?_
          by_cases hw : keep w
          · rw [hupper w y hw hy, mul_zero]
          · rw [hJzero v w fun h => hw h.2, zero_mul]
        rw [mul_apply] at h1
        simpa only [sub_apply] using h1
    exact congrFun hX x
  have hTI : ∀ v x, L v x ∈ T 0 v x := fun v x => by
    induction x using hwf.induction with
    | h x ih =>
      rw [hL]
      split_ifs with h
      · refine hmul 1 (-1) v (p x) x _ (neg_mem (add_mem (hD _ _) (sum_mem fun y _ => ?_))) _
          (hT x h.2)
        split_ifs with h'
        · exact hmul 0 1 v y _ _ (ih y h'.2) _ (hD _ _)
        · exact zero_mem _
      · exact zero_mem _
  have hTI' : ∀ v x, I v x ∈ T 0 v x := fun v x => by
    rw [hI, of_apply]
    refine add_mem ?_ (hTI v x)
    split_ifs with h
    · rw [h.2]; exact hone v h.1
    · exact zero_mem _
  refine ⟨I, J, fun v hv => by rw [hIkeep v v hv, if_pos ⟨hv, rfl⟩], hIv, fun v u h => ?_, hcomm,
    fun v u hv hu => ?_, hTI', fun v u => ?_⟩
  · by_contra hc
    exact h (hJzero v u hc)
  · have h1 : J * J * I = ω • I := by
      rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hDD,
        Matrix.mul_smul, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 v) u
    rw [mul_apply, sum_eq_single u, hIkeep u u hu, if_pos ⟨hu, rfl⟩, mul_one, smul_apply,
      hIkeep v u hu] at h2
    · rw [h2, smul_apply, one_apply]
      simp [hv, eq_comm]
    · intro w _ hw
      rw [hIkeep w u hu, if_neg fun h => hw h.2.symm, mul_zero]
    · exact fun h => absurd (mem_univ u) h
  · rw [hJ, of_apply]
    split_ifs with h
    · rw [mul_apply]
      exact sum_mem fun w _ => by simpa using hmul 0 1 v w u _ (hTI' v w) _ (hD w u)
    · exact zero_mem _

end Matrix
