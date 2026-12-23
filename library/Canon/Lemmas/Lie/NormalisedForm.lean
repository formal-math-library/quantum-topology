import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Data.PNat.Basic
import Canon.Lemmas.Lie.ChevalleyDualForm

/-!
# Lemmas for the normalised invariant form

* `LinearMap.BilinForm.lieInvariant_iff_forall_apply_lie`: the two usual ways to write the
  invariance of a bilinear form on a Lie algebra.
* `LinearMap.BilinForm.isSymm_smul`, `LinearMap.BilinForm.nondegenerate_smul`: multiples of
  symmetric and of nondegenerate forms.
* `PNat.eq_of_forall_mul_eq_mul`: two proportional families of positive integers, each without
  a common divisor, are equal.
* `LieAlgebra.Basis.cast_A_diag`: the Cartan matrix of Chevalley generators has the diagonal
  entries `2`.
* The values of the trace forms of `sl₂` and `sp₄` on the pairs `e i`, `f i` of Chevalley
  generators.
-/

namespace LinearMap.BilinForm

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- A bilinear form on a Lie algebra is invariant, `B ⁅x, y⁆ z = -B y ⁅x, z⁆`, exactly when
`B ⁅x, y⁆ z = B x ⁅y, z⁆` for all `x`, `y`, `z`. -/
theorem lieInvariant_iff_forall_apply_lie (B : LinearMap.BilinForm K g) :
    B.lieInvariant g ↔ ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  constructor
  · intro h x y z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, h y x z, neg_neg]
  · intro h x y z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, h y x z]

/-- A multiple of a symmetric form is symmetric. -/
theorem isSymm_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (h : B.IsSymm) (c : K) : (c • B).IsSymm :=
  ⟨fun x y => by simp only [LinearMap.smul_apply, h.eq x y]⟩

/-- A multiple, not zero, of a nondegenerate form is nondegenerate. -/
theorem nondegenerate_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (h : B.Nondegenerate) {c : K} (hc : c ≠ 0) :
    (c • B).Nondegenerate :=
  ⟨fun x hx => h.1 x fun y => (mul_eq_zero.mp (hx y)).resolve_left hc,
    fun y hy => h.2 y fun x => (mul_eq_zero.mp (hy x)).resolve_left hc⟩

end LinearMap.BilinForm

namespace PNat

/-- If `d' j` divides `d j * d' i` for all `i` and the `d' i` have no common divisor but `1`,
then `d' j` divides `d j`. -/
theorem dvd_of_forall_dvd_mul {ι : Type*} (d d' : ι → ℕ+)
    (hd' : ∀ m : ℕ, (∀ i, m ∣ d' i) → m = 1) (j : ι)
    (h : ∀ i, (d' j : ℕ) ∣ d j * d' i) : (d' j : ℕ) ∣ d j := by
  have hg : 0 < Nat.gcd (d j) (d' j) := Nat.gcd_pos_of_pos_left _ (d j).pos
  have hcop : Nat.Coprime ((d' j : ℕ) / Nat.gcd (d j) (d' j)) ((d j : ℕ) / Nat.gcd (d j) (d' j)) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  have hq : (d' j : ℕ) / Nat.gcd (d j) (d' j) = 1 := by
    refine hd' _ fun i => hcop.dvd_of_dvd_mul_left ?_
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (d j : ℕ) (d' j)
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right (d j : ℕ) (d' j)
    have h1 := h i
    rw [Nat.div_eq_of_eq_mul_right hg ha, Nat.div_eq_of_eq_mul_right hg ha']
    rw [ha] at h1
    nth_rewrite 1 [ha'] at h1
    rw [mul_assoc] at h1
    exact (Nat.mul_dvd_mul_iff_left hg).1 h1
  have h2 : (d' j : ℕ) = Nat.gcd (d j) (d' j) := by
    have := Nat.eq_mul_of_div_eq_right (Nat.gcd_dvd_right (d j : ℕ) (d' j)) hq
    rwa [mul_one] at this
  rw [h2]
  exact Nat.gcd_dvd_left _ _

/-- Two proportional families of positive integers, each without a common divisor but `1`, are
equal. -/
theorem eq_of_forall_mul_eq_mul {ι : Type*} (d d' : ι → ℕ+)
    (hd : ∀ m : ℕ, (∀ i, m ∣ d i) → m = 1) (hd' : ∀ m : ℕ, (∀ i, m ∣ d' i) → m = 1)
    (h : ∀ i j, (d i : ℕ) * d' j = d j * d' i) : d = d' := by
  funext j
  refine PNat.eq (Nat.dvd_antisymm ?_ ?_)
  · exact dvd_of_forall_dvd_mul d' d hd j fun i => ⟨d' i, by rw [mul_comm, h i j]⟩
  · exact dvd_of_forall_dvd_mul d d' hd' j fun i => ⟨d i, by rw [← h i j, mul_comm]⟩

end PNat

namespace LieAlgebra

/-- The diagonal entries of the Cartan matrix of Chevalley generators are `2`. -/
theorem Basis.cast_A_diag {ι K g : Type*} [Finite ι] [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] {H : LieSubalgebra K g} (b : LieAlgebra.Basis ι H) (i : ι) :
    (b.A i i : K) = 2 := by
  have h1 := b.lie_h_e i i
  rw [(b.sl2 i).lie_h_e_nsmul, ← Int.cast_smul_eq_zsmul K, ← Nat.cast_smul_eq_nsmul K] at h1
  have h2 : ((b.A i i : K) - 2) • b.e i = 0 := by
    rw [sub_smul, ← h1]
    simp
  rcases smul_eq_zero.1 h2 with h | h
  · linear_combination h
  · exact absurd h (b.sl2 i).e_ne_zero

namespace Sl2Chevalley

/-- The trace form of `sl₂` has the value `1` on `e`, `f`. -/
theorem traceForm_e_f (K : Type*) [Field K] : traceForm K (e K) (f K) = 1 := by
  rw [(isSymm_traceForm K).eq, traceForm_f_e]

end Sl2Chevalley

namespace Sp4Chevalley

/-- The trace form of `sp₄` has the values `2` and `1` on the pairs `e i`, `f i`. -/
theorem traceForm_e_f (i : Fin 2) : traceForm (e i) (f i) = ![2, 1] i := by
  rw [isSymm_traceForm.eq, traceForm_f_e]

end Sp4Chevalley

end LieAlgebra
