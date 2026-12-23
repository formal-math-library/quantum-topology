/-
Contractions with the coordinates of a basis determine the homogeneous elements of an exterior
algebra, and build them.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Homogeneous elements from their contractions

Let `M` have a finite basis `b`.  An element `t` of `⋀^n M` satisfies
`∑ i, b i ∧ (b*ᵢ ⌋ t) = n • t`, so over `ℤ` it is determined by its contractions with the
coordinates, for `n ≠ 0`.  Conversely, a family `T i` of `⋀^2 M` is the family of contractions of
an element of `⋀^3 M` as soon as `b*ₚ ⌋ T r` is alternating in `p` and `r`.

## Main results

* `ExteriorAlgebra.sum_ι_mul_contractLeft`: the identity.
* `ExteriorAlgebra.eq_of_contractLeft_coord_eq`: uniqueness.
* `ExteriorAlgebra.exists_contractLeft_coord_eq`: existence.
-/

open scoped CliffordAlgebra

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The contraction of a product of two vectors. -/
theorem contractLeft_ι_mul_ι (d : Module.Dual R M) (x y : M) :
    CliffordAlgebra.contractLeft d (ι R x * ι R y) = d x • ι R y - d y • ι R x := by
  rw [ι, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- Contracting a product of two vectors twice gives the determinant of the values. -/
theorem algebraMapInv_contractLeft_contractLeft (d d' : Module.Dual R M) (x y : M) :
    algebraMapInv (CliffordAlgebra.contractLeft d'
      (CliffordAlgebra.contractLeft d (ι R x * ι R y))) = d x * d' y - d y * d' x := by
  simp [contractLeft_ι_mul_ι, ι]

/-- The contraction of a product of three vectors is the cyclic sum. -/
theorem contractLeft_ι_mul_ι_mul_ι (d : Module.Dual R M) (x y z : M) :
    CliffordAlgebra.contractLeft d (ι R x * ι R y * ι R z) =
      d x • (ι R y * ι R z) + d y • (ι R z * ι R x) + d z • (ι R x * ι R y) := by
  rw [mul_assoc, ι, CliffordAlgebra.contractLeft_ι_mul, ← ι, contractLeft_ι_mul_ι, mul_sub,
    mul_smul_comm, mul_smul_comm, eq_neg_of_add_eq_zero_left (ι_add_mul_swap z x), smul_neg]
  abel

/-- Contraction lowers the degree by one. -/
theorem contractLeft_mem (d : Module.Dual R M) :
    ∀ {n : ℕ} {t : ExteriorAlgebra R M}, t ∈ ⋀[R]^(n + 1) M →
      CliffordAlgebra.contractLeft d t ∈ ⋀[R]^n M := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [exteriorPower, zero_add, pow_one] at ht
    obtain ⟨x, rfl⟩ := ht
    rw [exteriorPower, pow_zero, Submodule.one_eq_range, ι, CliffordAlgebra.contractLeft_ι]
    exact ⟨d x, rfl⟩
  | succ n ih =>
    intro t ht
    rw [exteriorPower, pow_succ'] at ht
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem a ha u hu =>
      obtain ⟨x, rfl⟩ := ha
      rw [ι, CliffordAlgebra.contractLeft_ι_mul]
      refine sub_mem (Submodule.smul_mem _ _ hu) ?_
      rw [exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨x, rfl⟩ (ih hu)
    | add a _ c _ ha hc => rw [map_add]; exact add_mem ha hc

variable {I : Type*} [Fintype I] (b : Module.Basis I R M)

/-- **Euler's identity.** -/
theorem sum_ι_mul_contractLeft :
    ∀ {n : ℕ} {t : ExteriorAlgebra R M}, t ∈ ⋀[R]^n M →
      ∑ i, ι R (b i) * CliffordAlgebra.contractLeft (b.coord i) t = n • t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [exteriorPower, pow_zero, Submodule.one_eq_range] at ht
    obtain ⟨r, rfl⟩ := ht
    simp [Algebra.linearMap_apply, CliffordAlgebra.contractLeft_algebraMap]
  | succ n ih =>
    intro t ht
    rw [exteriorPower, pow_succ'] at ht
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem a ha u hu =>
      obtain ⟨x, rfl⟩ := ha
      have hswap : ∀ i (w : ExteriorAlgebra R M),
          ι R (b i) * (ι R x * w) = -(ι R x * (ι R (b i) * w)) := fun i w => by
        rw [← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero, ← add_mul, ι_add_mul_swap, zero_mul]
      have hx : ∑ i, b.coord i x • ι R (b i) = ι R x := by
        conv_rhs => rw [← b.sum_repr x, map_sum]
        simp
      calc ∑ i, ι R (b i) * CliffordAlgebra.contractLeft (b.coord i) (ι R x * u)
          = ∑ i, ((b.coord i x • ι R (b i)) * u +
              ι R x * (ι R (b i) * CliffordAlgebra.contractLeft (b.coord i) u)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ι, CliffordAlgebra.contractLeft_ι_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
              ← ι, hswap, sub_neg_eq_add]
        _ = (n + 1) • (ι R x * u) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hx, ih hu,
              mul_smul_comm, succ_nsmul']
    | add a _ c _ ha hc =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hc, smul_add]

variable {H : Type*} [AddCommGroup H] [Module ℤ H] {J : Type*} [Fintype J]
  (c : Module.Basis J ℤ H)

include c in
/-- **Uniqueness.** Homogeneous elements of non-zero degree with the same contractions are
equal. -/
theorem eq_of_contractLeft_coord_eq {n : ℕ} (hn : n ≠ 0) {t t' : ExteriorAlgebra ℤ H}
    (ht : t ∈ ⋀[ℤ]^n H) (ht' : t' ∈ ⋀[ℤ]^n H)
    (h : ∀ i, CliffordAlgebra.contractLeft (c.coord i) t =
      CliffordAlgebra.contractLeft (c.coord i) t') : t = t' := by
  have : Module.Free ℤ H := .of_basis c
  have h0 := sum_ι_mul_contractLeft c (sub_mem ht ht')
  simp only [map_sub, h, sub_self, mul_zero, Finset.sum_const_zero] at h0
  have h1 : (n : ℤ) • (⟨t - t', sub_mem ht ht'⟩ : ⋀[ℤ]^n H) = 0 :=
    Subtype.ext ((natCast_zsmul _ n).trans h0.symm)
  exact sub_eq_zero.1
    (congrArg Subtype.val ((smul_eq_zero.1 h1).resolve_left (Int.natCast_ne_zero.2 hn)))

/-- **Existence.** A family of elements of degree two whose contractions are alternating consists
of the contractions of an element of degree three. -/
theorem exists_contractLeft_coord_eq (T : J → ExteriorAlgebra ℤ H) (hT : ∀ r, T r ∈ ⋀[ℤ]^2 H)
    (hself : ∀ r, CliffordAlgebra.contractLeft (c.coord r) (T r) = 0)
    (hswap : ∀ r p, CliffordAlgebra.contractLeft (c.coord p) (T r) =
      -CliffordAlgebra.contractLeft (c.coord r) (T p)) :
    ∃ t ∈ ⋀[ℤ]^3 H, ∀ r, CliffordAlgebra.contractLeft (c.coord r) t = T r := by
  classical
  suffices ∀ s : Finset J, ∃ t ∈ ⋀[ℤ]^3 H,
      ∀ r ∈ s, CliffordAlgebra.contractLeft (c.coord r) t = T r by
    obtain ⟨t, ht, h⟩ := this Finset.univ
    exact ⟨t, ht, fun r => h r (Finset.mem_univ r)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, fun r hr => absurd hr (Finset.notMem_empty r)⟩
  | insert a s _ ih =>
    obtain ⟨t, ht, h⟩ := ih
    -- the defect at the new index, and its contractions
    set u := T a - CliffordAlgebra.contractLeft (c.coord a) t with hu
    have hu2 : u ∈ ⋀[ℤ]^2 H := sub_mem (hT a) (contractLeft_mem _ ht)
    refine ⟨t + ι ℤ (c a) * u, add_mem ht ?_, fun r hr => ?_⟩
    · rw [exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨_, rfl⟩ hu2
    rw [map_add, ι, CliffordAlgebra.contractLeft_ι_mul]
    rcases eq_or_ne r a with rfl | hra
    · have hu0 : CliffordAlgebra.contractLeft (c.coord r) u = 0 := by
        rw [hu, map_sub, hself, CliffordAlgebra.contractLeft_contractLeft, sub_zero]
      rw [c.coord_apply, c.repr_self, Finsupp.single_eq_same, hu0, mul_zero, sub_zero]
      erw [one_smul]
      rw [hu, add_sub_cancel]
    · have hr' : r ∈ s := Finset.mem_of_mem_insert_of_ne hr hra
      have hu0 : CliffordAlgebra.contractLeft (c.coord r) u = 0 := by
        rw [hu, map_sub, CliffordAlgebra.contractLeft_comm (c.coord r) (c.coord a) t, h r hr',
          hswap a r, sub_self]
      rw [c.coord_apply, c.repr_self, Finsupp.single_eq_of_ne hra, hu0, mul_zero, sub_zero]
      erw [zero_smul]
      rw [add_zero, h r hr']

end ExteriorAlgebra
