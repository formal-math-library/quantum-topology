/-
Free modules over a ring that is separated or complete for an ideal.
-/
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Free modules over a separated or complete ring

Let `I` be an ideal of a commutative ring `k`. A free module over `k` is `I`-adically separated when
`k` is (`FurtherNotions.AdicTwist.isHausdorff_of_free`), and a finite free module is separated and
complete when `k` is (`FurtherNotions.AdicTwist.isAdicComplete_of_free`).
-/

namespace FurtherNotions.AdicTwist

variable {k : Type*} [CommRing k] (I : Ideal k) {M : Type*} [AddCommGroup M] [Module k M]

/-- The coordinates of an element of `I M` in a basis of `M` lie in `I`. -/
theorem repr_mem_of_mem_smul_top {ι : Type*} (b : Module.Basis ι k M) {x : M}
    (h : x ∈ (I • ⊤ : Submodule k M)) (i : ι) : b.repr x i ∈ I := by
  refine Submodule.smul_induction_on h (fun r hr m _ => ?_) fun x y hx hy => ?_
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · rw [map_add, Finsupp.add_apply]
    exact I.add_mem hx hy

/-- An element whose coordinates in a finite basis of `M` lie in `I` is in `I M`. -/
theorem mem_smul_top_of_repr_mem {ι : Type*} [Finite ι] (b : Module.Basis ι k M) {x : M}
    (h : ∀ i, b.repr x i ∈ I) : x ∈ (I • ⊤ : Submodule k M) := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

variable (M) [Module.Free k M]

/-- A free module over a ring that is separated for an ideal is separated. -/
theorem isHausdorff_of_free [IsHausdorff I k] : IsHausdorff I M where
  haus' x hx := by
    refine (Module.Free.chooseBasis k M).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
    refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact repr_mem_of_mem_smul_top (I ^ n) _ (SModEq.zero.1 (hx n)) i

/-- A finite free module over a ring that is separated and complete for an ideal is separated and
complete. -/
theorem isAdicComplete_of_free [IsAdicComplete I k] [Module.Finite k M] : IsAdicComplete I M where
  haus' := (isHausdorff_of_free I M).haus
  prec' f hf := by
    have h : ∀ i, ∃ L : k, ∀ n, (Module.Free.chooseBasis k M).repr (f n) i ≡ L
        [SMOD (I ^ n • ⊤ : Submodule k k)] := fun i => by
      refine IsPrecomplete.prec (I := I) inferInstance fun {m n} hmn => ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Finsupp.sub_apply, ← map_sub]
      exact repr_mem_of_mem_smul_top (I ^ m) _ (SModEq.sub_mem.1 (hf hmn)) i
    choose L hL using h
    refine ⟨(Module.Free.chooseBasis k M).equivFun.symm L, fun n => SModEq.sub_mem.2
      (mem_smul_top_of_repr_mem (I ^ n) (Module.Free.chooseBasis k M) fun i => ?_)⟩
    have h := SModEq.sub_mem.1 (hL i n)
    rw [smul_eq_mul, Ideal.mul_top] at h
    rw [map_sub, Finsupp.sub_apply, ← Module.Basis.equivFun_apply _
      ((Module.Free.chooseBasis k M).equivFun.symm L), LinearEquiv.apply_symm_apply]
    exact h

end FurtherNotions.AdicTwist
