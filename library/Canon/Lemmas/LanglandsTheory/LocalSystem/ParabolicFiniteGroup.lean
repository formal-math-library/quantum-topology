import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.Data.ZMod.Basic

/-!
# Parabolic subgroups of a finite group

A Borel subgroup is connected, so in the group of two elements it is the trivial subgroup, and
the trivial subgroup is parabolic; among all smooth solvable subgroups, connected or not, the
whole group would be the largest one and the trivial subgroup would not be parabolic.

## Main results

* `LanglandsTheory.isParabolic_counit_zmodTwo`.
-/

universe u

open AddMonoidAlgebra

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- In the group scheme with two points, given by the group algebra of `ℤ/2`, the trivial subgroup
is parabolic. -/
theorem isParabolic_counit_zmodTwo (h2 : (2 : k) ≠ 0) :
    HopfAlgebra.IsParabolic (Bialgebra.counitBialgHom k (AddMonoidAlgebra k (ZMod 2))) := by
  let aug : Ideal (AddMonoidAlgebra k (ZMod 2)) :=
    RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ZMod 2)))
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hh : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by field_simp; norm_num
  refine ⟨HopfPoint.counitAlgHom_surjective k _, aug, ⟨⟨⟨HopfPoint.isHopfIdeal_ker_counit k _,
    HopfPoint.smooth_quotient_ker_counit k _, HopfPoint.connectedSpace_quotient_ker_counit k _⟩,
    ?_⟩, fun I hI hle => ?_⟩, le_rfl⟩
  · have hb : HopfAlgebra.pointsOn k aug = ⊥ := by
      rw [HopfAlgebra.pointsOn, Subgroup.closure_eq_bot_iff]
      exact fun g hg => (HopfPoint.forall_mem_ker_counit_iff g).1 hg
    rw [hb]
    infer_instance
  · -- the idempotent of the unit point
    obtain ⟨⟨-, -, hconn⟩, -⟩ := hI
    let e : AddMonoidAlgebra k (ZMod 2) := single 0 (2 : k)⁻¹ + single 1 (2 : k)⁻¹
    have hεe : Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ZMod 2)) e = 1 := by
      rw [map_add, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, counit_single,
        counit_single, CommSemiring.counit_apply, hh]
    have key : ∀ y : AddMonoidAlgebra k (ZMod 2),
        y * e = Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ZMod 2)) y • e := by
      intro y
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
      | single n c =>
        rw [Bialgebra.counitAlgHom_apply, counit_single, CommSemiring.counit_apply, mul_add,
          single_mul_single, single_mul_single, smul_add, smul_single, smul_single, smul_eq_mul,
          add_zero]
        obtain rfl | rfl : n = 0 ∨ n = 1 := by revert n; decide
        · rw [zero_add]
        · rw [h11, add_comm]
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem, key, hεe, one_smul]
    have h1 : 1 - e ∈ I := by
      have := hconn
      rcases HopfPoint.eq_zero_or_eq_one_of_connectedSpace (he.map (Ideal.Quotient.mk I)) with
        h | h
      · exfalso
        have := hle (Ideal.Quotient.eq_zero_iff_mem.1 h)
        rw [RingHom.mem_ker, hεe] at this
        exact one_ne_zero this
      · exact Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, map_one, h, sub_self])
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx' : x = x * (1 - e) := by
      rw [mul_sub, mul_one, key, hx, zero_smul, sub_zero]
    rw [hx']
    exact I.mul_mem_left _ h1

end LanglandsTheory

end
