import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Existence
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Shift
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Outflow
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Representation

/-!
# The group of labels of a lifted pointed theory

The lattice modulo the elements over the vacuum is the group of labels. The symmetrised
bicharacter descends to it as the monodromy pairing, which has no kernel when the braiding is
nondegenerate.

## Main definitions and results

* `LatticeConjectures.PointedLift.finite_labelGroup`: the classes are finitely many.
* `LatticeConjectures.PointedLift.monodromyPairing`: the pairing of the double exchange.
* `LatticeConjectures.PointedLift.eq_zero_of_monodromyPairing`: nondegeneracy.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

include K in
/-- The classes modulo the elements over the vacuum are finitely many. -/
theorem finite_labelGroup : Finite (A ⧸ K.kernel) :=
  Finite.of_injective K.labelOf K.labelOf_bijective.1

/-- The double exchange as a pairing of the labels, written additively: the bicharacter plus its
transpose. -/
noncomputable def monodromyPairing :
    (A ⧸ K.kernel) →+ (A ⧸ K.kernel) →+ Additive Circle :=
  QuotientAddGroup.lift K.kernel
    (AddMonoidHom.mk'
      (fun x => QuotientAddGroup.lift K.kernel (K.bichar x + K.bichar.flip x)
        fun y (hy : K.proj y = T.one) => by
          simpa [bichar_apply, ← ofMul_mul, mul_comm (K.c x y)] using K.c_mul_c_eq_one hy x)
      fun x x' => QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun y => by
        change K.bichar (x + x') y + K.bichar y (x + x') =
          (K.bichar x y + K.bichar y x) + (K.bichar x' y + K.bichar y x')
        simp only [AddMonoidHom.add_apply, map_add]
        abel))
    fun x (hx : K.proj x = T.one) => QuotientAddGroup.addMonoidHom_ext _
      (AddMonoidHom.ext fun y => by
        change K.bichar x y + K.bichar y x = 0
        simpa [bichar_apply, ← ofMul_mul] using K.c_mul_c_eq_one hx y)

/-- The pairing of two classes. -/
@[simp]
theorem monodromyPairing_mk (x y : A) :
    K.monodromyPairing (x : (A ⧸ K.kernel)) (y : (A ⧸ K.kernel)) = K.bichar x y + K.bichar y x :=
  rfl

/-- For a nondegenerate braiding only zero pairs trivially with every class. -/
theorem eq_zero_of_monodromyPairing (hB : B.IsNondegenerate) {h : (A ⧸ K.kernel)}
    (hh : ∀ g, K.monodromyPairing g h = 0) : h = 0 := by
  induction h using QuotientAddGroup.induction_on with
  | H x =>
    apply K.labelOf_bijective.1
    refine Eq.trans ?_ K.proj_zero.symm
    rw [labelOf_mk]
    refine K.proj_eq_one_of_forall_c_mul_c hB fun y => ?_
    have := hh (y : (A ⧸ K.kernel))
    rw [monodromyPairing_mk, add_comm] at this
    simpa [bichar_apply, ← ofMul_mul] using this

end LatticeConjectures.PointedLift
