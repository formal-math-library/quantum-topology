import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Bridge
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.Maschke
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Cocommutative Hopf algebras in characteristic zero

A finite-dimensional cocommutative Hopf algebra over a field of characteristic zero is semisimple
(its antipode is an involution, so its square has trace the dimension), and the cohomology of a
semisimple finite-dimensional Hopf algebra is finite over the empty family of classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A finite-dimensional cocommutative Hopf algebra in characteristic zero is semisimple. -/
theorem isSemisimpleRing_of_isCocomm [CharZero k] [Coalgebra.IsCocomm k H] :
    IsSemisimpleRing H := by
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  refine Hopf.isSemisimpleRing_of_trace_antipode_sq_ne_zero (k := k) ?_
  rw [show HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k = (LinearMap.id : H →ₗ[k] H) from
    LinearMap.ext Hopf.antipode_antipode_of_cocomm, LinearMap.trace_id]
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'

omit [FiniteDimensional k H] in
/-- Over a semisimple Hopf algebra `Ext^•(k, V)` is finite over any classes. -/
theorem isFiniteOver_of_isSemisimpleRing [IsSemisimpleRing H] {ι : Type*}
    (χ : ι → EvenClass k H) (V : ModuleCat.{u} H) [FiniteDimensional k V] : IsFiniteOver χ V := by
  refine IsFiniteOver.of_finite 1 (fun n => ?_) (fun n hn => ?_)
  · rcases n with _ | n
    · let o : Bialgebra.trivialModule k H := (1 : k)
      let F : (Bialgebra.trivialModule k H ⟶ V) →ₗ[k] V :=
        { toFun := fun φ => φ.hom o
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : Module.Finite k (Bialgebra.trivialModule k H ⟶ V) :=
        Module.Finite.of_injective F fun φ ψ h => by
          ext x
          have hx : x = algebraMap k H (show k from x) • o :=
            ((congrArg (· * (1 : k)) ((Bialgebra.counitAlgHom k H).commutes _)).trans
              (mul_one _)).symm
          rw [hx, map_smul, map_smul]
          exact congrArg _ h
      exact Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
    · have := Module.projective_of_isSemisimpleRing H (Bialgebra.trivialModule k H)
      have : Subsingleton (Ext.{u} (Bialgebra.trivialModule k H) V (n + 1)) :=
        ⟨fun a b => (a.eq_zero_of_projective).trans (b.eq_zero_of_projective).symm⟩
      infer_instance
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    have := Module.projective_of_isSemisimpleRing H (Bialgebra.trivialModule k H)
    exact ⟨fun a b => (a.eq_zero_of_projective).trans (b.eq_zero_of_projective).symm⟩

omit [FiniteDimensional k H] in
/-- The cohomology of a semisimple Hopf algebra is finite over no classes. -/
theorem hasFiniteCohomology_of_isSemisimpleRing [IsSemisimpleRing H] :
    HasFiniteCohomology k H :=
  ⟨0, Fin.elim0, fun V _ => isFiniteOver_of_isSemisimpleRing _ V⟩

end GarsideBaxter.FiniteGeneration

end
