import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FinitePieces

/-!
# The homology of a dg algebra of finite type

Over a Noetherian ring a connective commutative dg algebra of finite type has homology of finite
type in degree zero and finitely generated over it in every degree.

* `FurtherNotions.LocallyFiniteType.finiteType_zeroHomology`: degree zero.
* `FurtherNotions.LocallyFiniteType.hasFiniteHomology_of_finiteType`: every degree.
* `FurtherNotions.LocallyFiniteType.isAlmostFiniteType_toAnimated`: the animated algebra of a semifree
  algebra of finite type is almost of finite type.
-/

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat DerivedGeometry

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] {Q : CommDGAlgCat.{u} k}
  (hQ : ∀ i : ℤ, i < 0 → ∀ a ∈ Q.obj.deg i, a = 0) (hk : Algebra.FiniteType k Q.obj.carrier)

include hQ hk

/-- The homology of degree zero of an algebra of finite type is of finite type. -/
theorem finiteType_zeroHomology : Algebra.FiniteType k Q.zeroHomology :=
  have := finiteType_zeroCycles hQ hk
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (zeroBoundaries Q))
    Ideal.Quotient.mk_surjective

/-- **The homology of an algebra of finite type is finitely generated** in every degree. -/
theorem hasFiniteHomology_of_finiteType [IsNoetherianRing k] (n : ℤ) :
    (DGModule.self Q.obj).HasFiniteHomology n := by
  let K : Submodule (zeroCycles Q) Q.obj.carrier :=
    { carrier := {x | x ∈ Q.obj.deg n ∧ Q.obj.d x = 0}
      zero_mem' := ⟨zero_mem _, map_zero _⟩
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun a x hx => by
        refine ⟨?_, ?_⟩
        · have := SetLike.mul_mem_graded a.2.1 hx.1
          rwa [zero_add] at this
        · show Q.obj.d (a.1 * x) = 0
          rw [Q.obj.d_mul x a.2.1, a.2.2, hx.2, zero_mul, mul_zero, smul_zero, add_zero] }
  obtain ⟨s, hs⟩ := fg_of_finiteType hQ hk K n fun x hx => hx.1
  refine ⟨s, fun x hx => (hs ▸ Submodule.subset_span hx : x ∈ K), fun (x : Q.obj.carrier) hx => ?_⟩
  refine AddSubgroup.mem_sup_left ?_
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1
    (hs ▸ (hx : x ∈ K) : x ∈ Submodule.span (zeroCycles Q) (s : Set Q.obj.carrier))
  exact sum_mem fun i _ => AddSubgroup.subset_closure
    ⟨(f i).1, (f i).2.1, (f i).2.2, (g i).1, (g i).2, rfl⟩

omit hQ hk in
/-- The animated algebra of a semifree algebra of finite type is almost of finite type. -/
theorem isAlmostFiniteType_toAnimated [Algebra ℚ k] [IsNoetherianRing k]
    (R : (semifreeAlgebras k).Obj) (hR : Algebra.FiniteType k R.1.obj.carrier) :
    animatedAlgebras.IsAlmostFiniteType ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)) := by
  have hneg : ∀ i : ℤ, i < 0 → ∀ a ∈ R.1.obj.deg i, a = 0 := fun i hi a ha =>
    (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot i hi) a ha
  exact (isAlmostFiniteType_toAnimated_iff (algebraVertex R)).2
    ⟨finiteType_zeroHomology hneg hR, hasFiniteHomology_of_finiteType hneg hR⟩

end FurtherNotions.LocallyFiniteType
