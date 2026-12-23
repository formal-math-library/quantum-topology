/-
The value of a homomorphism to the Cauchy complete linear categories on the unit object.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.UnitScalar
import Canon.Lemmas.FurtherTheorems.CauchyTarget.SemionCells

/-!
# The value on the unit object

The unit category of a completed tensor structure has one simple object, and so has the value of a
symmetric monoidal homomorphism on the unit object.  The semion has two.

* `FurtherTheorems.CauchyTarget.nonempty_iso_unitObj`: a simple object of the unit category is
  isomorphic to the generator.
* `FurtherTheorems.CauchyTarget.isEmpty_semion_equivalence_unit`: the semion is not equivalent to the
  value on the unit object.
-/

universe w₂ v₂ u₂ u

open CategoryTheory Bicategory Limits TensorCat TensorCat.VecG HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

/-- A simple object of the unit category is isomorphic to the generator. -/
theorem nonempty_iso_unitObj {k : Type u} [Field k] (V : CompletedSymMonBicat k)
    (z : Ob V.monoidal.tensorUnit.unit) [Simple z] : Nonempty (V.unitObj ≅ z) := by
  obtain ⟨n, into, back, hz⟩ := V.unitObj_generates z
  obtain ⟨i, hi⟩ : ∃ i, back i ≠ 0 := by
    by_contra! h
    exact id_nonzero z (by rw [← hz]; simp [h])
  have : Mono (back i) := Preadditive.mono_of_cancel_zero _ fun {w} g hg => by
    obtain ⟨m, into', back', hw⟩ := V.unitObj_generates w
    rw [← Category.id_comp g, ← hw, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := V.exists_smul_unitObj (back' j ≫ g)
    have h0 : c • back i = 0 := by
      rw [← Category.id_comp (back i), ← Linear.smul_comp, ← hc, Category.assoc, hg, comp_zero]
    rw [Category.assoc, hc, (smul_eq_zero.1 h0).resolve_right hi, zero_smul, comp_zero]
  have := isIso_of_mono_of_nonzero hi
  exact ⟨asIso (back i)⟩

/-- The semion is not equivalent to the value of a symmetric monoidal homomorphism on the unit
object. -/
theorem isEmpty_semion_equivalence_unit {V : CompletedSymMonBicat ℂ}
    {M : SymMonBicat.{w₂, v₂, u₂}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) {a : ℂ}
    (ha : a ^ 2 = Complex.I) :
    IsEmpty ((semionRooted ha).carrier ≌ Ob (Z.obj M.monoidal.tensorUnit.unit)) := by
  refine ⟨fun E => ?_⟩
  let F : Ob V.monoidal.tensorUnit.unit ≌ Ob (Z.obj M.monoidal.tensorUnit.unit) :=
    CategoryTheory.Equivalence.mk (linFunctor Z.ι.hom) (linFunctor Z.ι.inv)
      (NatIso.ofComponents (appIso Z.ι.unit) fun f => Z.ι.unit.hom.hom.toNatTrans.naturality f)
      (NatIso.ofComponents (appIso Z.ι.counit) fun f => Z.ι.counit.hom.hom.toNatTrans.naturality f)
  let G : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle semion) ≌ _ := E.trans F.symm
  have key (g : Multiplicative (ZMod 2)) :
      Nonempty (V.unitObj ≅ G.functor.obj (semionClass g).out) := by
    have : Simple ((𝟭 _).obj (semionClass g).out) := (semionClass g).simple_out
    have : Simple (G.inverse.obj (G.functor.obj (semionClass g).out)) :=
      Simple.of_iso (G.unitIso.app _).symm
    have := G.inverse.simple_of_simple_obj (G.functor.obj (semionClass g).out)
    exact nonempty_iso_unitObj V _
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := And.intro (key 1) (key genTwo)
  refine one_ne_genTwo (semionClass_injective ?_)
  rw [← SimpleClass.mk_out (semionClass 1), ← SimpleClass.mk_out (semionClass genTwo)]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨G.functor.preimageIso (i.symm ≪≫ j)⟩

end FurtherTheorems.CauchyTarget
