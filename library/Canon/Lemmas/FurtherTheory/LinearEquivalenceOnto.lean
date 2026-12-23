import Canon.Skein.Spider.CKMGamma.Equivalence

/-!
# Linear equivalences onto a full subcategory have linear inverses

A functor with values in a full subcategory is a linear equivalence onto it if and only if it is
additive and linear and has an additive and linear functor in the other direction that is inverse to
it up to natural isomorphism.

## Main results

* `FurtherTheory.isLinearEquivalenceOnto_iff_exists_inverse`
-/

open CategoryTheory

namespace FurtherTheory

variable {K : Type} [Semiring K] {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [Linear K C] [Linear K D] {P : ObjectProperty D} {F : C ⥤ D}

/-- **Linear equivalences onto a full subcategory** are the linear functors that have a linear
inverse on it, up to natural isomorphism. -/
theorem isLinearEquivalenceOnto_iff_exists_inverse (h : ∀ X, P (F.obj X)) :
    IsLinearEquivalenceOnto K P F h ↔ F.Additive ∧ F.Linear K ∧
      ∃ G : P.FullSubcategory ⥤ C, G.Additive ∧ G.Linear K ∧
        Nonempty (P.lift F h ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ P.lift F h ≅ 𝟭 P.FullSubcategory) := by
  refine ⟨fun e => ?_, fun ⟨ha, hl, G, _, _, ⟨η⟩, ⟨ε⟩⟩ => ?_⟩
  · have := e.toIsEquivalence
    have := e.additive
    have := e.linear
    have : (P.lift F h).Additive := ⟨fun {_ _ _ _} => P.hom_ext (F.map_add)⟩
    have : (P.lift F h).Linear K := ⟨fun _ _ => P.hom_ext (F.map_smul _ _)⟩
    let E := (P.lift F h).asEquivalence
    have : E.functor.Additive := ‹(P.lift F h).Additive›
    have : E.functor.Linear K := ‹(P.lift F h).Linear K›
    exact ⟨e.additive, e.linear, E.inverse, inferInstance, E.inverseLinear K,
      ⟨E.unitIso.symm⟩, ⟨E.counitIso⟩⟩
  · have := (CategoryTheory.Equivalence.mk (P.lift F h) G η.symm ε).isEquivalence_functor
    exact { toIsEquivalence := this }

end FurtherTheory
