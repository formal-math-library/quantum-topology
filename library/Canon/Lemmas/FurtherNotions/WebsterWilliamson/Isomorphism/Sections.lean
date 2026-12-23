import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.GlobalSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology

/-!
# Global sections on equivalent quotient stacks

The inverse image of a Weil sheaf under an equivalence of quotient stacks has the same global
sections as the sheaf, with the same action of the Weil group.

## Main results

* `FurtherNotions.WebsterWilliamson.bijective_pullbackSections`: the global sections.
* `FurtherNotions.WebsterWilliamson.nonempty_pushforward_map_iso`: the derived direct images.
-/

open CategoryTheory Functor Limits Opposite WebsterWilliamson QuotientStack Weil

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T}
  [Fact φ.IsEquivalence] (hφ : φ.IsSmooth) (F : Type) [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The inverse image of a Weil sheaf has the global sections of the sheaf. -/
theorem bijective_pullbackSections (V : WeilSystem T F R) :
    Function.Bijective (pullbackSections F hφ V) := by
  let G := (lisseMap F hφ).op
  let e (q : (LisseEtale T F)ᵒᵖ) : G.obj (G.objPreimage q) ≅ q := G.objObjPreimageIso q
  have key (t : globalSections ((Weil.inverseImage F hφ R).obj V).obj.a) (m) {p q}
      (f : G.obj p ⟶ G.obj q) : (V.obj.a.obj m).obj.map f (t.1 m p) = t.1 m q := by
    obtain ⟨g, rfl⟩ := G.map_surjective f
    exact t.2.1 m g
  refine ⟨fun s t h ↦ Subtype.ext (funext₂ fun m q ↦ ?_), fun t ↦ ⟨⟨fun m q ↦
    (V.obj.a.obj m).obj.map (e q).hom (t.1 m (G.objPreimage q)), fun m p q f ↦ ?_,
      fun m n f q ↦ ?_⟩, Subtype.ext (funext₂ fun m p ↦ key t m _)⟩⟩
  · rw [← s.2.1 m (e q).hom, ← t.2.1 m (e q).hom]
    exact congrArg _ congr($h.1 m _)
  · have h (x) : (V.obj.a.obj m).obj.map f ((V.obj.a.obj m).obj.map (e p).hom x) =
        (V.obj.a.obj m).obj.map (e q).hom
          ((V.obj.a.obj m).obj.map ((e p).hom ≫ f ≫ (e q).inv) x) := by
      simp [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (h _).trans (congrArg _ (key t m _))
  · exact congr($((V.obj.a.map f).hom.naturality (e q).hom) (t.1 m _)).trans
      (congrArg _ (t.2.2 f _))

instance : IsIso (pullbackHom F hφ R) := by
  have h (V : WeilSystem T F R) : IsIso ((pullbackHom F hφ R).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_pullbackSections hφ F V)
  exact NatIso.isIso_of_isIso_app _

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The derived direct image to a point of a complex is that of its inverse image. -/
theorem nonempty_pushforward_map_iso
    [HasDerivedCategory (Rep.{1} (IntegerRing E) (Multiplicative ℤ))] :
    Nonempty ((ObjectProperty.ι (Adic.IsModule ℓ) ⋙
        pushforward T F (IntegerRing E)).rightDerivedFunctorPlus ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ (ObjectProperty.ι (Adic.IsModule ℓ) ⋙
        pushforward S F (IntegerRing E)).rightDerivedFunctorPlus) := by
  have := preservesFiniteLimits_pushforward_systems S F (IntegerRing E)
  exact nonempty_rightDerivedFunctorPlus_iso (adicInverseImage F hφ E)
    (isoWhiskerLeft (ObjectProperty.ι (Adic.IsModule ℓ))
      (asIso (pullbackHom F hφ (IntegerRing E))).symm)

end FurtherNotions.WebsterWilliamson
