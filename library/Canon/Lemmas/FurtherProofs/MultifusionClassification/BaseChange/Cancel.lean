import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree

/-!
# Base changes and composites with weak equivalences

* `IsBaseChange.of_comp`: a strict functor over a braided functor is a base change if its composite
  with a weak equivalence is one.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- Fully faithful functors reflect retracts. -/
theorem nonempty_retract_of_map {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) [G.Full] [G.Faithful] {x y : C} (r : Retract (G.obj x) (G.obj y)) :
    Nonempty (Retract x y) :=
  ⟨G.preimage r.i, G.preimage r.r, G.map_injective (by simp)⟩

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k] {X : CentralCat.{w, u} k ι E}
  {Y Z : CentralCat.{w, u} k ι E'}

/-- **Base changes are reflected** by composition with weak equivalences. -/
theorem IsBaseChange.of_comp {Φ : X ⟶ restricted t Y} {Ψ : Y ⟶ Z}
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor)
    (h : IsBaseChange (t := t) (Y := Z) (Φ ≫ restrictHom t Ψ)) : IsBaseChange Φ where
  bijective {i j x y} f g {a s} ε hε := by
    have := hΨ.isEquivalence i j (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    have h₁ := h.bijective f g ε hε
    rw [(funext (coefficientMap_comp Φ Ψ ε) : _ = _)] at h₁
    refine (Function.Bijective.of_comp_iff' ((multipleIso Ψ
      (((Φ.functor.fn i j).map x y).obj g) s).homToEquiv.bijective.comp
        ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
          ((Ψ.functor.fn i j).map _ _)).map_bijective _ _)) _).1 h₁
  exists_retract {i j x y} h' := by
    have := hΨ.isEquivalence i j (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    obtain ⟨f, s, ⟨r⟩⟩ := h.exists_retract (((Ψ.functor.fn i j).map _ _).obj h')
    exact ⟨f, s, nonempty_retract_of_map ((Ψ.functor.fn i j).map _ _) (r.trans
      (Retract.ofIso (multipleIso Ψ (((Φ.functor.fn i j).map x y).obj f) s).symm))⟩
  generates i j y := isCondensate_of_map (Ψ.functor.fn i j) (hΨ.isEquivalence i j)
    (h.generates i j _)

end FurtherProofs.MultifusionClassification
