/-
Algebroids in complete contexts are sharp over the contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Proofs.TheoremB

/-!
# Algebroids over complete contexts

The complete Morita contexts with a realised algebroid are the Grothendieck construction of the
categories of realised algebroids. If transport along weak equivalences is a weak equivalence of
nerves, they are sharp over the complete contexts.

## Main results

* `FurtherProofs.MultifusionClassification.isSharp_forgetComplete`
-/

universe u

open CategoryTheory HigherFusion HigherCat

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-- The categories of realised algebroids in complete contexts. -/
def completeTransport : (isComplete (k := k)).FullSubcategory ⥤ Cat.{u, u + 1} where
  obj z := .of (RealizedAlgebroid z.obj)
  map θ := (RealizedAlgebroid.transport θ.hom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A complete context with a realised algebroid, as a family of one algebroid. -/
def toCompleteAlgebroids : Grothendieck (completeTransport k) ⥤ CompleteAlgebroids k Unit where
  obj X := ⟨⟨X.base.obj, fun _ => X.fiber⟩, X.base.property⟩
  map f := ⟨⟨f.base.hom, fun _ => f.fiber.1, fun _ => f.fiber.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A family of one algebroid, as a complete context with a realised algebroid. -/
def ofCompleteAlgebroids : CompleteAlgebroids k Unit ⥤ Grothendieck (completeTransport k) where
  obj X := ⟨⟨X.obj.corner, X.property⟩, X.obj.algebroid ()⟩
  map f := ⟨⟨f.hom.corner⟩, ⟨f.hom.index (), f.hom.map_eq ()⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k} in
/-- **Algebroids in complete contexts are sharp over the contexts.** -/
theorem isSharp_forgetComplete (h : ∀ {z z' : BimoduleContext k 0} (θ : z ⟶ z'), isComplete z →
      IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport θ))) :
    CobordismProgram.Descent.IsSharp (nerveMap (forgetComplete k Unit)) := by
  have hs := isSharp_nerveMap_forget.{1, u, u + 1} (completeTransport k)
    fun (z z' : (isComplete (k := k)).FullSubcategory) (θ : z ⟶ z') => h θ.hom z.property
  have e : toCompleteAlgebroids k ⋙ forgetComplete k Unit = Grothendieck.forget _ := rfl
  have e₁ : toCompleteAlgebroids k ⋙ ofCompleteAlgebroids k = 𝟭 _ := rfl
  have e₂ : ofCompleteAlgebroids k ⋙ toCompleteAlgebroids k = 𝟭 _ := rfl
  exact hs.of_bijective (nerveMap (toCompleteAlgebroids k)) (congrArg nerveMap e) fun l =>
    Function.bijective_iff_has_inverse.2 ⟨fun x => x ⋙ ofCompleteAlgebroids k,
      fun x => congrArg (x ⋙ ·) e₁, fun x => congrArg (x ⋙ ·) e₂⟩

end FurtherProofs.MultifusionClassification
