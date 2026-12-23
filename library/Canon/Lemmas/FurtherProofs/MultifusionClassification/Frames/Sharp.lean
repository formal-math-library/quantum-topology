/-
Algebroids in complete contexts are sharp over the contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremB

/-!
# Algebroids over complete contexts

The complete Morita contexts with a realised algebroid are the Grothendieck construction of the
categories of realised algebroids. If transport along weak equivalences is a weak equivalence of
nerves, they are sharp over the complete contexts.

## Main results

* `FurtherProofs.MultifusionClassification.isSharp_forgetComplete`
-/

universe u

open CategoryTheory Limits HigherFusion HigherCat Published2.SharpMap

namespace FurtherProofs.MultifusionClassification

/-- Sharpness does not change when the source is replaced by an isomorphic one. -/
theorem isSharp_of_isIso {X X' B : SSet.{u}} {q : X ⟶ B} {q' : X' ⟶ B} (hq : IsSharp q) (p : X ⟶ X')
    [IsIso p] (h : p ≫ q' = q) : IsSharp q' := by
  intro _ A w hw
  have sq : IsPullback (pullback.snd A.hom q' ≫ inv p) (pullback.fst A.hom q') q A.hom :=
    (IsPullback.of_hasPullback A.hom q').flip.of_iso (Iso.refl _) (asIso p).symm (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp [← h]) (by simp)
  exact (isWeakEquivalence_baseChange_iff w sq (isPullback_baseChange w q')).1 (hq w hw)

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
    IsSharp (nerveMap (forgetComplete k Unit)) := by
  have hs := isSharp_nerveMap_forget.{1, u, u + 1} (completeTransport k)
    fun (z z' : (isComplete (k := k)).FullSubcategory) (θ : z ⟶ z') => h θ.hom z.property
  have : IsIso (nerveMap (toCompleteAlgebroids k)) :=
    ⟨nerveMap (ofCompleteAlgebroids k), rfl, rfl⟩
  exact isSharp_of_isIso hs (nerveMap (toCompleteAlgebroids k)) rfl

end FurtherProofs.MultifusionClassification
