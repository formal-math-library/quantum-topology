/-
The categories of 1-morphisms of marked objects are semisimple.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# Semisimple restrictions

* `FurtherProofs.EmergentFermions.Restriction.isFiniteSemisimple_hom`: if the class of a
  restriction is closed under retracts and finite sums, then the 1-morphisms between two marked
  objects are a finite semisimple category when those below are.
-/

universe x w v u y

open CategoryTheory Bicategory Limits

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  [∀ a b : M, Preadditive (a ⟶ b)] {k : Type y} [Field k] [∀ a b : M, Linear k (a ⟶ b)]

/-- **The 1-morphisms between marked objects** are a finite semisimple category if those below are
and the class is closed under retracts and finite sums. -/
theorem isFiniteSemisimple_hom {X Y : R.Obj} (h : Linear.IsFiniteSemisimple k (X.obj ⟶ Y.obj))
    (hR : ∀ {f : X.obj ⟶ Y.obj} {J : Type} [Fintype J] {g : J → (X.obj ⟶ Y.obj)}
      (i : ∀ j, f ⟶ g j) (r : ∀ j, g j ⟶ f), ∑ j, i j ≫ r j = 𝟙 f →
        (∀ j, R.Mem X.mark Y.mark (g j)) → R.Mem X.mark Y.mark f) :
    Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  refine HigherFusion.Reduction.isFiniteSemisimple_of_closed (homForget X Y)
    (fun f g r => ⟨⟨g, hR (J := Unit) (fun _ => r.i) (fun _ => r.r) (by simp) fun _ => f.mem⟩,
      ⟨Iso.refl _⟩⟩) (fun {n} f => ?_) h
  have := h.1
  let b := biproduct.bicone fun i => (homForget X Y).obj (f i)
  exact ⟨⟨b.pt, hR b.π b.ι biproduct.total fun j => (f j).mem⟩, b, ⟨biproduct.isBilimit _⟩,
    ⟨Iso.refl _⟩⟩

end FurtherProofs.EmergentFermions.Restriction
