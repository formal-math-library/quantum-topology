import Canon.Lemmas.KazhdanWenzl.BCD.BraidTrace
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The braided trace

The trace of an endomorphism that is closed by the braiding alone is the trace of a ribbon category
for the trivial twist, whichever dual of the object is used.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published3.Links.BraidedTrace

/-- The trace closed by the braiding is the official trace for the identity twist. -/
theorem braidTrace_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (Z Z' : C) [ExactPairing Z Z'] (f : Z ⟶ Z) :
    TubaWenzl.braidTrace Z Z' f = TensorCat.ribbonTrace (Iso.refl (𝟭 C)) f := by
  have h := TubaWenzl.braidTrace_comp_comm (Z' := Z') (W' := Zᘁ) f (𝟙 Z)
  rw [Category.comp_id, Category.id_comp] at h
  rw [h, TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  exact congrArg (fun g : Z ⟶ Z => η_ Z Zᘁ ≫ g ▷ Zᘁ ≫ (β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ)
    (Category.comp_id f).symm

end Published3.Links.BraidedTrace
