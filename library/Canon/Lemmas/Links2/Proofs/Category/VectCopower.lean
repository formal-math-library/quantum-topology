import Canon.Lemmas.Links2.Proofs.Category.LinearEnrichment
import Canon.PrTensor.Presentation.Proofs.Model.Copower

/-!
# Copowers by vector spaces

A choice `c` of copowers of a `k`-linear category by vector spaces gives for every space `V` and
every object `X` an object `c.obj V X`.  This is the official tensor of the vector space of the
elements of `V` and the object `X`, for the enrichment of the category over vector spaces, and every
choice of such tensors is a choice of copowers.

## Main results

* `Published2.Links.VectCopower.tensor`, `Published2.Links.VectCopower.obj_tensor`: copowers are
  tensors.
* `Published2.Links.VectCopower.ofTensor`, `Published2.Links.VectCopower.obj_ofTensor`: tensors are
  copowers.
-/

open CategoryTheory BraidedDualizability.TensModel.UnitVect Published2.Links.LinearEnrichment

universe u

noncomputable section

namespace Published2.Links.VectCopower

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

attribute [local instance] enriched

/-- **Copowers are tensors.** The copower of an object `X` by a space `V` is a tensor, in the
official sense, of the vector space of elements of `V` and the object `X`. -/
def tensor (c : Copower k C) (V : (code k).Obj) (X : C) :
    EnrichedTensor (ModuleCat.{u} k) (.of k (Elem V)) X :=
  LinearEnrichment.tensor (V := .of k (Elem V)) (c.ι V X) (c.bijective V X)

/-- The object of this tensor is the copower. -/
theorem obj_tensor (c : Copower k C) (V : (code k).Obj) (X : C) : (tensor c V X).obj = c.obj V X :=
  rfl

/-- **Tensors are copowers.** A choice of official tensors of the vector spaces of elements and the
objects of the category is a choice of copowers. -/
def ofTensor
    (T : ∀ (V : (code k).Obj) (X : C), EnrichedTensor (ModuleCat.{u} k) (.of k (Elem V)) X) :
    Copower k C :=
  Copower.ofFamily (fun V X => (T V X).obj) (fun V X => (T V X).unit.hom) fun V X Z =>
    (isIso_tensorComparison_iff (V := .of k (Elem V)) (T V X).unit.hom Z).1
      ((T V X).isIso_comparison Z)

/-- The copowers are the objects of the tensors. -/
theorem obj_ofTensor
    (T : ∀ (V : (code k).Obj) (X : C), EnrichedTensor (ModuleCat.{u} k) (.of k (Elem V)) X)
    (V : (code k).Obj) (X : C) : (ofTensor T).obj V X = (T V X).obj :=
  rfl

end Published2.Links.VectCopower

end
