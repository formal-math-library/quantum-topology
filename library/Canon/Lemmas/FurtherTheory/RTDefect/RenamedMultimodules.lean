/-
The category of cyclic multimodules over renamed algebras.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleCategory
import Canon.Lemmas.FurtherNotions.RTDefect.SourceLines

/-!
# New names for algebras

The category of cyclic multimodules does not change if the algebras get new names, as long as
different algebras of the list get different names.

* `FurtherTheory.RTDefect.CyclicMultimodule.renameFunctor`: the equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect

noncomputable section

universe u v w t t'

namespace FurtherTheory.RTDefect.CyclicMultimodule

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t} {L' : Type t'}
  {alg : L' → Mon B.Obj} (φ : L → L') {n : ℕ} {list : Fin n → L × ℤˣ}
  (hφ : ∀ i j, φ (list i).1 = φ (list j).1 → (list i).1 = (list j).1)

/-- The multimodules over the same algebras under new names. -/
@[simps]
def renameFunctor : CyclicMultimodule B (fun l => alg (φ l)) list ⥤
    CyclicMultimodule B alg fun i => (φ (list i).1, (list i).2) where
  obj := rename φ hφ
  map f := ⟨f.hom, f.act_comp, fun p hp _ => f.rotation_comp p hp _⟩

instance : (renameFunctor (alg := alg) φ hφ).IsEquivalence where
  faithful := ⟨fun {M N _ _} h => hom_ext (congrArg (fun f : (renameFunctor φ hφ).obj M ⟶
    (renameFunctor φ hφ).obj N => f.hom) h)⟩
  full := ⟨fun f => ⟨⟨f.hom, f.act_comp, fun p hp h => f.rotation_comp p hp fun i =>
    congrArg (fun a : L × ℤˣ => (φ a.1, a.2)) (h i)⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨unname φ M, ⟨isoMk (Iso.refl M.obj) (fun _ =>
    (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm))) fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩⟩

end FurtherTheory.RTDefect.CyclicMultimodule

end
