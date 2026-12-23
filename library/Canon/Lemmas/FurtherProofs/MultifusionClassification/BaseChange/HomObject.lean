/-
Objects of morphisms in linear Gray categories over a multifusion category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal
import Canon.Lemmas.TensorCat.BoundaryStrip.Representable

/-!
# Objects of morphisms

Let `D` be a linear Gray category over a multifusion category `E`.  The 2-morphisms between two
parallel 1-morphisms with coefficients in `E` are the morphisms to an object of `E`.

## Main results

* `FurtherProofs.MultifusionClassification.exists_homObject`: **the object of morphisms exists**.
-/

universe w u v

open CategoryTheory Opposite HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (D : CentralCat.{w, u} k ι E) {i j : ι}

instance (d : D.toGrayCat.hom i j) : (centralAct D d).Additive :=
  have := (D.central.linear i).1
  inferInstanceAs (_ ⋙ _).Additive

instance (d : D.toGrayCat.hom i j) : (centralAct D d).Linear k :=
  have := (D.central.linear i).2
  inferInstanceAs ((_ ⋙ _).Linear k)

/-- The 2-morphisms between two parallel 1-morphisms with coefficients in a multifusion category
are the morphisms to an object of it. -/
theorem exists_homObject [IsAlgClosed k] [IsMultifusion k E] {d d' : D.toGrayCat.hom i j}
    (g g' : d ⟶ d') : ∃ (a : E) (ev : (centralAct D d).obj a ≫ g ⟶ g'), ∀ e : E,
      Function.Bijective fun s : e ⟶ a =>
        Bicategory.whiskerRight ((centralAct D d).map s) g ≫ ev := by
  let T : E ⥤ (d ⟶ d') := centralAct D d ⋙ Bicategory.postcomp d g
  have h1 : T.Additive := ⟨fun {_ _ a b} =>
    (congrArg (Bicategory.whiskerRight · g) ((centralAct D d).map_add (f := a) (g := b))).trans
      (Bicategory.LocallyLinear.add_whiskerRight (k := k) _ _ g)⟩
  have h2 : T.Linear k := ⟨fun a r =>
    (congrArg (Bicategory.whiskerRight · g) ((centralAct D d).map_smul r a)).trans
      (Bicategory.LocallyLinear.smul_whiskerRight r _ g)⟩
  let P : Eᵒᵖ ⥤ ModuleCat.{u} k := T.op ⋙ (linearYoneda k (d ⟶ d')).obj g'
  have h3 : P.Additive := ⟨fun {_ _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (congrArg (· ≫ x) T.map_add).trans (Preadditive.add_comp _ _ _ _ _ _))⟩
  have h4 (b : Eᵒᵖ) : Module.Finite k (P.obj b) :=
    (Bicategory.LocallyLinear.homFinite (k := k) d d').finiteDimensional_hom _ _
  exact BoundaryStrip.exists_representing k P fun {_ _} r f =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (· ≫ x) (T.map_smul r f)).trans (Linear.smul_comp _ _ _ _ _ _))

end FurtherProofs.MultifusionClassification
