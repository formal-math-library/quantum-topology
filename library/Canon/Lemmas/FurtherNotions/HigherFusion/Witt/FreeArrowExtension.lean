import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.FreeArrow

/-!
# Equivalences out of the free 1-morphism on a central multifusion category

An equivalence from a central multifusion category to the endomorphisms of a 1-morphism of the
Morita 4-category extends to the free 1-morphism.

## Main definition

* `FurtherNotions.MugerFibre.CentralMultifusion.extend f`: the extension.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion HigherFusion.LinearTwoCat TensorCat
open ShortProofs.HigherFusion.WittVertices

noncomputable section

namespace FurtherNotions.MugerFibre

/-! ### Words of letters -/

section Words

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] {x : positiveTwoCat C k}
  {D : LinearGrayCat.{w, u} k (Fin 2)} {y : D.hom 0 1} (F : C ⥤ (y ⟶ y)) [F.Monoidal]

/-- The words of one letter have the values of the letters. -/
def singleWordEndIso : (single C ⋙ positiveToEnd x) ⋙ wordEnd F ≅ F :=
  Functor.associator _ _ _ ≪≫ singleIso (P := positiveToEnd x ⋙ wordEnd F) rfl

instance : NatTrans.IsMonoidal (singleWordEndIso (x := x) F).hom := by
  have := isMonoidal_singleIso (P := positiveToEnd x ⋙ wordEnd F) (F := F) rfl
    ((isStrictFunctor_positiveToEnd x).comp (isStrictFunctor_wordEnd F))
  simp only [singleWordEndIso, Iso.trans_hom]
  infer_instance

theorem singleWordEndIso_app (c : C) :
    ∃ p, (singleWordEndIso (x := x) F).hom.app c = eqToHom p := by
  obtain ⟨p, hp⟩ := singleIso_app (P := positiveToEnd x ⋙ wordEnd F) (F := F) rfl c
  exact ⟨p, (Category.id_comp _).trans hp⟩

end Words

section Letters

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] {E : Type u} {e : E → C} [RightRigidCategory (Letters e)]
  {x : positiveTwoCat (Letters e) k} {D : LinearGrayCat.{w, u} k (Fin 2)} {y : D.hom 0 1}
  (F : C ⥤ (y ⟶ y)) [F.Monoidal] {obj : E → (y ⟶ y)} (i : ∀ x, F.obj (e x) ≅ obj x)

/-- A functor with given values at the further objects has the values of the functor on words. -/
def letterWordIso : ((letters e).functor ⋙ single (Letters e) ⋙ positiveToEnd x) ⋙
    wordEnd (liftLetters F i) ≅ F :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (letters e).functor
    (singleWordEndIso (x := x) (liftLetters F i)) ≪≫ lettersLiftIso F i

instance : NatTrans.IsMonoidal (letterWordIso (x := x) F i).hom := by
  simp only [letterWordIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

theorem letterWordIso_app (c : C) : ∃ p, (letterWordIso (x := x) F i).hom.app c = eqToHom p := by
  obtain ⟨p, hp⟩ := singleWordEndIso_app (x := x) (liftLetters F i) ((letters e).functor.obj c)
  refine ⟨p, ?_⟩
  simp only [letterWordIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, hp, lettersLiftIso_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The isomorphism of a further object with the one for which it stands has the given value. -/
theorem wordEnd_map_letterIso (l : E) : ∃ p q, (wordEnd (liftLetters F i)).map
    ((single (Letters e) ⋙ positiveToEnd x).map (letterIso e l).hom) =
      eqToHom p ≫ (i l).hom ≫ eqToHom q := by
  obtain ⟨p, hp⟩ := singleWordEndIso_app (x := x) (liftLetters F i) ((letters e).functor.obj (e l))
  obtain ⟨q, hq⟩ := singleWordEndIso_app (x := x) (liftLetters F i) (Sum.inr l : C ⊕ E)
  have h := (singleWordEndIso (x := x) (liftLetters F i)).hom.naturality (letterIso e l).hom
  rw [hp, hq, liftLetters_map_letterIso] at h
  exact ⟨p, q.symm, ((comp_eqToHom_iff q _ _).1 h).trans (Category.assoc _ _ _)⟩

end Letters

namespace CentralMultifusion

variable {k : Type 1} [Field k] {A : CentralMultifusion k} {X : PointedArrow k}
  (f : A ⟶ (endArrow k).obj X)

/-! ### The functors of an equivalence -/

/-- The functor on `B₁`. -/
def onSource : A.source.carrier ⥤ X.toGrayCat.EndUnit 1 := f.source.functor

instance : (onSource f).Braided := f.source.braided

instance : (onSource f).Additive := f.source.additive

instance : (onSource f).Linear k := f.source.linear

instance : (onSource f).IsEquivalence := f.source.isEquivalence

/-- The functor on `B₂`. -/
def onTarget : A.target.carrier ⥤ X.toGrayCat.EndUnit 0 := f.target.functor

instance : (onTarget f).Braided := f.target.braided

instance : (onTarget f).Additive := f.target.additive

instance : (onTarget f).Linear k := f.target.linear

instance : (onTarget f).IsEquivalence := f.target.isEquivalence

/-- The functor on `B₂ʳᵉᵛ`. -/
def onRevTarget : RevBraided A.target.carrier ⥤ X.toGrayCat.EndUnit 0 := onTarget f

instance : (onRevTarget f).Monoidal := inferInstanceAs (onTarget f).Monoidal

/-- The functor on `C`. -/
def onCarrier : A.carrier ⥤ (X.point ⟶ X.point) := f.functor

instance : (onCarrier f).Monoidal := f.monoidal

instance : (onCarrier f).Additive := f.additive

instance : (onCarrier f).Linear k := f.linear

instance : (onCarrier f).IsEquivalence := f.isEquivalence

/-- The identification of the actions of `B₁`. -/
def onSourceIso : CentralIso A.ofSource (X.toGrayCat.centralLeft X.point) (onSource f)
    (onCarrier f) :=
  f.ofSource

/-- The identification of the actions of `B₂`. -/
def onTargetIso : CentralIso A.ofTarget (X.toGrayCat.centralRight X.point) (onRevTarget f)
    (onCarrier f) :=
  f.ofTarget

/-! ### The functor on letters -/

/-- The value of an object of `B₁` or `B₂` is its action on the 1-morphism. -/
def letterValue : A.source.carrier ⊕ A.target.carrier → (X.point ⟶ X.point) :=
  Sum.elim (onSource f ⋙ X.toGrayCat.centralLeft X.point ⋙ DrinfeldCenter.forget _).obj
    (onTarget f ⋙ X.toGrayCat.centralRight X.point ⋙ DrinfeldCenter.forget _).obj

/-- These values are those of the objects of `C`. -/
def letterValueIso : ∀ l, (onCarrier f).obj (A.value l) ≅ letterValue f l
  | Sum.inl b => (onSourceIso f).iso.app b
  | Sum.inr b => (onTargetIso f).iso.app b

/-- The functor on letters. -/
abbrev onLetters : A.Letters ⥤ (X.point ⟶ X.point) := liftLetters (onCarrier f) (letterValueIso f)

/-- The functor on letters extends the functor on `C`. -/
def onLettersIso : A.endEquivalence.functor ⋙ wordEnd (onLetters f) ≅ onCarrier f :=
  letterWordIso (onCarrier f) (letterValueIso f)

instance : NatTrans.IsMonoidal (onLettersIso f).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (letterWordIso (onCarrier f) (letterValueIso f)).hom)

/-- The values of words respect the actions of `B₁`. -/
def onSourceWord : CentralIso A.ofSourceWord (X.toGrayCat.centralLeft X.point) (onSource f)
    (wordEnd (onLetters f)) :=
  A.ofSourceIso.desc ((onSourceIso f).ofTargetIso (onLettersIso f))

theorem onSourceWord_app (b : A.source.carrier) :
    ∃ p, (onSourceWord f).iso.hom.app b = eqToHom p :=
  CentralIso.desc_ofTargetIso_app _ _ _ (letterWordIso_app (x := A.arrow) _ _)
    (wordEnd_map_letterIso (x := A.arrow) (onCarrier f) (letterValueIso f) (Sum.inl b))

/-- The values of words respect the actions of `B₂`. -/
def onTargetWord : CentralIso A.ofTargetWord (X.toGrayCat.centralRight X.point) (onRevTarget f)
    (wordEnd (onLetters f)) :=
  A.ofTargetIso.desc ((onTargetIso f).ofTargetIso (onLettersIso f))

theorem onTargetWord_app (b : RevBraided A.target.carrier) :
    ∃ p, (onTargetWord f).iso.hom.app b = eqToHom p :=
  CentralIso.desc_ofTargetIso_app _ _ _ (letterWordIso_app (x := A.arrow) _ _)
    (wordEnd_map_letterIso (x := A.arrow) (onCarrier f) (letterValueIso f) (Sum.inr b))

/-! ### The extension -/

/-- The strict functor that extends an equivalence. -/
def extendFunctor : A.words ⟶ X.toGrayCat :=
  let α : CentralIso A.fromTarget (X.toGrayCat.centralRight X.point) (onTarget f)
    (wordEnd (onLetters f)) := onTargetWord f
  oneWayExtend (onTarget f) (onSource f) (onLetters f) α (onTargetWord_app f) (onSourceWord f)
    (onSourceWord_app f)

theorem extendFunctor_obj_point : (extendFunctor f).obj 0 1 A.point = X.point := rfl

/-- The extension is a weak equivalence. -/
theorem isWeakEquivalence_extendFunctor :
    LinearGrayCat.Functor.IsWeakEquivalence (extendFunctor f) where
  isEquivalence i j a _ := match i, j with
    | 0, 0 => inferInstanceAs ((positive A.target.carrier).ι ⋙ eval (onTarget f)).IsEquivalence
    | 0, 1 => inferInstanceAs ((positive A.Letters).ι ⋙ eval (onLetters f)).IsEquivalence
    | 1, 0 => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1 => inferInstanceAs ((positive A.source.carrier).ι ⋙ eval (onSource f)).IsEquivalence
  generates i j := match i, j with
    | 0, 0 => fun y =>
      let ⟨n, _, h⟩ := X.isMoritaDiagram.generates (X.toGrayCat.unit 0) y
      ⟨n, fun _ => A.words.unit 0, h⟩
    | 0, 1 => fun y =>
      let ⟨n, _, h⟩ := X.isMoritaDiagram.generates X.point y
      ⟨n, fun _ => A.point, h⟩
    | 1, 0 => fun y => absurd ((X.isMoritaDiagram.nonempty_iff 1 0).1 ⟨y⟩) (by decide)
    | 1, 1 => fun y =>
      let ⟨n, _, h⟩ := X.isMoritaDiagram.generates (X.toGrayCat.unit 1) y
      ⟨n, fun _ => A.words.unit 1, h⟩

/-- An equivalence to the endomorphisms of a 1-morphism extends to the free 1-morphism. -/
def extend : A.freeArrow ⟶ X where
  functor := extendFunctor f
  isWeakEquivalence := isWeakEquivalence_extendFunctor f
  obj_point := extendFunctor_obj_point f

end CentralMultifusion

end FurtherNotions.MugerFibre
