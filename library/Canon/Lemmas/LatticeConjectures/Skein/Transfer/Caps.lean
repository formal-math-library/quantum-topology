import Canon.Lemmas.LatticeConjectures.Modular.VisitKink
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Pairs
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Word
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily
import Canon.Lemmas.Tangle.Ribbon.Valuation
import Canon.ModifiedTrace

/-!
# The caps of a vertex under a braided functor

A braided monoidal functor that carries the objects of points to given objects and the caps of
the points to given caps carries the fold of a point over a rim to one cap of the given ones, with
a crossing before it where the curve leaves the bottom sheet, the folds of a word to the word
folded pairwise, and the nested caps of a word to the nested caps.

## Main definitions

* `LatticeConjectures.Skein.pointCup`, `LatticeConjectures.Skein.pointCap`: the cups and caps
  of the points in a category with duals and twists.
* `LatticeConjectures.Modular.capEval`, `LatticeConjectures.Modular.foldEval`,
  `LatticeConjectures.Modular.rimEval`, `LatticeConjectures.Modular.nestedEval`: the caps of the
  given objects.

## Main results

* `LatticeConjectures.Modular.map_foldCap`, `LatticeConjectures.Modular.map_rimCap`,
  `LatticeConjectures.Modular.map_nestedCap`.
* `LatticeConjectures.Skein.Splittings.Vacuum.exists_pointIso`: the realisation carries the cups
  and caps of the points to those of the category.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal FusionTheory

universe w v u t

noncomputable section

namespace LatticeConjectures.Modular

section Eval

variable {M : Type w} {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C) {pt : α → M × Bool} {σ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The given cap at a point and its partner. -/
def capEval (a : α) : X (pt a) ⊗ X (pt (σ a)) ⟶ 𝟙_ C :=
  X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ ev (pt a)

/-- A word capped against its partners in the opposite order, which stand in front of `acc`. -/
def nestedEval : ∀ w acc : List α,
    wordObj (fun a => X (pt a)) w ⊗ wordObj (fun a => X (pt a)) ((w.map σ).reverseAux acc) ⟶
      wordObj (fun a => X (pt a)) acc
  | [], _ => (λ_ _).hom
  | a :: w, acc => (α_ _ _ _).hom ≫ X (pt a) ◁ nestedEval w (σ a :: acc) ≫
      (α_ _ _ _).inv ≫ capEval ev hσ a ▷ _ ≫ (λ_ _).hom

variable [BraidedCategory C]

/-- The fold of a point: one cap, whose left leg is the point in the sheet that the curve
enters, after a crossing where the curve leaves the bottom sheet. -/
def foldEval : ∀ p : M × Bool, X p ⊗ X (opposite p) ⟶ 𝟙_ C
  | (s, true) => (β_ (X (s, false)) (X (s, true))).inv ≫ ev (s, false)
  | (s, false) => ev (s, false)

/-- The word of one sheet beside that of the other sheet, the top passing over the bottom,
folded pairwise. -/
def rimEval : ∀ w : List α,
    wordObj (fun a => X (pt a)) w ⊗ wordObj (fun a => X (pt a)) (w.map σ) ⟶ 𝟙_ C
  | [] => (λ_ (𝟙_ C)).hom
  | a :: w => tensorδ _ _ _ _ ≫
      ((X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ foldEval ev (pt a)) ⊗ₘ rimEval w) ≫ (λ_ _).hom

end Eval

section Step

variable {A : Type*} [Category A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (F : A ⥤ C) [F.Monoidal] {P P' W R Z : A} {p p' o r z : C}
  (fP : F.obj P ⟶ p) (fP' : F.obj P' ⟶ p') (fW : F.obj W ⟶ o) (fR : F.obj R ⟶ r)

/-- A cap behind a word that is capped already goes to the same composite of the images. -/
theorem map_nested_step (fZ : F.obj Z ⟶ z) {k : W ⊗ R ⟶ P' ⊗ Z} {k' : o ⊗ r ⟶ p' ⊗ z}
    {c : P ⊗ P' ⟶ 𝟙_ A} {c' : p ⊗ p' ⟶ 𝟙_ C}
    (hk : μ F W R ≫ F.map k ≫ δ F P' Z ≫ (fP' ⊗ₘ fZ) = (fW ⊗ₘ fR) ≫ k')
    (hc : μ F P P' ≫ F.map c ≫ η F = (fP ⊗ₘ fP') ≫ c') :
    μ F (P ⊗ W) R ≫ F.map ((α_ _ _ _).hom ≫ P ◁ k ≫ (α_ _ _ _).inv ≫ c ▷ Z ≫ (λ_ Z).hom) ≫ fZ =
      ((δ F P W ≫ (fP ⊗ₘ fW)) ⊗ₘ fR) ≫ (α_ _ _ _).hom ≫ p ◁ k' ≫ (α_ _ _ _).inv ≫
        c' ▷ z ≫ (λ_ z).hom := by
  calc
    _ = δ F P W ▷ F.obj R ≫ (α_ _ _ _).hom ≫ F.obj P ◁ (μ F W R ≫ F.map k ≫ δ F P' Z) ≫
        (α_ _ _ _).inv ≫ (μ F P P' ≫ F.map c ≫ η F) ▷ F.obj Z ≫ (λ_ _).hom ≫ fZ := by
      simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
        Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_whiskerLeft,
        Functor.Monoidal.map_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    _ = δ F P W ▷ F.obj R ≫ (α_ _ _ _).hom ≫
        (fP ⊗ₘ ((μ F W R ≫ F.map k ≫ δ F P' Z) ≫ (fP' ⊗ₘ fZ))) ≫
          (α_ _ _ _).inv ≫ c' ▷ z ≫ (λ_ z).hom := by
      rw [← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality_assoc,
        tensorHom_comp_whiskerRight_assoc, ← hc, tensorHom_def _ fZ]
      simp only [Category.assoc, leftUnitor_naturality]
    _ = _ := by
      simp only [Category.assoc]
      rw [hk, ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc,
        ← whiskerRight_comp_tensorHom]
      simp only [Category.assoc]

/-- The left unitor goes to the left unitor. -/
theorem map_leftUnitor_step (f : F.obj R ⟶ r) :
    μ F (𝟙_ A) R ≫ F.map (λ_ R).hom ≫ f = (η F ⊗ₘ f) ≫ (λ_ r).hom := by
  rw [Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]

end Step

section Braided

variable {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (F : A ⥤ C) [F.Monoidal]
  (hbr : ∀ Y Z : A, μ F Y Z ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y)
include hbr

/-- The inverse crossing goes to the inverse crossing. -/
theorem map_braiding_inv (Y Z : A) :
    μ F Z Y ≫ F.map (β_ Y Z).inv = (β_ (F.obj Y) (F.obj Z)).inv ≫ μ F Y Z := by
  rw [← cancel_mono (F.map (β_ Y Z).hom), Category.assoc, ← F.map_comp, Iso.inv_hom_id,
    F.map_id, Category.comp_id, Category.assoc, hbr, Iso.inv_hom_id_assoc]

/-- The regrouping of two pairs goes to the regrouping. -/
theorem map_tensorδ (Y₁ Y₂ Z₁ Z₂ : A) :
    μ F (Y₁ ⊗ Z₁) (Y₂ ⊗ Z₂) ≫ F.map (tensorδ Y₁ Y₂ Z₁ Z₂) =
      (δ F Y₁ Z₁ ⊗ₘ δ F Y₂ Z₂) ≫ tensorδ _ _ _ _ ≫ (μ F Y₁ Y₂ ⊗ₘ μ F Z₁ Z₂) ≫
        μ F (Y₁ ⊗ Y₂) (Z₁ ⊗ Z₂) := by
  have h : F.map (β_ Y₂ Z₁).inv =
      δ F Z₁ Y₂ ≫ (β_ (F.obj Y₂) (F.obj Z₁)).inv ≫ μ F Y₂ Z₁ := by
    rw [← map_braiding_inv F hbr, Functor.Monoidal.δ_μ_assoc]
  simp only [tensorδ, F.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, h, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, tensorHom_def (δ F Y₁ Z₁),
    tensorHom_def' (μ F Y₁ Y₂),
    Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  monoidal

/-- The regrouping back goes to the regrouping back. -/
theorem map_tensorμ (Y₁ Y₂ Z₁ Z₂ : A) :
    (μ F Y₁ Y₂ ⊗ₘ μ F Z₁ Z₂) ≫ μ F _ _ ≫ F.map (tensorμ Y₁ Y₂ Z₁ Z₂) =
      tensorμ _ _ _ _ ≫ (μ F Y₁ Z₁ ⊗ₘ μ F Y₂ Z₂) ≫ μ F _ _ := by
  have : Mono (F.map (tensorδ Y₁ Y₂ Z₁ Z₂)) :=
    ⟨fun {W} g g' h => by
      simpa [← F.map_comp] using congrArg (· ≫ F.map (tensorμ Y₁ Y₂ Z₁ Z₂)) h⟩
  rw [← cancel_mono (F.map (tensorδ Y₁ Y₂ Z₁ Z₂)), Category.assoc, Category.assoc,
    ← F.map_comp, tensorμ_tensorδ, F.map_id, Category.comp_id, Category.assoc, Category.assoc,
    map_tensorδ F hbr, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ, id_tensorHom_id, Category.id_comp, ← Category.assoc (tensorμ _ _ _ _),
    tensorμ_tensorδ, Category.id_comp]

variable {P P' W R : A} {p p' o r : C} (fP : F.obj P ⟶ p) (fP' : F.obj P' ⟶ p')
  (fW : F.obj W ⟶ o) (fR : F.obj R ⟶ r)

/-- A pair folded beside folded words goes to the same composite of the images. -/
theorem map_fold_step {c : P ⊗ P' ⟶ 𝟙_ A} {c' : p ⊗ p' ⟶ 𝟙_ C} {k : W ⊗ R ⟶ 𝟙_ A}
    {k' : o ⊗ r ⟶ 𝟙_ C} (hc : μ F P P' ≫ F.map c ≫ η F = (fP ⊗ₘ fP') ≫ c')
    (hk : μ F W R ≫ F.map k ≫ η F = (fW ⊗ₘ fR) ≫ k') :
    μ F (P ⊗ W) (P' ⊗ R) ≫ F.map (tensorδ _ _ _ _ ≫ (c ⊗ₘ k) ≫ (λ_ (𝟙_ A)).hom) ≫ η F =
      ((δ F P W ≫ (fP ⊗ₘ fW)) ⊗ₘ (δ F P' R ≫ (fP' ⊗ₘ fR))) ≫ tensorδ _ _ _ _ ≫
        (c' ⊗ₘ k') ≫ (λ_ (𝟙_ C)).hom := by
  have hnat : ((fP ⊗ₘ fW) ⊗ₘ (fP' ⊗ₘ fR)) ≫ tensorδ _ _ _ _ =
      tensorδ _ _ _ _ ≫ ((fP ⊗ₘ fP') ⊗ₘ (fW ⊗ₘ fR)) :=
    (δ_natural (F := tensor C) (X := (F.obj P, F.obj P')) (Y := (p, p'))
      (X' := (F.obj W, F.obj R)) (Y' := (o, r)) (fP, fP') (fW, fR)).symm
  rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% hnat,
    tensorHom_comp_tensorHom_assoc, ← hc, ← hk, F.map_comp, Category.assoc,
    reassoc_of% map_tensorδ F hbr, F.map_comp, Category.assoc, ← μ_natural_assoc,
    Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  simp only [← Category.assoc, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, tensorHom_def, leftUnitor_naturality]

end Braided

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type t}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : T.Obj ⥤ C) [F.Monoidal]
  {X : M × Bool → C} (e : ∀ p, F.obj (pointObj T p) ≅ X p)
  {ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C}
  (hev : ∀ p, μ F (pointObj T p) (pointObj T (opposite p)) ≫ F.map (adjointHom (cup p)) ≫
    η F = ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ ev p)
  {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))
include hev

/-- The cap of a point goes to the given cap. -/
theorem map_capAt (a : α) :
    μ F (pointObj T (pt a)) (pointObj T (pt (σ a))) ≫ F.map (capAt hσ a) ≫ η F =
      ((e (pt a)).hom ⊗ₘ (e (pt (σ a))).hom) ≫ capEval ev hσ a := by
  have key : ∀ (p q : M × Bool) (h : q = opposite p),
      μ F (pointObj T p) (pointObj T q) ≫
          F.map (adjointHom (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) h.symm))) ≫
          η F = ((e p).hom ⊗ₘ (e q).hom) ≫ X p ◁ eqToHom (congrArg X h) ≫ ev p := by
    rintro p _ rfl
    simpa using hev p
  exact key _ _ (hσ a)

/-- A word against its nested partners goes to the nested caps. -/
theorem map_nestedCap : ∀ w acc : List α,
    μ F (pointsObj T pt w) (pointsObj T pt ((w.map σ).reverseAux acc)) ≫
        F.map (nestedCap hσ w acc) ≫ (mapWordIso F (fun a => e (pt a)) acc).hom =
      ((mapWordIso F (fun a => e (pt a)) w).hom ⊗ₘ
          (mapWordIso F (fun a => e (pt a)) ((w.map σ).reverseAux acc)).hom) ≫
        nestedEval ev hσ w acc
  | [], acc => map_leftUnitor_step F (mapWordIso F (fun a => e (pt a)) acc).hom
  | a :: w, acc =>
    map_nested_step F _ _ _ _ _ (map_nestedCap w (σ a :: acc)) (map_capAt F e hev hσ a)

variable [BraidedCategory C] (B : T.Braiding)
  (hbr : letI := B.braidedCategory
    ∀ Y Z : T.Obj, μ F Y Z ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y)
include hbr

/-- The fold of a point goes to one cap of the given ones. -/
theorem map_foldCap (a : α) :
    μ F (pointObj T (pt a)) (pointObj T (pt (σ a))) ≫ F.map (foldCap hσ B a) ≫ η F =
      ((e (pt a)).hom ⊗ₘ (e (pt (σ a))).hom) ≫
        X (pt a) ◁ eqToHom (congrArg X (hσ a)) ≫ foldEval ev (pt a) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ (p q : M × Bool) (h : q = opposite p),
      μ F (pointObj T p) (pointObj T q) ≫
          F.map ((bif p.2 then T.topologicalSpin B p.1 else 1) •
            adjointHom (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) h.symm))) ≫ η F =
        ((e p).hom ⊗ₘ (e q).hom) ≫ X p ◁ eqToHom (congrArg X h) ≫ foldEval ev p := by
    rintro ⟨s, b⟩ _ rfl
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    cases b
    · simpa [foldEval] using hev (s, false)
    · have h := hev (s, false)
      have hk := braiding_inv_comp_labelEvaluation B s
      rw [show adjointHom (cup (T := T) (s, false)) = labelEvaluation s from
        adjointHom_adjointHom _] at h
      simp only [cond_true]
      have h2 := map_braiding_inv F hbr (simpleObj T (T.dual s)) (simpleObj T s)
      rw [show adjointHom (cup (T := T) (s, true)) = adjointHom (labelCoevaluation s) from rfl,
        ← hk, F.map_comp, Category.assoc]
      refine (reassoc_of% h2) _ |>.trans ((congrArg (_ ≫ ·) h).trans ?_)
      exact (BraidedCategory.braiding_inv_naturality_assoc (e (s, true)).hom (e (s, false)).hom
        (ev (s, false))).symm
  exact key _ _ (hσ a)

/-- The folds of a word go to the word folded pairwise. -/
theorem map_rimCap : ∀ w : List α,
    letI := B.braidedCategory
    μ F (pointsObj T pt w) (pointsObj T pt (w.map σ)) ≫ F.map (rimCap hσ B w) ≫ η F =
      ((mapWordIso F (fun a => e (pt a)) w).hom ⊗ₘ
          (mapWordIso F (fun a => e (pt a)) (w.map σ)).hom) ≫ rimEval ev hσ w
  | [] => map_leftUnitor_step F (η F)
  | a :: w =>
    letI := B.braidedCategory
    map_fold_step F hbr _ _ _ _ (map_foldCap F e hev hσ B hbr a) (map_rimCap w)

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Limits Modular TangleB.RibbonCat

section Points

variable {M : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (S : M → C)

/-- The object of a point: the label where the curve exits, its chosen dual where it enters. -/
abbrev pointColour (p : M × Bool) : C :=
  valuationObj (S p.1) p.2

/-- The cup of two opposite points, the given one on the left. -/
def pointCup : ∀ p : M × Bool, 𝟙_ C ⟶ pointColour S p ⊗ pointColour S (opposite p)
  | (s, true) => η_ (S s) (S s)ᘁ
  | (s, false) => leftCup θ (S s)

/-- The cap of two opposite points, the given one on the left. -/
def pointCap : ∀ p : M × Bool, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C
  | (s, true) => ModifiedTrace.twistedEvaluation θ (S s)
  | (s, false) => ε_ (S s) (S s)ᘁ

end Points

namespace Splittings.Vacuum

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ)

omit [RightRigidCategory C] in
/-- The adjoint of a pair creation is realised as the annihilation of the pair. -/
theorem realMonoidal_map_adjoint {a b : M} (i : T.V a b T.one) :
    letI := ν.realMonoidal
    μ (realFunctor T S) (simpleObj T a) (simpleObj T b) ≫
        (realFunctor T S).map (adjointHom (splitting i)) ≫ η (realFunctor T S) =
      ((realSimpleIso T S a).hom ⊗ₘ (realSimpleIso T S b).hom) ≫ ν.pairCap i := by
  refine (cancel_epi ((realSimpleIso T S a).symm ⊗ᵢ (realSimpleIso T S b).symm).hom).1 ?_
  change (realIncl S (gen T a) ⊗ₘ realIncl S (gen T b)) ≫
      σ.realFuse (simpleObj T a) (simpleObj T b) ≫ realMap S (adjointHom (splitting i)) ≫
        realProj S (gen T T.one) ≫ ν.iso.hom =
    (realIncl S (gen T a) ⊗ₘ realIncl S (gen T b)) ≫
      (realProj S (gen T a) ⊗ₘ realProj S (gen T b)) ≫ σ.fuse i ≫ ν.iso.hom
  rw [tensorHom_comp_tensorHom_assoc, realIncl_realProj, realIncl_realProj, if_pos rfl,
    if_pos rfl, id_tensorHom_id, Category.id_comp, ← σ.realFuse_realMap_adjoint i]
  simp only [Category.assoc]

omit [RightRigidCategory C] in
/-- A pair creation is realised as the creation of the pair. -/
theorem realMonoidal_map_splitting {a b : M} (i : T.V a b T.one) :
    letI := ν.realMonoidal
    ε (realFunctor T S) ≫ (realFunctor T S).map (splitting i) ≫
        δ (realFunctor T S) (simpleObj T a) (simpleObj T b) ≫
          ((realSimpleIso T S a).hom ⊗ₘ (realSimpleIso T S b).hom) = ν.pairCup i := by
  change (ν.iso.inv ≫ realIncl S (gen T T.one)) ≫ realMap S (splitting i) ≫
    σ.realSplit (simpleObj T a) (simpleObj T b) ≫
      (realProj S (gen T a) ⊗ₘ realProj S (gen T b)) = _
  rw [Category.assoc, σ.realIncl_realMap_splitting]
  rfl

/-- The realisation of the points, carrying their cups and caps to those of the category. -/
theorem exists_pointIso :
    letI := ν.realMonoidal
    ∃ e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p,
      (∀ p, ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p) ∧
      ∀ p, μ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup p)) ≫ η (realFunctor T S) =
        ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ pointCap θ S p := by
  let _ := ν.realMonoidal
  choose j hη hη' hε hε' using ν.exists_pointDual
  refine ⟨fun p => match p with
    | (s, true) => realSimpleIso T S s
    | (s, false) => realSimpleIso T S (T.dual s) ≪≫ j s, ?_, ?_⟩
  · rintro ⟨s, _ | _⟩
    · change ε (realFunctor T S) ≫ (realFunctor T S).map (adjointHom (labelEvaluation s)) ≫
        δ (realFunctor T S) (simpleObj T (T.dual s)) (simpleObj T s) ≫
          ((realSimpleIso T S (T.dual s) ≪≫ j s).hom ⊗ₘ (realSimpleIso T S s).hom) =
            leftCup θ (S s)
      rw [hη' s, labelEvaluation, adjointHom_smul, adjointHom_adjointHom, Functor.map_smul,
        ← realMonoidal_map_splitting ν (T.cupRev s)]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.trans_hom, star_inv₀]
      erw [tensorHom_comp_whiskerRight]
      rfl
    · change ε (realFunctor T S) ≫ (realFunctor T S).map (labelCoevaluation s) ≫
        δ (realFunctor T S) (simpleObj T s) (simpleObj T (T.dual s)) ≫
          ((realSimpleIso T S s).hom ⊗ₘ (realSimpleIso T S (T.dual s) ≪≫ j s).hom) =
            η_ (S s) (S s)ᘁ
      rw [hη s, labelCoevaluation, Functor.map_smul, ← realMonoidal_map_splitting ν (T.cup s)]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.trans_hom]
      erw [tensorHom_comp_whiskerLeft]
      rfl
  · rintro ⟨s, _ | _⟩
    · change μ (realFunctor T S) (simpleObj T (T.dual s)) (simpleObj T s) ≫
        (realFunctor T S).map (adjointHom (adjointHom (labelEvaluation s))) ≫
          η (realFunctor T S) =
        ((realSimpleIso T S (T.dual s) ≪≫ j s).hom ⊗ₘ (realSimpleIso T S s).hom) ≫
          ε_ (S s) (S s)ᘁ
      rw [hε s, adjointHom_adjointHom, labelEvaluation, Functor.map_smul, Linear.smul_comp,
        Linear.comp_smul, realMonoidal_map_adjoint ν (T.cupRev s), Iso.trans_hom]
      erw [tensorHom_comp_whiskerRight_assoc]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      erw [Linear.comp_smul]
      rfl
    · change μ (realFunctor T S) (simpleObj T s) (simpleObj T (T.dual s)) ≫
        (realFunctor T S).map (adjointHom (labelCoevaluation s)) ≫ η (realFunctor T S) =
        ((realSimpleIso T S s).hom ⊗ₘ (realSimpleIso T S (T.dual s) ≪≫ j s).hom) ≫
          (θ.hom.app (S s) ▷ (S s)ᘁ ≫ (β_ (S s) (S s)ᘁ).hom ≫ ε_ (S s) (S s)ᘁ)
      rw [hε' s, labelCoevaluation, adjointHom_smul, Functor.map_smul, Linear.smul_comp,
        Linear.comp_smul, realMonoidal_map_adjoint ν (T.cup s), Iso.trans_hom,
        Complex.star_def, Complex.conj_ofReal]
      erw [tensorHom_comp_whiskerLeft_assoc]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      erw [Linear.comp_smul]
      rfl

end Splittings.Vacuum

end LatticeConjectures.Skein
