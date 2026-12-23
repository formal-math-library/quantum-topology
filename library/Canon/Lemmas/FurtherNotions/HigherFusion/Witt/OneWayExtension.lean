import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OneWay
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.PointedArrow

/-!
# Strict functors out of the free 3-category on a central multifusion category

Let `B₀` and `B₁` act centrally on `C`, and let `y` be a 1-morphism of a linear Gray category `D`.
Functors from `B₀` and `B₁` to the endomorphisms of the units of the ends of `y` and from `C` to
those of `y` extend to a strict functor from the free linear Gray category on `C` when they respect
the central actions.

## Main definitions

* `FurtherNotions.MugerFibre.wordCentralIso`: identifications of functors to Drinfeld centres extend to
  words.
* `FurtherNotions.MugerFibre.oneWayExtend`: the strict functor.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion HigherFusion.LinearTwoCat TensorCat
open ShortProofs.HigherFusion.WittVertices FurtherProofs.MultifusionClassification
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.MugerFibre

/-! ### Words -/

section Words

variable {k : Type w} [Field k] {B : Type u} [Category.{u} B] [MonoidalCategory B]
  [RightRigidCategory B] {E₀ E E' : LinearTwoCat.{w, u} k} {x : E₀} {y : E} {z : E'}
  {J : B ⥤ DrinfeldCenter (x ⟶ x)} [J.Monoidal]
  {K : (z ⟶ z) ⥤ DrinfeldCenter (y ⟶ y)} [K.Monoidal] {f : B ⥤ (z ⟶ z)} [f.Monoidal]
  {G : (x ⟶ x) ⥤ (y ⟶ y)} [G.Monoidal]

/-- An identification of functors to Drinfeld centres extends to words. -/
def wordCentralIso (α : CentralIso J K f G) : CentralIso (centralWord J) K (eval f) G :=
  α.ofIso (centralWordIso J) (evalIso f)

/-- The values of words in the centre are strict. -/
theorem isStrictFunctor_centralWord :
    IsStrictFunctor (centralWord J ⋙ DrinfeldCenter.forget (x ⟶ x)) :=
  have h : IsStrictFunctor (centralWord J) := isStrictFunctor_eval (toLoop J)
  h.comp ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

variable (hK : IsStrictFunctor (K ⋙ DrinfeldCenter.forget (y ⟶ y))) (hG : IsStrictFunctor G)
  (α : CentralIso J K f G) (hα : ∀ b, ∃ p, α.iso.hom.app b = eqToHom p)
include hK hG hα

/-- If an identification of functors to Drinfeld centres consists of identities, then so does its
extension to positive words. -/
theorem wordCentralIso_app (v : PositiveWord B) :
    ∃ p, (wordCentralIso α).iso.hom.app v.obj = eqToHom p := by
  have := (wordCentralIso α).isMonoidal
  have : NatTrans.IsMonoidal (Functor.isoWhiskerLeft (positive B).ι (wordCentralIso α).iso).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft (positive B).ι (wordCentralIso α).iso.hom))
  refine exists_app_eq_eqToHom
    (P := (positive B).ι ⋙ (centralWord J ⋙ DrinfeldCenter.forget (x ⟶ x)) ⋙ G)
    (Q := (positive B).ι ⋙ eval f ⋙ K ⋙ DrinfeldCenter.forget (y ⟶ y))
    (isStrictFunctor_ι.comp (isStrictFunctor_centralWord.comp hG))
    (isStrictFunctor_ι.comp ((isStrictFunctor_eval f).comp hK))
    (Functor.isoWhiskerLeft (positive B).ι (wordCentralIso α).iso) (fun b => ?_) v
  obtain ⟨p, hp⟩ := hα b
  have e₁ : (centralWord J).obj ((single B).obj b).obj = J.obj b := singleWord_obj (toLoop J) b
  have e₂ : (eval f).obj ((single B).obj b).obj = f.obj b := singleWord_obj f b
  have h₁ : (centralWordIso J).inv.app ((single B).obj b).obj =
    eqToHom e₁ ≫ J.map ((singleForgetIso B).inv.app b) := evalIso_inv_app_single (toLoop J) b
  have h₂ : (evalIso f).hom.app ((single B).obj b).obj =
    f.map ((singleForgetIso B).hom.app b) ≫ eqToHom e₂.symm := evalIso_hom_app_single f b
  have h₃ := α.iso.hom.naturality ((singleForgetIso B).inv.app b)
  have h₄ : (f ⋙ K ⋙ DrinfeldCenter.forget (y ⟶ y)).map ((singleForgetIso B).inv.app b) ≫
      (f ⋙ K ⋙ DrinfeldCenter.forget (y ⟶ y)).map ((singleForgetIso B).hom.app b) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (f ⋙ K ⋙ DrinfeldCenter.forget (y ⟶ y)).map_id _
  have h₅ : G.map ((DrinfeldCenter.forget (x ⟶ x)).map (J.map ((singleForgetIso B).inv.app b))) ≫
      α.iso.hom.app ((SignedWord.forget B).obj ((single B).obj b).obj) ≫
        (DrinfeldCenter.forget (y ⟶ y)).map (K.map (f.map ((singleForgetIso B).hom.app b))) =
          eqToHom p :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₄).trans ((Category.comp_id _).trans hp)))
  have q := (congrArg (fun X => G.obj ((DrinfeldCenter.forget (x ⟶ x)).obj X)) e₁).trans
    (p.trans (congrArg (fun Z => (DrinfeldCenter.forget (y ⟶ y)).obj (K.obj Z)) e₂).symm)
  refine ⟨q, (α.ofIso_app (centralWordIso J) (evalIso f) ((single B).obj b).obj).trans ?_⟩
  rw [h₁, h₂]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  rw [reassoc_of% h₅, eqToHom_trans, eqToHom_trans]

/-- Then the functors are equal on positive words. -/
theorem wordCentralIso_comp :
    (positive B).ι ⋙ (centralWord J ⋙ DrinfeldCenter.forget (x ⟶ x)) ⋙ G =
      ((positive B).ι ⋙ eval f) ⋙ K ⋙ DrinfeldCenter.forget (y ⟶ y) := by
  have h := wordCentralIso_app hK hG α hα
  refine CategoryTheory.Functor.ext (fun v => (h v).choose) fun v v' m => ?_
  obtain ⟨p, hp⟩ := h v
  obtain ⟨q, hq⟩ := h v'
  have n := (wordCentralIso α).iso.hom.naturality m.hom
  rw [hp, hq] at n
  rw [← Category.assoc, ← comp_eqToHom_iff q]
  exact n

/-- And the half-braidings are equal up to the names of their ends. -/
theorem cell_wordCentralIso (v : PositiveWord B) (X : x ⟶ x) :
    cell (G.map (DrinfeldCenter.halfBraiding ((centralWord J).obj v.obj) X).hom) =
      cell (DrinfeldCenter.halfBraiding (K.obj ((eval f).obj v.obj)) (G.obj X)).hom := by
  obtain ⟨p, hp⟩ := wordCentralIso_app hK hG α hα v
  have h := (wordCentralIso α).halfBraiding v.obj X
  obtain ⟨q, hq⟩ := hG.2 ((DrinfeldCenter.forget (x ⟶ x)).obj ((centralWord J).obj v.obj)) X
  obtain ⟨q', hq'⟩ := hG.δ X ((DrinfeldCenter.forget (x ⟶ x)).obj ((centralWord J).obj v.obj))
  rw [hp, hq, hq', MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
    eqToHom_trans] at h
  exact ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)).symm.trans
    ((congrArg (cell (B := E)) h).trans (cell_eqToHom_comp _ _))

end Words

/-! ### The strict functor -/

/-- 2-morphisms that agree with their ends are equal. -/
theorem heq_of_cell {B : Type*} [Bicategory B] {a b a' b' : B} {p q : a ⟶ b} {p' q' : a' ⟶ b'}
    {θ : p ⟶ q} {θ' : p' ⟶ q'} (h : cell θ = cell θ') : HEq θ θ' := by
  cases h
  rfl

/-- Functors that are equal after an identification are equal. -/
theorem heq_of_eq_comp_castEnd {k : Type w} [Field k] {E : LinearTwoCat.{w, u} k} {W : Type*}
    [Category W] {a b : E} (h : a = b) {P : W ⥤ (b ⟶ b)} {Q : W ⥤ (a ⟶ a)}
    (e : P = Q ⋙ castEnd h) : HEq P Q := by
  subst h
  exact heq_of_eq (e.trans Q.comp_id)

variable {k : Type w} [Field k]
  {B₀ : Type u} [Category.{u} B₀] [Preadditive B₀] [Linear k B₀] [MonoidalCategory B₀]
  [RightRigidCategory B₀] [IsMultifusion k B₀] [BraidedCategory B₀]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsMultifusion k C]
  {B₁ : Type u} [Category.{u} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [RightRigidCategory B₁] [IsMultifusion k B₁] [BraidedCategory B₁]
  {x : positiveTwoCat C k} {J₀ : B₀ ⥤ DrinfeldCenter (x ⟶ x)} [J₀.Monoidal]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
  {J₁ : B₁ ⥤ DrinfeldCenter (x ⟶ x)} [J₁.Braided]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
  {hJ₀ : ∀ a b : B₀, Functor.LaxMonoidal.μ J₀ a b ≫ J₀.map (β_ b a).inv =
    (β_ (J₀.obj a) (J₀.obj b)).hom ≫ Functor.LaxMonoidal.μ J₀ b a}
  {hJ : ∀ a b, Centralize (J₁.obj a) (J₀.obj b)}
  {D : LinearGrayCat.{w, u} k (Fin 2)} {y : D.hom 0 1}

/-- The values of positive words. -/
def wordEnd (F : C ⥤ (y ⟶ y)) [F.Monoidal] : (x ⟶ x) ⥤ (y ⟶ y) := (positive C).ι ⋙ eval F

instance (F : C ⥤ (y ⟶ y)) [F.Monoidal] : (wordEnd (x := x) F).Monoidal :=
  inferInstanceAs ((positive C).ι ⋙ eval F).Monoidal

/-- The values of positive words are strict. -/
theorem isStrictFunctor_wordEnd (F : C ⥤ (y ⟶ y)) [F.Monoidal] :
    IsStrictFunctor (wordEnd (x := x) F) :=
  isStrictFunctor_ι.comp (isStrictFunctor_eval F)

/-- The central action is strict. -/
theorem isStrictFunctor_centralLeft : IsStrictFunctor (D.centralLeft y ⋙ DrinfeldCenter.forget _) :=
  ⟨⟨_, (Category.id_comp _).trans (D.ε_actLeft y).choose_spec⟩,
    fun a b => ⟨_, D.μ_centralLeft y a b⟩⟩

/-- The central action is strict. -/
theorem isStrictFunctor_centralRight :
    IsStrictFunctor (D.centralRight y ⋙ DrinfeldCenter.forget _) :=
  ⟨⟨_, (Category.id_comp _).trans (D.ε_actRight y).choose_spec⟩,
    fun a b => ⟨_, D.μ_centralRight y a b⟩⟩

variable (f₀ : B₀ ⥤ D.EndUnit 0) [f₀.Braided] [f₀.Additive] [f₀.Linear k]
  (f₁ : B₁ ⥤ D.EndUnit 1) [f₁.Braided] [f₁.Additive] [f₁.Linear k]
  (F : C ⥤ (y ⟶ y)) [F.Monoidal] [F.Additive] [F.Linear k]
  (α₀ : CentralIso J₀ (D.centralRight y) f₀ (wordEnd F))
  (hα₀ : ∀ b, ∃ p, α₀.iso.hom.app b = eqToHom p)
  (α₁ : CentralIso J₁ (D.centralLeft y) f₁ (wordEnd F))
  (hα₁ : ∀ b, ∃ p, α₁.iso.hom.app b = eqToHom p)

/-- **Functors that respect the central actions extend to a strict functor** from the free linear
Gray category. -/
def oneWayExtend : oneWay J₀ J₁ hJ₀ hJ ⟶ D where
  obj i j := match i, j with
    | 0, 0 => fun _ => D.unit 0
    | 0, 1 => fun _ => y
    | 1, 0 => fun a => isEmptyElim (α := emptyTwoCat k) a
    | 1, 1 => fun _ => D.unit 1
  fn i j := match i, j with
    | 0, 0 => wordFun f₀
    | 0, 1 => wordFun F
    | 1, 0 => emptyFun _ _
    | 1, 1 => wordFun f₁
  obj_unit i := match i with
    | 0 => rfl
    | 1 => rfl
  obj_tensor {i j l} a b := match i, j, l with
    | 0, 0, 0 => (D.unit_tensor _).symm
    | 0, 0, 1 => (D.unit_tensor _).symm
    | 0, 1, 1 => (D.tensor_unit _).symm
    | 1, 1, 1 => (D.unit_tensor _).symm
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
  fn_left {i j l} a x _ := match i, j, l with
    | 0, 0, 0 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _)).symm
    | 0, 0, 1 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _)).symm
    | 0, 1, 1 => heq_of_eq_comp_castEnd (D.tensor_unit y)
      (wordCentralIso_comp isStrictFunctor_centralLeft (isStrictFunctor_wordEnd F) α₁ hα₁)
    | 1, 1, 1 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _)).symm
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
  fn_right {i j l} b x _ := match i, j, l with
    | 0, 0, 0 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _)).symm
    | 0, 0, 1 => heq_of_eq_comp_castEnd (D.unit_tensor y)
      (wordCentralIso_comp isStrictFunctor_centralRight (isStrictFunctor_wordEnd F) α₀ hα₀)
    | 0, 1, 1 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _)).symm
    | 1, 1, 1 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _)).symm
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
  fn_interchange {i j l a _ b _} u v := match i, j, l with
    | 0, 0, 0 => (eval_map_braiding_inv f₀ u.obj v.obj).trans (interchange_endUnit_hom _ _).symm
    | 0, 0, 1 => heq_of_cell ((cell_wordCentralIso isStrictFunctor_centralRight
        (isStrictFunctor_wordEnd F) α₀ hα₀ u v).trans (cell_swapRight_hom D _ _))
    | 0, 1, 1 => heq_of_cell ((cell_inv (e := (wordEnd F).mapIso (DrinfeldCenter.halfBraiding
        ((centralWord J₁).obj v.obj) u)) (cell_wordCentralIso isStrictFunctor_centralLeft
          (isStrictFunctor_wordEnd F) α₁ hα₁ v u)).trans (cell_swapLeft_inv D _ _))
    | 1, 1, 1 => (eval_map_braiding_inv f₁ u.obj v.obj).trans (interchange_endUnit_hom _ _).symm
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨a⟩).elim
    | 1, 1, 0 => (not_nonempty_emptyTwoCat ⟨b⟩).elim

end FurtherNotions.MugerFibre
