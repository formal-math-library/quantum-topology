/-
2-morphisms of the relative tensor product of two linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.HomObject
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralWords

/-!
# 2-morphisms of a relative tensor product

Let `X` and `D` be linear Gray categories over a multifusion category `E`.  Their relative tensor
product has pairs of objects and pairs of 1-morphisms.  A *pure tensor* from `(f, g)` to `(f', g')`
consists of an object `e` of `E` and of 2-morphisms `f ⟶ f' ≫ e` and `e ≫ g ⟶ g'`, and 2-morphisms
are pure tensors up to moving a morphism of `E` from one side to the other.  As the functor of
2-morphisms `e ≫ g ⟶ g'` is represented by an object of `E`, they are the 2-morphisms from `f` to
the composite of `f'` with the representing object.

* `Pair`, `PairHom`: the objects and 1-morphisms.
* `PureTensor`: the pure tensors.
* `PureTensor.toHom`: the 2-morphism of a pure tensor.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct exists_homObject)
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

section Classify

variable [IsAlgClosed k] [IsMultifusion k E] (D : CentralCat.{w, u} k ι E) {i j : ι}
  {d d' : D.toGrayCat.hom i j} {e e' : E}

/-- The object of morphisms between two 1-morphisms. -/
noncomputable def homObject (g g' : d ⟶ d') : E := (exists_homObject D g g').choose

/-- The universal 2-morphism of an object of morphisms. -/
noncomputable def eval (g g' : d ⟶ d') : act D d (homObject D g g') ≫ g ⟶ g' :=
  (exists_homObject D g g').choose_spec.choose

variable {g g' : d ⟶ d'}

/-- The morphism to the object of morphisms given by a 2-morphism with coefficients. -/
noncomputable def classify (b : act D d e ≫ g ⟶ g') : e ⟶ homObject D g g' :=
  (Equiv.ofBijective _ ((exists_homObject D g g').choose_spec.choose_spec e)).symm b

theorem classify_eval (b : act D d e ≫ g ⟶ g') :
    right g (actMap D d (classify D b)) * cell (eval D g g') = cell b := by
  rw [actMap, right_cell, ← cell_comp]
  exact congrArg cell
    ((Equiv.ofBijective _ ((exists_homObject D g g').choose_spec.choose_spec e)).apply_symm_apply b)

theorem eq_classify {b : act D d e ≫ g ⟶ g'} {s : e ⟶ homObject D g g'}
    (h : right g (actMap D d s) * cell (eval D g g') = cell b) : s = classify D b := by
  rw [actMap, right_cell, ← cell_comp] at h
  exact ((Equiv.ofBijective _
    ((exists_homObject D g g').choose_spec.choose_spec e)).eq_symm_apply).2 (cell_injective h)

end Classify

variable (X D : CentralCat.{w, u} k ι E)

/-- A pair of objects of two linear Gray categories. -/
structure Pair (i j : ι) where
  /-- The object of the first. -/
  fst : X.toGrayCat.hom i j
  /-- The object of the second. -/
  snd : D.toGrayCat.hom i j

variable {X D} {i j l m : ι} {O P Q R : Pair X D i j}

/-- A pair of 1-morphisms of two linear Gray categories. -/
structure PairHom (P Q : Pair X D i j) where
  /-- The 1-morphism of the first. -/
  fst : P.fst ⟶ Q.fst
  /-- The 1-morphism of the second. -/
  snd : P.snd ⟶ Q.snd

/-- A pure tensor: a pair of 2-morphisms with a coefficient. -/
structure PureTensor (p q : PairHom P Q) where
  /-- The coefficient. -/
  coeff : E
  /-- The 2-morphism of the first Gray category. -/
  fst : p.fst ⟶ q.fst ≫ act X Q.fst coeff
  /-- The 2-morphism of the second Gray category. -/
  snd : act D P.snd coeff ≫ p.snd ⟶ q.snd

namespace PairHom

/-- The identity pair. -/
abbrev id (P : Pair X D i j) : PairHom P P := ⟨𝟙 _, 𝟙 _⟩

/-- The composite of pairs of 1-morphisms. -/
abbrev comp (p : PairHom P Q) (q : PairHom Q R) : PairHom P R := ⟨p.fst ≫ q.fst, p.snd ≫ q.snd⟩

end PairHom

namespace PureTensor

variable {p q r : PairHom P Q}

/-- The pure tensor of a pair of 2-morphisms. -/
abbrev ofPair (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) : PureTensor p q where
  coeff := tensorUnit E
  fst := a ≫ (ρ_ _).inv ≫ q.fst ◁ (actUnit X _).hom
  snd := (actUnit D _).inv ▷ p.snd ≫ (λ_ _).hom ≫ b

/-- The composite of pure tensors. -/
abbrev comp (a : PureTensor p q) (b : PureTensor q r) : PureTensor p r where
  coeff := tensorObj b.coeff a.coeff
  fst := a.fst ≫ b.fst ▷ _ ≫ (α_ _ _ _).hom ≫ r.fst ◁ (actTensor X _ _ _).hom
  snd := (actTensor D _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ a.snd ≫ b.snd

/-- Whiskering a pure tensor on the left. -/
abbrev whiskerLeft (o : PairHom O P) (a : PureTensor p q) : PureTensor (o.comp p) (o.comp q) where
  coeff := a.coeff
  fst := o.fst ◁ a.fst ≫ (α_ _ _ _).inv
  snd := (α_ _ _ _).inv ≫ (pass D a.coeff o.snd).hom ▷ _ ≫ (α_ _ _ _).hom ≫ o.snd ◁ a.snd

/-- Whiskering a pure tensor on the right. -/
abbrev whiskerRight (a : PureTensor p q) (r : PairHom Q R) : PureTensor (p.comp r) (q.comp r) where
  coeff := a.coeff
  fst := a.fst ▷ r.fst ≫ (α_ _ _ _).hom ≫ q.fst ◁ (pass X a.coeff r.fst).hom ≫ (α_ _ _ _).inv
  snd := (α_ _ _ _).inv ≫ a.snd ▷ r.snd

/-- Moving a morphism of coefficients from the first factor of a pure tensor to the second gives
another one. -/
def Moves {P' Q' : Pair X D i j} {p' q' : PairHom P' Q'} (a : PureTensor p q)
    (a' : PureTensor p' q') : Prop :=
  ∃ s : a.coeff ⟶ a'.coeff, cell a.fst * left q.fst (actMap X Q.fst s) = cell a'.fst ∧
    right p.snd (actMap D P.snd s) * cell a'.snd = cell a.snd

end PureTensor

variable [IsAlgClosed k] [IsMultifusion k E]

/-- The 2-morphisms of the relative tensor product. -/
def TwoHom (p q : PairHom P Q) : Type u := p.fst ⟶ q.fst ≫ act X Q.fst (homObject D p.snd q.snd)

noncomputable instance (p q : PairHom P Q) : AddCommGroup (TwoHom p q) :=
  inferInstanceAs (AddCommGroup (p.fst ⟶ q.fst ≫ act X Q.fst (homObject D p.snd q.snd)))

noncomputable instance (p q : PairHom P Q) : Module k (TwoHom p q) :=
  inferInstanceAs (Module k (p.fst ⟶ q.fst ≫ act X Q.fst (homObject D p.snd q.snd)))

namespace PureTensor

variable {p q r : PairHom P Q}

/-- The 2-morphism of a pure tensor. -/
noncomputable def toHom (a : PureTensor p q) : TwoHom p q :=
  a.fst ≫ q.fst ◁ (centralAct X _).map (classify D a.snd)

/-- The pure tensor of a 2-morphism. -/
noncomputable def ofHom (α : TwoHom p q) : PureTensor p q :=
  ⟨homObject D p.snd q.snd, α, eval D _ _⟩

theorem classify_eval_self (g g' : P.snd ⟶ Q.snd) : classify D (eval D g g') = 𝟙 _ := by
  refine (eq_classify D ?_).symm
  exact (congrArg (right g · * _) ((congrArg cell ((centralAct D _).map_id _)).trans
    (cell_id _))).trans ((congrArg (· * _) (map_one _)).trans (one_mul _))

theorem toHom_ofHom (α : TwoHom p q) : (ofHom α).toHom = α := by
  refine (congrArg (fun s => α ≫ q.fst ◁ (centralAct X _).map s) (classify_eval_self _ _)).trans ?_
  simp only [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id]
  exact Category.comp_id _

theorem moves_ofHom (a : PureTensor p q) : a.Moves (ofHom a.toHom) :=
  ⟨classify D a.snd, (congrArg (_ * ·) (left_cell _ _)).trans (cell_comp _ _).symm,
    classify_eval D a.snd⟩

theorem Moves.toHom_eq {a a' : PureTensor p q} (h : a.Moves a') : a.toHom = a'.toHom := by
  obtain ⟨s, h₁, h₂⟩ := h
  have h : s ≫ classify D a'.snd = classify D a.snd := by
    refine eq_classify D ?_
    rw [actMap, CategoryTheory.Functor.map_comp, cell_comp, map_mul, mul_assoc]
    exact (congrArg _ (classify_eval D a'.snd)).trans h₂
  rw [toHom, toHom, ← h, CategoryTheory.Functor.map_comp, Bicategory.whiskerLeft_comp]
  rw [actMap, left_cell, ← cell_comp] at h₁
  rw [← cell_injective h₁, Category.assoc]

end PureTensor

end FurtherProofs.RelativeProduct
