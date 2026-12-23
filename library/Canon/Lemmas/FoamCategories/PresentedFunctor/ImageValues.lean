/-
Values of lifted translations on idempotents of single words.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift
import Canon.Lemmas.FoamCategories.PresentedFunctor.PartialTranslation
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Values on idempotents of single words

An image of an idempotent on a 1-morphism that goes to zero is zero, and an image of an
idempotent that goes to an identity is the image of the 1-morphism.  A partial translation sends
a sum without good summands to zero and the one good word of a sum of one summand to its
translation.

* `FoamCat.IdempotentImage.isZero`, `FoamCat.IdempotentImage.isoMap`: the two kinds of images.
* `FoamCat.PartialTranslation.isZero_sumMap`, `FoamCat.PartialTranslation.sumMapOfGood`: the
  values of a partial translation on sums of at most one good summand.
* `FoamCat.PartialTranslation.sumMap₂_eq_id`: idempotents that become identities.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ u₄ u₅ u₆ u₇

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat

namespace IdempotentImage

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : Pseudofunctor B D} {a b : B} {f g : a ⟶ b} {p : f ⟶ f} {q : g ⟶ g}
  (S : IdempotentImage F p) (T : IdempotentImage F q)

/-- An image of an idempotent on a 1-morphism that goes to zero is zero. -/
theorem isZero [Preadditive (F.obj a ⟶ F.obj b)] (h : Limits.IsZero (F.map f)) :
    Limits.IsZero S.obj :=
  (Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [← S.incl_proj, h.eq_of_src S.proj 0, Limits.comp_zero])

/-- An image of an idempotent that goes to an identity is the image of the 1-morphism. -/
@[simps]
def isoMap (h : F.map₂ p = 𝟙 (F.map f)) : S.obj ≅ F.map f where
  hom := S.incl
  inv := S.proj
  hom_inv_id := S.incl_proj
  inv_hom_id := S.proj_incl.trans h

/-- Between such images a 2-morphism is its own image. -/
theorem mapHom_comp_isoMap (φ : f ⟶ g) (hp : F.map₂ p = 𝟙 (F.map f))
    (hq : F.map₂ q = 𝟙 (F.map g)) :
    S.mapHom T φ ≫ (T.isoMap hq).hom = (S.isoMap hp).hom ≫ F.map₂ φ := by
  simp only [mapHom, isoMap_hom, Category.assoc, T.proj_incl, hq, Category.comp_id]

end IdempotentImage

namespace PartialTranslation

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  [Grading (PresentedBicategory k act reg dom cod R)]
  {X' : Type u₅} {L' : Type u₆} {G' : Type u₇} {act' : L' → X' → X'} {reg' : G' → X'}
  {dom' cod' : G' → List L'} {R' : X' → List L' → List L' → Set (PreCell k L' G')}
  [Grading (PresentedBicategory k act' reg' dom' cod' R')]

variable (T : PartialTranslation act reg dom cod R act' reg' dom' cod' R')
  {a b : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))} {M : a ⟶ b}

/-- A sum without good summands goes to zero. -/
theorem isZero_sumMap (h : ∀ i, ¬ T.Good a.as.as.as (M.X i).1.1) :
    Limits.IsZero (T.sumMap M) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 (Mat_.hom_ext _ _ fun i _ => ?_)
  exact absurd i.2 (h i.1)

/-- The translation of a good word, shifted. -/
abbrev wordImage (f : a.as ⟶ b.as) (hf : T.Good a.as.as.as f.1.1) : T.sumObj a ⟶ T.sumObj b :=
  (Mat_.embedding _).obj (Shifted.Hom.mk
    (homMk (f.1.1.map T.letter) ((T.wordAct_map _ _ hf).trans (congrArg T.obj f.1.2))) f.2)

/-- A sum of one good summand goes to the translation of this summand. -/
def sumMapOfGood (f : a.as ⟶ b.as) (hf : T.Good a.as.as.as f.1.1) :
    T.sumMap ((Mat_.embedding _).obj f : a ⟶ b) ≅ T.wordImage f hf :=
  shuffleIso
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨PUnit.unit, hf⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
    fun _ => ⟨rfl, rfl⟩

/-- A matrix whose representative differs from an identity by relations after the translation
goes to an identity. -/
theorem sumMap₂_eq_id {φ : M ⟶ M} {ρ : M.ι → M.ι → PreCell k L G} (hρ : Rep φ ρ)
    (h : ∀ i j : (T.sumMap M).ι, T.diag a.as.as.as (ρ i.1 j.1) - oneMat id i j ∈
      ideal k act' reg' dom' cod' R' (T.obj a.as.as.as) ((M.X i.1).1.1.map T.letter)
        ((M.X j.1).1.1.map T.letter)) :
    T.sumMap₂ φ = 𝟙 (T.sumMap M) :=
  ((T.rep_sumMap₂ hρ).of_sub_mem h fun i j => ((rep_id (T.sumMap M)).mem_cells i j)).ext
    (rep_id _) fun _ _ => rfl

/-- The ones of the isomorphism with the translation. -/
theorem rep_sumMapOfGood_hom (f : a.as ⟶ b.as) (hf : T.Good a.as.as.as f.1.1) :
    Rep (T.sumMapOfGood f hf).hom fun _ _ => (1 : PreCell k L' G') := fun i j =>
  ⟨one_mem_cells_of_eq _ rfl, by
    obtain ⟨_, e⟩ := rep_shuffle (M := T.sumMap ((Mat_.embedding _).obj f : a ⟶ b))
      (N := T.wordImage f hf) (fun _ => PUnit.unit) (fun _ => ⟨rfl, rfl⟩) i j
    exact e.trans (cell_congr (if_pos (Subsingleton.elim (α := PUnit) _ _)))⟩

/-- The ones of its inverse. -/
theorem rep_sumMapOfGood_inv (f : a.as ⟶ b.as) (hf : T.Good a.as.as.as f.1.1) :
    Rep (T.sumMapOfGood f hf).inv fun _ _ => (1 : PreCell k L' G') := fun i j =>
  ⟨one_mem_cells_of_eq _ rfl, by
    obtain ⟨_, e⟩ := rep_shuffle (M := T.wordImage f hf)
      (N := T.sumMap ((Mat_.embedding _).obj f : a ⟶ b)) (fun _ => ⟨PUnit.unit, hf⟩)
      (fun _ => ⟨rfl, rfl⟩) i j
    exact e.trans (cell_congr (if_pos (Subtype.ext rfl)))⟩

/-- Between sums of one good summand a matrix goes to the translation of its one entry. -/
theorem rep_sumMapOfGood_conj {f g : a.as ⟶ b.as} (hf : T.Good a.as.as.as f.1.1)
    (hg : T.Good a.as.as.as g.1.1)
    {φ : ((Mat_.embedding _).obj f : a ⟶ b) ⟶ (Mat_.embedding _).obj g}
    {ρ : PUnit → PUnit → PreCell k L G} (hρ : Rep φ ρ) :
    Rep ((T.sumMapOfGood f hf).inv ≫ T.sumMap₂ φ ≫ (T.sumMapOfGood g hg).hom)
      fun _ _ => T.diag a.as.as.as (ρ PUnit.unit PUnit.unit) := by
  classical
  have h := (T.rep_sumMapOfGood_inv f hf).comp
    ((T.rep_sumMap₂ hρ).comp (T.rep_sumMapOfGood_hom g hg))
  refine h.of_sub_mem (fun i j => ?_) fun i j => T.diag_mem (hρ.mem_cells PUnit.unit PUnit.unit)
  refine (congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _)
  have : Subsingleton (T.sumMap ((Mat_.embedding _).obj f : a ⟶ b)).ι :=
    ⟨fun _ _ => Subtype.ext rfl⟩
  have : Subsingleton (T.sumMap ((Mat_.embedding _).obj g : a ⟶ b)).ι :=
    ⟨fun _ _ => Subtype.ext rfl⟩
  refine (Fintype.sum_subsingleton _ ⟨PUnit.unit, hf⟩).trans ((one_mul _).trans ?_)
  exact (Fintype.sum_subsingleton _ ⟨PUnit.unit, hg⟩).trans (mul_one _)

end PartialTranslation

end FoamCat
