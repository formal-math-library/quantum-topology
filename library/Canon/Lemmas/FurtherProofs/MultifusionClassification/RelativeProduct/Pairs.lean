/-
Images of pairs of 2-morphisms, and isomorphisms given by pairs.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Tensoring
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Tensors

/-!
# Pairs of 2-morphisms

Equivariant 2-functors take pairs of 2-morphisms to pairs, and a pair of isomorphisms is an
isomorphism.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (arr cell_eq_iff)
open scoped MonoidalCategory

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D D' i j i' j')
  {P Q : (homCore X D i j).toTwoCat} {p q : P ⟶ Q} {u : p ⟶ q} {e : E}
  {x : Cells (X.toGrayCat.hom i j)} {y : Cells (D.toGrayCat.hom i j)}

theorem IsTensor.map (h : IsTensor u e x y) : IsTensor (((mapTwoFun F G).map P Q).map u) (t.obj e)
    (mapFun F.fn x * left ((F.fn.map _ _).obj (PairHom.fst q)) (cell (F.iso (Pair.fst Q) e).hom))
    (right ((G.fn.map _ _).obj (PairHom.snd p)) (cell (G.iso (Pair.snd P) e).inv) *
      mapFun G.fn y) := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, TwoHom.map_toHom F G _, PureTensor.cell_map_fst F G ⟨e, a, b⟩,
    PureTensor.cell_map_snd F G ⟨e, a, b⟩⟩

theorem IsPair.map (h : IsPair u x y) : IsPair (((mapTwoFun F G).map P Q).map u) (mapFun F.fn x)
    (mapFun G.fn y) := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, (TwoHom.map_toHom F G _).trans (PureTensor.moves_map_ofPair F G a b).toHom_eq.symm,
    rfl, rfl⟩

theorem map_ofPair (a : PairHom.fst p ⟶ PairHom.fst q) (b : PairHom.snd p ⟶ PairHom.snd q) :
    ((mapTwoFun F G).map P Q).map (PureTensor.ofPair a b).toHom =
      (PureTensor.ofPair (p := PairHom.map F G p) (q := PairHom.map F G q) ((F.fn.map _ _).map a)
        ((G.fn.map _ _).map b)).toHom :=
  (TwoHom.map_toHom F G _).trans (PureTensor.moves_map_ofPair F G a b).toHom_eq.symm

/-- Pairs with the same components are equal. -/
theorem cell_ofPair_congr {P' Q' : (homCore X D i j).toTwoCat} {p' q' : P' ⟶ Q'}
    {a : PairHom.fst p ⟶ PairHom.fst q} {b : PairHom.snd p ⟶ PairHom.snd q}
    {a' : PairHom.fst p' ⟶ PairHom.fst q'} {b' : PairHom.snd p' ⟶ PairHom.snd q'}
    (h : GrayCategories.cell a = GrayCategories.cell a')
    (h' : GrayCategories.cell b = GrayCategories.cell b') :
    GrayCategories.cell (show p ⟶ q from (PureTensor.ofPair a b).toHom) =
      GrayCategories.cell (show p' ⟶ q' from (PureTensor.ofPair a' b').toHom) := by
  obtain ⟨x, d⟩ := P
  obtain ⟨y, e⟩ := Q
  obtain ⟨x', d'⟩ := P'
  obtain ⟨y', e'⟩ := Q'
  obtain ⟨f, g⟩ := p
  obtain ⟨f₁, g₁⟩ := q
  obtain ⟨f', g'⟩ := p'
  obtain ⟨f₁', g₁'⟩ := q'
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cell_eq_iff.1 h
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := cell_eq_iff.1 h'
  dsimp only at h₁ h₂ h₁' h₂'
  subst h₁ h₂ h₁' h₂'
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₃'
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₄'
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq h₅'
  rfl

/-- An isomorphism given by a pair. -/
noncomputable def pairIso (a : PairHom.fst p ≅ PairHom.fst q) (b : PairHom.snd p ≅ PairHom.snd q) :
    p ≅ q where
  hom := (PureTensor.ofPair a.hom b.hom).toHom
  inv := (PureTensor.ofPair a.inv b.inv).toHom
  hom_inv_id := (IsPair.comp ⟨a.hom, b.hom, rfl, rfl, rfl⟩ ⟨a.inv, b.inv, rfl, rfl, rfl⟩).eq
    ((isPair_id p).congr (cell_hom_inv a).symm (cell_hom_inv b).symm)
  inv_hom_id := (IsPair.comp ⟨a.inv, b.inv, rfl, rfl, rfl⟩ ⟨a.hom, b.hom, rfl, rfl, rfl⟩).eq
    ((isPair_id q).congr (cell_inv_hom a).symm (cell_inv_hom b).symm)

/-- A retract given by a pair. -/
noncomputable def pairRetract (a : Retract (PairHom.fst p) (PairHom.fst q))
    (b : Retract (PairHom.snd p) (PairHom.snd q)) : Retract p q where
  i := (PureTensor.ofPair a.i b.i).toHom
  r := (PureTensor.ofPair a.r b.r).toHom
  retract := (IsPair.comp ⟨a.i, b.i, rfl, rfl, rfl⟩ ⟨a.r, b.r, rfl, rfl, rfl⟩).eq
    ((isPair_id p).congr ((cell_id _).symm.trans ((congrArg cell a.retract.symm).trans
      (cell_comp _ _))) ((cell_id _).symm.trans ((congrArg cell b.retract.symm).trans
        (cell_comp _ _))))

theorem isPair_pairIso (a : PairHom.fst p ≅ PairHom.fst q) (b : PairHom.snd p ≅ PairHom.snd q) :
    IsPair (pairIso a b).hom (cell a.hom) (cell b.hom) := ⟨a.hom, b.hom, rfl, rfl, rfl⟩

end

end FurtherProofs.RelativeProduct
