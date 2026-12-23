import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Product

/-!
# Words of pairs of 2-morphisms

`IsPairWord p q w x y`: the word `w` of 2-morphisms of a relative tensor product is the element of a
pair of 2-morphisms from `p` to `q` with elements `x` and `y`. The operations of a linear Gray
category respect this.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {P Q P' Q' : (homCore X D i j).toTwoCat} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)}

theorem IsPair.castSquare {p : P ⟶ P} {q : P ⟶ Q} {r : Q ⟶ Q} {e : p ≫ q ≅ q ≫ r}
    (he : IsPair e.hom x y) (hP : P = P') (hQ : Q = Q') {f : P' ⟶ Q'} (hf : HEq q f) :
    IsPair (castSquare hP hQ e hf).hom x y := by
  subst hP hQ; obtain rfl := eq_of_heq hf; exact he

end

variable {P Q R S : (relativeProduct X D).hom i j} {p q r : P ⟶ Q}
  {w w' : Cells ((relativeProduct X D).hom i j)} {x x' : Cells (X.toGrayCat.hom i j)}
  {y y' : Cells (D.toGrayCat.hom i j)}

/-- A word is the element of a pair of 2-morphisms between two 1-morphisms. -/
def IsPairWord (p q : P ⟶ Q) (w : Cells ((relativeProduct X D).hom i j))
    (x : Cells (X.toGrayCat.hom i j)) (y : Cells (D.toGrayCat.hom i j)) : Prop :=
  ∃ u : p ⟶ q, w = cell u ∧ IsPair u x y

theorem IsPair.word {u : p ⟶ q} (h : IsPair u x y) : IsPairWord p q (cell u) x y := ⟨u, rfl, h⟩

namespace IsPairWord

theorem eq (h : IsPairWord p q w x y) (h' : IsPairWord p q w' x' y') (hx : x = x') (hy : y = y') :
    w = w' := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact congrArg cell (hu.eq_of hv hx hy)

theorem congr (h : IsPairWord p q w x y) (hw : w = w') (hx : x = x') (hy : y = y') :
    IsPairWord p q w' x' y' := hw ▸ hx ▸ hy ▸ h

theorem comp (h : IsPairWord p q w x y) (h' : IsPairWord q r w' x' y') :
    IsPairWord p r (w * w') (x * x') (y * y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact ⟨u ≫ v, (cell_comp _ _).symm, hu.comp hv⟩

theorem whiskerLeft {p q : Q ⟶ R} (h : IsPairWord p q w x y) (o : P ⟶ Q) :
    IsPairWord (o ≫ p) (o ≫ q) (left o w) (left (PairHom.fst o) x) (left (PairHom.snd o) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨o ◁ u, left_cell _ _, hu.whiskerLeft o⟩

theorem whiskerRight (h : IsPairWord p q w x y) (o : Q ⟶ R) :
    IsPairWord (p ≫ o) (q ≫ o) (right o w) (right (PairHom.fst o) x) (right (PairHom.snd o) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u ▷ o, right_cell _ _, hu.whiskerRight o⟩

theorem cast {p' q' : P ⟶ Q} (h : IsPairWord p q w x y) (hp : p = p') (hq : q = q') :
    IsPairWord p' q' w x y := hp ▸ hq ▸ h

theorem cast' {P' Q' : (relativeProduct X D).hom i j} {p' q' : P' ⟶ Q'}
    (h : IsPairWord p q w x y) (hP : P = P') (hQ : Q = Q') (hp : p ≍ p') (hq : q ≍ q') :
    IsPairWord p' q' w x y := by
  subst hP hQ
  exact h.cast (eq_of_heq hp) (eq_of_heq hq)

theorem castEnd {p q : P ⟶ P} (h : IsPairWord p q w x y) (hP : P = Q) :
    IsPairWord ((LinearTwoCat.castEnd hP).obj p) ((LinearTwoCat.castEnd hP).obj q) w x y := by
  subst hP
  exact h

theorem one (h : p = q) : IsPairWord p q 1 1 1 :=
  ⟨eqToHom h, (cell_eqToHom h).symm, isPair_eqToHom h⟩

theorem tensorRight (h : IsPairWord p q w x y) (T : (relativeProduct X D).hom j l) :
    IsPairWord ((((relativeProduct X D).right T).map _ _).obj p)
      ((((relativeProduct X D).right T).map _ _).obj q)
      (Cells.tensorRight (relativeProduct X D) T w)
      (Cells.tensorRight X.toGrayCat (Pair.fst T) x)
      (Cells.tensorRight D.toGrayCat (Pair.snd T) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(((relativeProduct X D).right T).map _ _).map u, mapFun_cell _ _, hu.map _ _⟩

theorem tensorLeft (h : IsPairWord p q w x y) (T : (relativeProduct X D).hom l i) :
    IsPairWord ((((relativeProduct X D).left T).map _ _).obj p)
      ((((relativeProduct X D).left T).map _ _).obj q) (Cells.tensorLeft (relativeProduct X D) T w)
      (Cells.tensorLeft X.toGrayCat (Pair.fst T) x)
      (Cells.tensorLeft D.toGrayCat (Pair.snd T) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(((relativeProduct X D).left T).map _ _).map u, mapFun_cell _ _, hu.map _ _⟩

theorem crossInv {i' : ι} {P P' : (relativeProduct X D).hom i i'}
    {Q Q' : (relativeProduct X D).hom i' j} (p : P ⟶ P') (q : Q ⟶ Q') :
    IsPairWord ((((relativeProduct X D).left P).map _ _).obj q ≫
        (((relativeProduct X D).right Q').map _ _).obj p)
      ((((relativeProduct X D).right Q).map _ _).obj p ≫
        (((relativeProduct X D).left P').map _ _).obj q) (Cells.crossInv (relativeProduct X D) p q)
      (Cells.crossInv X.toGrayCat (PairHom.fst p) (PairHom.fst q))
      (Cells.crossInv D.toGrayCat (PairHom.snd p) (PairHom.snd q)) :=
  ⟨_, rfl, _, _, rfl, rfl, rfl⟩

theorem braiding {i : ι} (z z' : (relativeProduct X D).EndUnit i) :
    IsPairWord (z ≫ z') (z' ≫ z) (Cells.crossInv (relativeProduct X D) z' z)
      (Cells.crossInv X.toGrayCat (PairHom.fst z') (PairHom.fst z))
      (Cells.crossInv D.toGrayCat (PairHom.snd z') (PairHom.snd z)) := by
  let C := relativeProduct X D
  have hR (z : C.EndUnit i) : ((C.right (C.unit i)).map (C.unit i) (C.unit i)).obj z ≍ z :=
    heq_obj (C.tensor_unit _) (C.tensor_unit _) (C.right_unit _ _) z
  have hL (z : C.EndUnit i) : ((C.left (C.unit i)).map (C.unit i) (C.unit i)).obj z ≍ z :=
    heq_obj (C.unit_tensor _) (C.unit_tensor _) (C.left_unit _ _) z
  have h := C.tensor_unit (C.unit i)
  exact (crossInv z' z).cast' h h (LinearTwoCat.heq_comp h h h (hL z) (hR z'))
    (LinearTwoCat.heq_comp h h h (hR z') (hL z))

theorem actRight {i : ι} {z z' : (relativeProduct X D).EndUnit i}
    {w : Cells ((relativeProduct X D).hom i i)} {x : Cells (X.toGrayCat.hom i i)}
    {y : Cells (D.toGrayCat.hom i i)} (h : IsPairWord z z' w x y)
    (P : (relativeProduct X D).hom i j) :
    IsPairWord (((relativeProduct X D).actRight P).obj z)
    (((relativeProduct X D).actRight P).obj z')
      (Cells.tensorRight (relativeProduct X D) P w)
      (Cells.tensorRight X.toGrayCat (Pair.fst P) x)
      (Cells.tensorRight D.toGrayCat (Pair.snd P) y) :=
  (h.tensorRight P).castEnd ((relativeProduct X D).unit_tensor P)

theorem actLeft {j : ι} {z z' : (relativeProduct X D).EndUnit j}
    {w : Cells ((relativeProduct X D).hom j j)} {x : Cells (X.toGrayCat.hom j j)}
    {y : Cells (D.toGrayCat.hom j j)} (h : IsPairWord z z' w x y)
    (P : (relativeProduct X D).hom i j) :
    IsPairWord (((relativeProduct X D).actLeft P).obj z) (((relativeProduct X D).actLeft P).obj z')
      (Cells.tensorLeft (relativeProduct X D) P w)
      (Cells.tensorLeft X.toGrayCat (Pair.fst P) x)
      (Cells.tensorLeft D.toGrayCat (Pair.snd P) y) :=
  (h.tensorLeft P).castEnd ((relativeProduct X D).tensor_unit P)

theorem swapRight (z : (relativeProduct X D).EndUnit i) (f : P ⟶ Q) :
    IsPairWord (((relativeProduct X D).actRight P).obj z ≫ f)
      (f ≫ ((relativeProduct X D).actRight Q).obj z) (Cells.cross (relativeProduct X D) z f)
      (Cells.cross X.toGrayCat (PairHom.fst z) (PairHom.fst f))
      (Cells.cross D.toGrayCat (PairHom.snd z) (PairHom.snd f)) :=
  ⟨_, (cell_swapRight _ z f).symm, (isPair_interchange z f).castSquare _ _ _⟩

theorem swapLeft (z : (relativeProduct X D).EndUnit j) (f : P ⟶ Q) :
    IsPairWord (((relativeProduct X D).actLeft P).obj z ≫ f)
      (f ≫ ((relativeProduct X D).actLeft Q).obj z) (Cells.crossInv (relativeProduct X D) f z)
      (Cells.crossInv X.toGrayCat (PairHom.fst f) (PairHom.fst z))
      (Cells.crossInv D.toGrayCat (PairHom.snd f) (PairHom.snd z)) :=
  ⟨_, (cell_swapLeft _ z f).symm, IsPair.castSquare ⟨_, _, rfl, rfl, rfl⟩ _ _ _⟩

end IsPairWord

end FurtherProofs.RelativeProduct
