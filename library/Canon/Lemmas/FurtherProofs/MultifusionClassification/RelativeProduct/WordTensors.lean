import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.WordPairs

/-!
# Words of pure tensors

`IsTensorWord p q w e x y`: the word `w` of 2-morphisms of a relative tensor product is the element
of a pure tensor from `p` to `q` with coefficient `e` and elements `x` and `y`.  The operations of a
linear Gray category respect this.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {P Q : (homCore X D i j).toTwoCat} {p q r : P ⟶ Q} {e e' : E}
  {x x' : Cells (X.toGrayCat.hom i j)} {y y' : Cells (D.toGrayCat.hom i j)}

theorem IsTensor.comp_tensor {u : p ⟶ q} {v : q ⟶ r} (h : IsTensor u e x y)
    (h' : IsTensor v e' x' y') : IsTensor (u ≫ v) (tensorObj e' e)
      (x * right (act X (Pair.fst Q) e) x' *
        left (PairHom.fst r) (cell (actTensor X (Pair.fst Q) e' e).hom))
      (right (PairHom.snd p) (cell (actTensor D (Pair.snd P) e' e).inv) *
        left (act D (Pair.snd P) e') y * y') := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  obtain ⟨a', b', rfl, rfl, rfl⟩ := h'
  exact ⟨_, _, (toHom_comp _ _).symm, PureTensor.cell_comp_fst ⟨e, a, b⟩ ⟨e', a', b'⟩,
    PureTensor.cell_comp_snd ⟨e, a, b⟩ ⟨e', a', b'⟩⟩

/-- Pure tensors that differ by a morphism of coefficients are equal. -/
theorem IsTensor.eq_of_moves {u v : p ⟶ q} (h : IsTensor u e x y) (h' : IsTensor v e' x' y')
    (s : e ⟶ e') (hx : x * left (PairHom.fst q) (actMap X (Pair.fst Q) s) = x')
    (hy : right (PairHom.snd p) (actMap D (Pair.snd P) s) * y' = y) : u = v := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  obtain ⟨a', b', rfl, rfl, rfl⟩ := h'
  exact PureTensor.Moves.toHom_eq ⟨s, hx, hy⟩

end

variable {P Q R : (relativeProduct X D).hom i j} {p q r : P ⟶ Q}
  {w w' : Cells ((relativeProduct X D).hom i j)} {e e' : E} {x x' : Cells (X.toGrayCat.hom i j)}
  {y y' : Cells (D.toGrayCat.hom i j)}

/-- A word is the element of a pure tensor between two 1-morphisms. -/
def IsTensorWord (p q : P ⟶ Q) (w : Cells ((relativeProduct X D).hom i j)) (e : E)
    (x : Cells (X.toGrayCat.hom i j)) (y : Cells (D.toGrayCat.hom i j)) : Prop :=
  ∃ u : p ⟶ q, w = cell u ∧ IsTensor u e x y

theorem IsPairWord.isTensorWord (h : IsPairWord p q w x y) : IsTensorWord p q w (tensorUnit E)
    (x * left (PairHom.fst q) (cell (actUnit X (Pair.fst Q)).hom))
    (right (PairHom.snd p) (cell (actUnit D (Pair.snd P)).inv) * y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u, rfl, hu.isTensor⟩

theorem IsPairWord.comp_tensor (h : IsPairWord p q w x y) (h' : IsTensorWord q r w' e x' y') :
    IsTensorWord p r (w * w') e (x * x') (left (act D (Pair.snd P) e) y * y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact ⟨u ≫ v, (cell_comp _ _).symm, hu.comp_tensor hv⟩

namespace IsTensorWord

theorem isTensor {u : p ⟶ q} (h : IsTensorWord p q (cell u) e x y) : IsTensor u e x y := by
  obtain ⟨v, hv, h⟩ := h
  exact cell_injective hv ▸ h

theorem eq_of_moves (h : IsTensorWord p q w e x y) (h' : IsTensorWord p q w' e' x' y')
    (s : e ⟶ e') (hx : x * left (PairHom.fst q) (actMap X (Pair.fst Q) s) = x')
    (hy : right (PairHom.snd p) (actMap D (Pair.snd P) s) * y' = y) : w = w' := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact congrArg cell (hu.eq_of_moves hv s hx hy)

theorem eq (h : IsTensorWord p q w e x y) (h' : IsTensorWord p q w' e x' y') (hx : x = x')
    (hy : y = y') : w = w' := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact congrArg cell (hu.eq_of hv hx hy)

theorem congr (h : IsTensorWord p q w e x y) (hw : w = w') (hx : x = x') (hy : y = y') :
    IsTensorWord p q w' e x' y' := hw ▸ hx ▸ hy ▸ h

theorem comp (h : IsTensorWord p q w e x y) (h' : IsPairWord q r w' x' y') :
    IsTensorWord p r (w * w') e (x * right (act X (Pair.fst Q) e) x') (y * y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact ⟨u ≫ v, (cell_comp _ _).symm, hu.comp hv⟩

theorem comp_tensor (h : IsTensorWord p q w e x y) (h' : IsTensorWord q r w' e' x' y') :
    IsTensorWord p r (w * w') (tensorObj e' e) (x * right (act X (Pair.fst Q) e) x' *
        left (PairHom.fst r) (cell (actTensor X (Pair.fst Q) e' e).hom))
      (right (PairHom.snd p) (cell (actTensor D (Pair.snd P) e' e).inv) *
        left (act D (Pair.snd P) e') y * y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  exact ⟨u ≫ v, (cell_comp _ _).symm, hu.comp_tensor hv⟩

theorem whiskerLeft {p q : Q ⟶ R} (h : IsTensorWord p q w e x y) (o : P ⟶ Q) :
    IsTensorWord (o ≫ p) (o ≫ q) (left o w) e (left (PairHom.fst o) x)
      (right (PairHom.snd p) (cell (pass D e (PairHom.snd o)).hom) * left (PairHom.snd o) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨o ◁ u, left_cell _ _, hu.whiskerLeft o⟩

theorem whiskerRight (h : IsTensorWord p q w e x y) (o : Q ⟶ R) :
    IsTensorWord (p ≫ o) (q ≫ o) (right o w) e
      (right (PairHom.fst o) x * left (PairHom.fst q) (cell (pass X e (PairHom.fst o)).hom))
      (right (PairHom.snd o) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u ▷ o, right_cell _ _, hu.whiskerRight o⟩

theorem cast {p' q' : P ⟶ Q} (h : IsTensorWord p q w e x y) (hp : p = p') (hq : q = q') :
    IsTensorWord p' q' w e x y := hp ▸ hq ▸ h

theorem castEnd {p q : P ⟶ P} (h : IsTensorWord p q w e x y) (hP : P = Q) :
    IsTensorWord ((LinearTwoCat.castEnd hP).obj p) ((LinearTwoCat.castEnd hP).obj q) w e x y := by
  subst hP
  exact h

theorem tensorRight (h : IsTensorWord p q w e x y) (T : (relativeProduct X D).hom j l) :
    IsTensorWord ((((relativeProduct X D).right T).map _ _).obj p)
      ((((relativeProduct X D).right T).map _ _).obj q)
      (Cells.tensorRight (relativeProduct X D) T w) e
      (Cells.tensorRight X.toGrayCat (Pair.fst T) x)
      (Cells.tensorRight D.toGrayCat (Pair.snd T) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(((relativeProduct X D).right T).map _ _).map u, mapFun_cell _ _, hu.tensorRight _⟩

theorem tensorLeft (h : IsTensorWord p q w e x y) (T : (relativeProduct X D).hom l i) :
    IsTensorWord ((((relativeProduct X D).left T).map _ _).obj p)
      ((((relativeProduct X D).left T).map _ _).obj q)
      (Cells.tensorLeft (relativeProduct X D) T w) e
      (Cells.tensorLeft X.toGrayCat (Pair.fst T) x *
        left (((X.toGrayCat.left (Pair.fst T)).map _ _).obj (PairHom.fst q))
          (cell (passLeft X e (Pair.fst T) (Pair.fst Q)).hom))
      (right (((D.toGrayCat.left (Pair.snd T)).map _ _).obj (PairHom.snd p))
          (cell (passLeft D e (Pair.snd T) (Pair.snd P)).inv) *
        Cells.tensorLeft D.toGrayCat (Pair.snd T) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨(((relativeProduct X D).left T).map _ _).map u, mapFun_cell _ _, hu.tensorLeft _⟩

theorem actRight {i : ι} {z z' : (relativeProduct X D).EndUnit i}
    {w : Cells ((relativeProduct X D).hom i i)} {x : Cells (X.toGrayCat.hom i i)}
    {y : Cells (D.toGrayCat.hom i i)} (h : IsTensorWord z z' w e x y)
    (P : (relativeProduct X D).hom i j) :
    IsTensorWord (((relativeProduct X D).actRight P).obj z)
      (((relativeProduct X D).actRight P).obj z') (Cells.tensorRight (relativeProduct X D) P w) e
      (Cells.tensorRight X.toGrayCat (Pair.fst P) x)
      (Cells.tensorRight D.toGrayCat (Pair.snd P) y) :=
  (h.tensorRight P).castEnd ((relativeProduct X D).unit_tensor P)

end IsTensorWord

end FurtherProofs.RelativeProduct
