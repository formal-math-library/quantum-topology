/-
Invertible foams, and sideways crossings with invertible mates.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces
import Canon.Lemmas.FoamCategories.Sideways.SquareMate

/-!
# Invertible foams

* `FoamCat.IsFoamIso`: a combination of foams with a two-sided inverse modulo the relations.
* `FoamCat.IsFoamIso.one`, `FoamCat.IsFoamIso.mul`, `FoamCat.IsFoamIso.whisk`: closure.
* `FoamCat.isFoamIso_interchange`, `FoamCat.isFoamIso_interchangeInv`, `FoamCat.isFoamIso_assoc`,
  `FoamCat.isFoamIso_mergeCoassoc`: the exchanges of vertices and the seam crossings.
* `FoamCat.IsSquareMate.isFoamIso_untranspose`: a square whose mate is invertible has an
  invertible sideways composite.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The foam `m` from `x` to `y` has a two-sided inverse modulo the relations. -/
structure IsFoamIso (o : Option (List ℕ)) (x y : List WebStep) (m : FoamCell k) : Prop where
  /-- It is a foam. -/
  mem : m ∈ foamCells k n o x y
  /-- It has an inverse. -/
  exists_inverse : ∃ m' ∈ foamCells k n o y x,
    FoamEq k n o x x (m * m') 1 ∧ FoamEq k n o y y (m' * m) 1

variable {k n} {o o' : Option (List ℕ)} {x y z X Y : List WebStep} {m m' : FoamCell k}

namespace IsFoamIso

/-- The identity is invertible. -/
theorem one : IsFoamIso k n o x x 1 :=
  ⟨one_mem_cells _ _, 1, one_mem_cells _ _, by simp [FoamEq.refl], by simp [FoamEq.refl]⟩

/-- An inverse is invertible. -/
theorem of_inverse (hm : m ∈ foamCells k n o x y) (hm' : m' ∈ foamCells k n o y x)
    (h : FoamEq k n o x x (m * m') 1) (h' : FoamEq k n o y y (m' * m) 1) :
    IsFoamIso k n o x y m :=
  ⟨hm, m', hm', h, h'⟩

/-- Vertical composites are invertible. -/
theorem mul (h : IsFoamIso k n o x y m) (h' : IsFoamIso k n o y z m') :
    IsFoamIso k n o x z (m * m') := by
  obtain ⟨hm, a, ha, e₁, e₂⟩ := h
  obtain ⟨hm', b, hb, f₁, f₂⟩ := h'
  exact of_inverse (mul_mem_cells hm hm') (mul_mem_cells hb ha) (.mul_nested hm ha e₁ f₁)
    (.mul_nested hb hm' f₂ e₂)

/-- An equal foam is invertible. -/
theorem congr (h : IsFoamIso k n o x y m) (e : FoamEq k n o x y m m') :
    IsFoamIso k n o x y m' := by
  obtain ⟨hm, a, ha, e₁, e₂⟩ := h
  exact of_inverse (e.mem_cells hm) ha ((e.mul_right ha).symm.trans e₁)
    ((FoamEq.mul_left ha e).symm.trans e₂)

/-- A foam between further webs is invertible. -/
theorem whisk (u v : List WebStep) (h : IsFoamIso k n o' x y m)
    (ho : wordAct (webAct n) v o = o') (hX : u ++ x ++ v = X) (hY : u ++ y ++ v = Y) :
    IsFoamIso k n o X Y (PresentedBicategory.whisk k u v m) := by
  obtain ⟨hm, a, ha, e₁, e₂⟩ := h
  refine of_inverse (whisk_mem u v hm ho hX hY) (whisk_mem u v ha ho hY hX) ?_ ?_
  · simpa using e₁.whisk u v ho hX hX
  · simpa using e₂.whisk u v ho hY hY

end IsFoamIso

section Pieces

variable (L : List ℕ) (u : Vertex) (M : List ℕ) (v : Vertex) (R : List ℕ)

/-- An exchange of two vertices is invertible. -/
theorem isFoamIso_interchange (hu : u.WeakFits n) (hv : v.WeakFits n) :
    IsFoamIso k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (u.word L ++ v.word (L ++ u.input ++ M)) (v.word (L ++ u.output ++ M) ++ u.word L)
      (pieceCell k L (.interchange u (eraseZeros M) v) R) :=
  .of_inverse (pieceCell_interchange_mem L u M v R hu hv).1
    (pieceCell_interchange_mem L u M v R hu hv).2
    (pieceCell_interchange_mul L u M v R hu hv).1 (pieceCell_interchange_mul L u M v R hu hv).2

/-- A reverse exchange of two vertices is invertible. -/
theorem isFoamIso_interchangeInv (hu : u.WeakFits n) (hv : v.WeakFits n) :
    IsFoamIso k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (v.word (L ++ u.output ++ M) ++ u.word L) (u.word L ++ v.word (L ++ u.input ++ M))
      (pieceCell k L (.interchangeInv u (eraseZeros M) v) R) :=
  .of_inverse (pieceCell_interchange_mem L u M v R hu hv).2
    (pieceCell_interchange_mem L u M v R hu hv).1
    (pieceCell_interchange_mul L u M v R hu hv).2 (pieceCell_interchange_mul L u M v R hu hv).1

variable (a b c : ℕ)

/-- A seam crossing of splits is invertible. -/
theorem isFoamIso_assoc (h : a + b + c ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (splitLeft L a b c)
      (splitRight L a b c) (pieceCell k L (.assoc a b c) R) :=
  .of_inverse (pieceCell_assoc_mem L a b c R) (pieceCell_coassoc_mem L a b c R)
    (assoc_mul_coassoc L a b c R h) (coassoc_mul_assoc L a b c R h)

/-- A seam crossing of merges is invertible. -/
theorem isFoamIso_mergeCoassoc (h : a + b + c ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeLeft L a b c)
      (mergeRight L a b c) (mergeCoassoc k L a b c R) :=
  .of_inverse (mergeCoassoc_mem L a b c R h) (mergeAssoc_mem L a b c R h)
    (mergeCoassoc_mul_mergeAssoc L a b c R h) (mergeAssoc_mul_mergeCoassoc L a b c R h)

end Pieces

variable {o₁ o₁' o₂ o₂' : Option (List ℕ)} {S₁ S₂ M₁ M₂ g h : List WebStep}
  {η₁ η₂ ε₁ ε₂ α : FoamCell k}

/-- A square whose mate is invertible has an invertible sideways composite. -/
theorem IsSquareMate.isFoamIso_untranspose (hs : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁) (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂)
    (hg : wordAct (webAct n) g o₁ = o₂) (hh : wordAct (webAct n) h o₁' = o₂')
    (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hm : IsFoamIso k n o₁' (g ++ M₁) (M₂ ++ h) m) :
    IsFoamIso k n o₁' (g ++ M₁) (M₂ ++ h)
      (PresentedBicategory.whisk k [] (g ++ M₁) η₂ * PresentedBicategory.whisk k M₂ M₁ α *
        PresentedBicategory.whisk k (M₂ ++ h) [] ε₁) := by
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ := wordAct_append_of_eq hS₁.act_right hg
  refine hm.congr (hs.unique (isSquareMate_untranspose hS₁ hS₂ hg hα) hS₂ hgM hh hm.mem ?_)
  refine mul_mem_cells (y := M₂ ++ (h ++ S₁) ++ M₁) (mul_mem_cells (y := M₂ ++ (S₂ ++ g) ++ M₁)
    (whisk_mem _ _ hS₂.unit_mem hgM (by simp) (by simp))
    (whisk_mem _ _ hα hS₁.act_right rfl rfl))
    (whisk_mem _ _ hS₁.counit_mem rfl (by simp) (by simp))

end FoamCat
