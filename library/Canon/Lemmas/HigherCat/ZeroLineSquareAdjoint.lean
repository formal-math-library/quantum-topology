import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.ZeroLineSquare

/-!
# Adjoints in the 2-category of the zero space and the line

In the strict 2-category of `Canon.Lemmas.HigherCat.ZeroLineSquare`, with the two objects `1`
and `Z` and truth values as 1-morphisms and 2-morphisms, every 1-morphism has a left adjoint
and a right adjoint: the 1-morphism with the same truth value in the other direction. The unit
and the counit are the largest 2-morphisms with the required ends. For the 1-morphism from `Z`
to `1` the counit goes from an idempotent of `1` that is not the identity to the identity of
`1`; it is not invertible, and it has no adjoint when the 2-category is regarded with identity
3-morphisms only.

## Main definitions

* `HigherCat.zeroSquareNerve.point s`, `HigherCat.zeroSquareNerve.square p`: points of the
  double nerve and their pasting diagrams.
* `HigherCat.zeroSquareNerve.cells p h`: the largest 2-morphisms through given chains of
  1-morphisms.
* `HigherCat.zeroSquareNerve.rowMap a b`: the 2-morphisms between two composites, as a map to
  the nerve of the category of the line and the zero space.

## Main results

* `HigherCat.zeroSquareNerve.adjunctionArrows_alternating`: a chain of four 1-morphisms
  between alternating objects presents an adjunction.
* `HigherCat.zeroSquareNerve.exists_isAdjointPair`: every 1-morphism of the double nerve has a
  left adjoint and a right adjoint.
* `HigherCat.zeroSquareNerve.val_eq_of_isIso`: isomorphic chains of 1-morphisms have the same
  entries.
* `HigherCat.zeroSquareNerve.val_of_isAdjointPair_const`: with identity 3-morphisms only, a
  2-morphism with a right adjoint has a source at least as large as its target.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Adjunction

/-- A point of a level of the double nerve is determined by the entries of its pasting
diagram. -/
theorem zeroSquareNerve.ext_val {i j : ℕ} {c c' : MonoidChain (ZeroLineSquare i j) 1}
    (h : ∀ a b u v, (c.1 0 1).val a b u v = (c'.1 0 1).val a b u v) : c = c' :=
  MonoidChain.ext_one (ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u =>
    funext fun v => h a b u v))

/-- The point of the level `(i, j)` of the double nerve given by a pasting diagram. -/
def zeroSquareNerve.point {i j : ℕ} (s : ZeroLineSquare i j) :
    ((zeroSquareNerve _⦋i⦌) _⦋j⦌) _⦋0⦌ :=
  (MonoidChain.ofList [s] 1 : MonoidChain (ZeroLineSquare i j) 1)

/-- The pasting diagram of a point of the level `(i, j)` of the double nerve. -/
def zeroSquareNerve.square {i j : ℕ} (p : ((zeroSquareNerve _⦋i⦌) _⦋j⦌) _⦋0⦌) :
    ZeroLineSquare i j :=
  (show MonoidChain (ZeroLineSquare i j) 1 from p).1 0 1

/-- The chain of `i` composable 1-morphisms of the double nerve given by a chain of maps. -/
def zeroSquareNerve.chainPoint {i : ℕ} (d : ZeroLineChain i) :
    ((zeroSquareNerve _⦋i⦌) _⦋0⦌) _⦋0⦌ :=
  zeroSquareNerve.point (ZeroLineSquare.ofChain 0 d)

/-- The chain of the largest 2-morphisms through given chains of 1-morphisms with the same
objects. -/
def zeroSquareNerve.cells {i j : ℕ} (p : Fin (j + 1) → ((zeroSquareNerve _⦋i⦌) _⦋0⦌) _⦋0⦌)
    (h : ∀ u a, (ZeroLineSquare.base (zeroSquareNerve.square (p u))).val a a =
      (ZeroLineSquare.base (zeroSquareNerve.square (p 0))).val a a) :
    ((zeroSquareNerve _⦋i⦌) _⦋j⦌) _⦋0⦌ :=
  zeroSquareNerve.point (ZeroLineSquare.ofChains
    (fun u => ZeroLineSquare.base (zeroSquareNerve.square (p u))) h)

/-- The chain of four 1-morphisms whose objects alternate between `x` and `y` presents an
adjunction in the double nerve: the 1-morphism from `y` to `x` with truth value `f` is left
adjoint to the one from `x` to `y` with the same truth value, by the largest 2-morphisms as
unit and counit. -/
theorem zeroSquareNerve.adjunctionArrows_alternating (x y f : Bool) :
    AdjunctionArrows zeroSquareNerve
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 3 3 4)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 3 4)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 2 4)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 2 2)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1 1)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1 3)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 2 3)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 2 2 3)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1 2)
      (triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 2 3 4)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 3 4)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 2)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 2 3)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 2)
      (edgeOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1) := by
  have hT : triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 2 3 4 =
      triangleOf zeroSquareNerve
        (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 0 1 2 := by
    cases x <;> cases y <;> cases f <;> exact zeroSquareNerve.ext_val (by decide)
  rw [hT]
  refine adjunctionArrows_of_edges zeroSquareNerve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (zeroSquareNerve.cells ![triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 3 3 4,
      triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 1 3 4]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    (zeroSquareNerve.cells ![triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 1 2 4,
      triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 1 2 2]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    (zeroSquareNerve.cells ![triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 0 1 1,
      triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 0 1 3]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    (zeroSquareNerve.cells ![triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 0 2 3,
      triangleOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 2 2 3]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    (zeroSquareNerve.cells ![edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 3 4,
      edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 1 4,
      edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 1 2]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    (zeroSquareNerve.cells ![edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 0 1,
      edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 0 3,
      edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint
        (ZeroLineChain.alternating 4 x y f)) 2 3]
      (by intro u a; fin_cases u <;> fin_cases a <;> rfl))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  cases x <;> cases y <;> cases f <;> exact zeroSquareNerve.ext_val (by decide)

/-- The chain of four 1-morphisms whose objects alternate between `x` and `y` presents an
adjunction by a unit and a counit. -/
theorem zeroSquareNerve.unitCounitCell_alternating (x y f : Bool) :
    UnitCounitCell zeroSquareNerve
      (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) :=
  (unitCounitCell_iff_adjunctionArrows _).2 (zeroSquareNerve.adjunctionArrows_alternating x y f)

/-- The second edge of the chain of four alternating 1-morphisms goes from `y` to `x`. -/
theorem zeroSquareNerve.edgeOf_alternating_one_two (x y f : Bool) :
    edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 1 2 =
      zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 y x f) := by
  cases x <;> cases y <;> cases f <;> exact zeroSquareNerve.ext_val (by decide)

/-- The third edge of the chain of four alternating 1-morphisms goes from `x` to `y`. -/
theorem zeroSquareNerve.edgeOf_alternating_two_three (x y f : Bool) :
    edgeOf zeroSquareNerve (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f)) 2 3 =
      zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 x y f) := by
  cases x <;> cases y <;> cases f <;> exact zeroSquareNerve.ext_val (by decide)

/-- The pasting diagram of the point given by a pasting diagram. -/
theorem zeroSquareNerve.square_point {i j : ℕ} (s : ZeroLineSquare i j) :
    zeroSquareNerve.square (zeroSquareNerve.point s) = s :=
  MonoidChain.ofList_one_entry s

/-- Every 1-morphism of the double nerve is given by its two objects and its truth value. -/
theorem zeroSquareNerve.eq_chainPoint_alternating (g : ((zeroSquareNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    g = zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1
      ((zeroSquareNerve.square g).val 0 0 0 0) ((zeroSquareNerve.square g).val 1 1 0 0)
      ((zeroSquareNerve.square g).val 0 1 0 0)) := by
  have h1 := (zeroSquareNerve.square g).and₁ 0 0 1 0 0 (by decide) (by decide)
  have h2 := (zeroSquareNerve.square g).and₁ 0 1 1 0 0 (by decide) (by decide)
  have h3 : ((zeroSquareNerve.square g).val 0 1 0 0 && (zeroSquareNerve.square g).val 0 0 0 0 &&
      (zeroSquareNerve.square g).val 1 1 0 0) = (zeroSquareNerve.square g).val 0 1 0 0 := by
    revert h1 h2
    cases (zeroSquareNerve.square g).val 0 1 0 0 <;>
      cases (zeroSquareNerve.square g).val 0 0 0 0 <;>
      cases (zeroSquareNerve.square g).val 1 1 0 0 <;> decide
  refine zeroSquareNerve.ext_val (c := g) fun a b u v => ?_
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  refine Eq.trans ?_ (congrArg (fun s : ZeroLineSquare 1 0 => s.val a b 0 0)
    (zeroSquareNerve.square_point _)).symm
  fin_cases a <;> fin_cases b
  · rfl
  · exact h3.symm
  · exact ((zeroSquareNerve.square g).symm₁ 1 0 0 0).trans h3.symm
  · rfl

/-- In the double nerve the 1-morphism from `y` to `x` with truth value `f` is left adjoint to
the 1-morphism from `x` to `y` with the same truth value. -/
theorem zeroSquareNerve.isAdjointPair_alternating (x y f : Bool) :
    AdmitsAdjoints.IsAdjointPair zeroSquareNerve
      (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 y x f))
      (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 x y f)) :=
  ⟨zeroSquareNerve.chainPoint (ZeroLineChain.alternating 4 x y f),
    zeroSquareNerve.unitCounitCell_alternating x y f,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl,
      (zeroSquareNerve.edgeOf_alternating_one_two x y f).symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl,
      (zeroSquareNerve.edgeOf_alternating_two_three x y f).symm⟩⟩

/-- Every 1-morphism of the double nerve has a left adjoint and a right adjoint: the 1-morphism
with the same truth value in the other direction. -/
theorem zeroSquareNerve.exists_isAdjointPair (g : ((zeroSquareNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (∃ l, AdmitsAdjoints.IsAdjointPair zeroSquareNerve l g) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair zeroSquareNerve g r := by
  rw [zeroSquareNerve.eq_chainPoint_alternating g]
  exact ⟨⟨_, zeroSquareNerve.isAdjointPair_alternating _ _ _⟩,
    ⟨_, zeroSquareNerve.isAdjointPair_alternating _ _ _⟩⟩

end Adjunction

section Invariants

/-- The 2-morphisms between the composites from the object `a` to the object `b`, as a map from
the row of chains of `i` composable 1-morphisms of the double nerve to the nerve of the category
of the line and the zero space: a chain of 1-morphisms goes to the truth value of its composite
from `a` to `b`. -/
def zeroSquareNerve.rowMap {i : ℕ} (a b : Fin (i + 1)) :
    zeroSquareNerve _⦋i⦌ ⟶ zeroLineNerve _⦋1⦌ :=
  Functor.whiskerRight
    ({ app := fun _ => ↾(MonoidChain.mapHom (ZeroLineSquare.row a b)
        (ZeroLineSquare.row_monotone a b) 1)
       naturality := fun _ _ _ => rfl } : zeroSquareRow 1 i ⟶ zeroLineRow 1) discrete

/-- Chains of 1-morphisms that are isomorphic, by invertible 2-morphisms, have the same
objects and the same composites. -/
theorem zeroSquareNerve.val_eq_of_isIso {i : ℕ} {e : HoArrow (zeroSquareNerve _⦋i⦌)}
    (he : e.IsIso) (a b : Fin (i + 1)) :
    (zeroSquareNerve.square e.src).val a b 0 0 = (zeroSquareNerve.square e.tgt).val a b 0 0 :=
  zeroLineNerve.isLine_eq_of_isIso (he.map (zeroSquareNerve.rowMap a b)) 0 1

/-- When the double nerve is regarded with identity 3-morphisms only, a 2-morphism with a
right adjoint is invertible; in particular its source is `true` when its target is. Here the
2-morphisms are the 1-morphisms of the row of single 1-morphisms of the double nerve, taken
constant in the second direction. -/
theorem zeroSquareNerve.val_of_isAdjointPair_const
    {f g : (((zeroSquareNerve.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair
      (zeroSquareNerve.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ) f g)
    (hf : (zeroSquareNerve.square (i := 1) (j := 1) f).val 0 1 1 1 = true) :
    (zeroSquareNerve.square (i := 1) (j := 1) f).val 0 1 0 0 = true := by
  have hconst : ∀ (S : Type) (u : HoArrow ((Functor.const SimplexCategoryᵒᵖ).obj
      (discrete.obj S))), u.src = u.tgt := by
    rintro S ⟨x, y, c⟩
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges _ p
    exact (e₁.src_eq.symm.trans e₁.tgt_eq).symm.trans (e₂.src_eq.symm.trans e₂.tgt_eq)
  obtain ⟨ω, hω, ⟨e, -, hes, het⟩, -⟩ := h
  obtain ⟨A, B, C, D, T, T', -, -, -, -, -, -, hDs, hDt, -⟩ :=
    (unitCounitCell_iff_adjunctionArrows ω).1 hω
  have hD := hDs.symm.trans ((hconst _ D).trans hDt)
  have he := hes.symm.trans ((hconst _ e).trans het)
  have h02 : (zeroSquareNerve.square (i := 1) (j := 4) ω).val 0 1 0 2 =
      (zeroSquareNerve.square (i := 1) (j := 4) ω).val 0 1 2 2 :=
    congrArg (fun t => (zeroSquareNerve.square (i := 1) (j := 2) t).val 0 1 0 1) hD
  have h0 : (zeroSquareNerve.square (i := 1) (j := 1) f).val 0 1 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 4) ω).val 0 1 1 1 :=
    congrArg (fun t => (zeroSquareNerve.square (i := 1) (j := 1) t).val 0 1 0 0) he
  have h1 : (zeroSquareNerve.square (i := 1) (j := 1) f).val 0 1 1 1 =
      (zeroSquareNerve.square (i := 1) (j := 4) ω).val 0 1 2 2 :=
    congrArg (fun t => (zeroSquareNerve.square (i := 1) (j := 1) t).val 0 1 1 1) he
  have k1 := (zeroSquareNerve.square (i := 1) (j := 4) ω).and₂ 0 1 0 1 2 (by decide) (by decide)
  have k2 := (zeroSquareNerve.square (i := 1) (j := 4) ω).and₂ 0 1 0 1 1 (by decide) (by decide)
  rw [h02, ← h1, hf, Bool.and_eq_true] at k1
  rw [k1.1, Bool.true_and] at k2
  exact h0.trans k2

end Invariants

end HigherCat
