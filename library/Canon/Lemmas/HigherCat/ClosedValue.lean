/-
The value of a homotopy coherent symmetric monoidal functor on a closed cell, when the closed
cells form a space.
-/
import Canon.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.ClosedCellsResolution

/-!
# Values on closed cells that form a space

For functors from Segal's category `Γ` to k-uple simplicial spaces the closed cells of
dimension `k` form a space, and `HigherCat.symmMonoidalFun.IsClosedValue` compares path
components. This file proves that the value of a homotopy coherent map at a closed cell
exists and is unique up to path components when the levels of the target are Kan complexes,
and that the relation depends only on the path components of the two closed cells; and the
same for `HigherCat.symmMonoidalFun.IsLoopValue`, the value as a loop at the image of an
object of the unit part.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

namespace symmMonoidalFun

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
  (Z : (symmMonoidalFun F A).Obj)

/-- When the closed cells form a space, the closed cell `ω` is the value of `Z` at the closed
cell `c` exactly when the image of `c` under the strict model of `Z` and the image of `ω`
under the map to the resolution lie in one path component. -/
theorem isClosedValue_iff (c : (closedCells k F).Obj) (ω : (closedCells k A).Obj) :
    IsClosedValue k Z c ω ↔
      SSet.π₀.mk (objMap (closedCellsMap k (strictify Z)) c) =
        SSet.π₀.mk (objMap (closedCellsMap k (resolutionUnit A)) ω) :=
  Iff.rfl

variable {Z}

/-- The value at a closed cell is unique up to path components when the levels of the target
are Kan complexes. -/
theorem IsClosedValue.π₀_mk_eq (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    {c : (closedCells k F).Obj} {ω ω' : (closedCells k A).Obj} (h : IsClosedValue k Z c ω)
    (h' : IsClosedValue k Z c ω') : SSet.π₀.mk ω = SSet.π₀.mk ω' :=
  closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq k A kA
    (((isClosedValue_iff Z c ω).1 h).symm.trans ((isClosedValue_iff Z c ω').1 h'))

variable (Z)

/-- Every closed cell has a value when the levels of the target are Kan complexes. -/
theorem exists_isClosedValue (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (c : (closedCells k F).Obj) : ∃ ω : (closedCells k A).Obj, IsClosedValue k Z c ω := by
  obtain ⟨ω, hω⟩ := closedCells.exists_π₀_mk_closedCellsMap_resolutionUnit_eq k A kA
    (objMap (closedCellsMap k (strictify Z)) c)
  exact ⟨ω, (isClosedValue_iff Z c ω).2 hω.symm⟩

/-- Being the value at a closed cell depends only on the path components of the two closed
cells. -/
theorem isClosedValue_congr {c c' : (closedCells k F).Obj} {ω ω' : (closedCells k A).Obj}
    (hc : SSet.π₀.mk c = SSet.π₀.mk c') (hω : SSet.π₀.mk ω = SSet.π₀.mk ω') :
    IsClosedValue k Z c ω ↔ IsClosedValue k Z c' ω' := by
  have h₁ : SSet.π₀.mk (objMap (closedCellsMap k (strictify Z)) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (strictify Z)) c') := by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hc]
  have h₂ : SSet.π₀.mk (objMap (closedCellsMap k (resolutionUnit A)) ω) =
      SSet.π₀.mk (objMap (closedCellsMap k (resolutionUnit A)) ω') := by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hω]
  rw [isClosedValue_iff, isClosedValue_iff, h₁, h₂]

/-- Two closed cells of the target in one path component are both the value at a closed cell
when one of them is. -/
theorem IsClosedValue.of_π₀_mk_eq {c : (closedCells k F).Obj} {ω ω' : (closedCells k A).Obj}
    (h : IsClosedValue k Z c ω) (hω : SSet.π₀.mk ω = SSet.π₀.mk ω') : IsClosedValue k Z c ω' :=
  (isClosedValue_congr Z rfl hω).1 h

/-! ### Values that are loops -/

variable (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
  {e : (A.obj (0 : ℕ)).Obj}

variable {Z p} in
/-- A cell whose value is a loop is closed: it has the faces of the unit cell under it. -/
theorem IsLoopValue.hasUnitFaces
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsLoopValue k Z p e ℓ) : closedCells.HasUnitFaces k F (zeroIndex 0) p :=
  h.1

variable {Z p} in
/-- If a loop is the value at a cell, its closed cell is the value at the closed cell on that
cell. -/
theorem IsLoopValue.isClosedValue
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsLoopValue k Z p e ℓ) (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p) :
    IsClosedValue k Z (closedCells.ofCell k F (zeroIndex 0) p hp)
      (objMap (closedCells.ofLoop k A e) ℓ) :=
  h.2

/-- For a closed cell `p`, one with the faces of the unit cell under it, a loop is the value
at `p` exactly when its closed cell is the value at the closed cell on `p`. -/
theorem isLoopValue_iff (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    IsLoopValue k Z p e ℓ ↔
      IsClosedValue k Z (closedCells.ofCell k F (zeroIndex 0) p hp)
        (objMap (closedCells.ofLoop k A e) ℓ) :=
  ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- No loop is the value at a cell that is not closed, one that does not have the faces of
the unit cell under it. -/
theorem not_isLoopValue_of_not_hasUnitFaces
    (hp : ¬ closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ¬ IsLoopValue k Z p e ℓ :=
  fun h => hp h.1

variable {Z p} in
/-- The loop that is the value at a cell is unique up to path components, for a target with
Kan levels and weakly contractible levels of `A⟨0⟩`. -/
theorem IsLoopValue.π₀_mk_eq (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsLoopValue k Z p e ℓ) (h' : IsLoopValue k Z p e ℓ') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  refine (closedCells.bijective_mapπ₀_ofLoop k A e kA cA (op (zeroIndex 0))).1 ?_
  exact ((SSet.mapπ₀_mk _ _).trans
    (IsClosedValue.π₀_mk_eq kA h.2 h'.2)).trans (SSet.mapπ₀_mk _ _).symm

/-- Being the value at a cell depends only on the path component of the loop. -/
theorem isLoopValue_congr
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ') : IsLoopValue k Z p e ℓ ↔ IsLoopValue k Z p e ℓ' := by
  have h₁ : SSet.π₀.mk (objMap (closedCells.ofLoop k A e) ℓ) =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e) ℓ') := by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hℓ]
  exact exists_congr fun _ => isClosedValue_congr Z rfl h₁

/-- The value at a closed cell exists: let `A` have Kan levels and weakly contractible levels
of `A⟨0⟩`, and let `p` have the faces of the unit cell under it. Then some `k`-fold loop at
the image of `e` is the value of `Z` at `p`. -/
theorem exists_isLoopValue (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (A.obj (0 : ℕ)).Obj) (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p) :
    ∃ ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsLoopValue k Z p e ℓ := by
  obtain ⟨ω, hω⟩ := exists_isClosedValue Z kA (closedCells.ofCell k F (zeroIndex 0) p hp)
  obtain ⟨a, ha⟩ :=
    (closedCells.bijective_mapπ₀_ofLoop k A e kA cA (op (zeroIndex 0))).2 (SSet.π₀.mk ω)
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ℓ, hp, (isClosedValue_congr Z rfl ((SSet.mapπ₀_mk _ _).symm.trans ha)).2 hω⟩

end symmMonoidalFun

end HigherCat
