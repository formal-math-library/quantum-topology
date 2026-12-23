/-
The value of the maps between iterated bar constructions of commutative monoids on closed
cells, as loops.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# Loop values in iterated bar constructions

In the `Γ`-object of the `k`-fold bar construction of a commutative monoid `M` every cell of
the shape `(1, …, 1)` is closed, the closed cells of dimension `k` are the elements of `M`
(`HigherCat.barGamma.closedScalar`), and so are the `k`-fold loops at the unit, up to paths.
A homomorphism `φ` of commutative monoids induces a map of `Γ`-objects, and a loop is its
value at a cell, in the sense of `HigherCat.symmMonoidalFun.IsLoopValue`, exactly when the
scalar of the loop is the image under `φ` of the scalar of the cell.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace barGamma

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- Every element of a commutative monoid `M` is the scalar of the closed cell on a cell of
the shape `(1, …, 1)` of its `k`-fold bar construction. -/
theorem exists_closedScalar_ofCell_eq (M : Type u) [AddCommMonoid M] (x : M) :
    ∃ p : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
        (op (loopIndex k (zeroIndex 0)))) _⦋0⦌,
      closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0) p (hasUnitFaces k M p)) = x := by
  obtain ⟨c, hc⟩ := (closedScalar_bijective k M).2 x
  exact ⟨_, (congrArg (closedScalar k M) (ofCell_toCell k M c)).trans hc⟩

/-- Two `k`-fold loops at the unit of the `k`-fold bar construction of a commutative monoid
lie in one path component if and only if their closed cells have the same scalar. -/
theorem π₀_mk_loop_eq_iff (N : Type u) [AddCommMonoid N]
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj)
    (ℓ ℓ' : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj) :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' ↔
      closedScalar k N (objMap (closedCells.ofLoop k
          ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ) =
        closedScalar k N (objMap (closedCells.ofLoop k
          ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ') := by
  have hb := closedCells.bijective_mapπ₀_ofLoop k (n := 0)
    ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (kanComplex_obj_obj (0 + k) N)
    (fun K => (isSymmetricMonoidal_barGamma (k := 0 + k) N).isWeakEquivalence_toUnit_obj_zero K)
    (op (zeroIndex 0))
  rw [← π₀_mk_closedCells_eq_iff k N, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact hb.1.eq_iff.symm

/-- Every element of a commutative monoid `N` is the scalar of the closed cell of a `k`-fold
loop at the unit of its `k`-fold bar construction. -/
theorem exists_closedScalar_ofLoop_eq (N : Type u) [AddCommMonoid N]
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj) (y : N) :
    ∃ ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
        (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj,
      closedScalar k N (objMap (closedCells.ofLoop k
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ) = y := by
  obtain ⟨ω, hω⟩ := (closedScalar_bijective k N).2 y
  obtain ⟨a, ha⟩ := (closedCells.bijective_mapπ₀_ofLoop k (n := 0)
    ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (kanComplex_obj_obj (0 + k) N)
    (fun K => (isSymmetricMonoidal_barGamma (k := 0 + k) N).isWeakEquivalence_toUnit_obj_zero K)
    (op (zeroIndex 0))).2 (SSet.π₀.mk ω)
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ℓ, ((π₀_mk_closedCells_eq_iff k N _ _).1 ((SSet.mapπ₀_mk _ _).symm.trans ha)).trans hω⟩

/-- The map between `k`-fold bar constructions induced by a homomorphism `φ` of commutative
monoids: a `k`-fold loop at the unit is its value at a cell `p` of the shape `(1, …, 1)` if
and only if the scalar of the loop is the image under `φ` of the scalar of `p`. -/
theorem isLoopValue_iff (φ : M →+ N)
    (p : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))) p e ℓ ↔
      closedScalar k N (objMap (closedCells.ofLoop k
          ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ) =
        φ (closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0) p (hasUnitFaces k M p))) :=
  (symmMonoidalFun.isLoopValue_iff _ p (hasUnitFaces k M p) ℓ).trans
    (π₀_mk_closedCellsMap_strictify_eq_iff k φ _ _)

end barGamma

end HigherCat
