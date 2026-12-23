/-
Closed cells of a functor out of Segal's category in its resolution: path components, strict
maps, and the iterated bar construction of a commutative monoid.
-/
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.ClosedCellsSource

/-!
# Closed cells in the resolution

The map from a functor `A` out of Segal's category with Kan levels to its resolution induces a
bijection on the path components of the closed cells, and the strict model of the homotopy
coherent map given by a natural transformation `a` acts on closed cells as `a` followed by
that map. For the `k`-fold bar constructions of commutative monoids and the map induced by a
homomorphism `φ`, the strict model therefore sends the closed cell of scalar `x` into the
component of the closed cell of scalar `φ x`, and into no other.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- For a functor `A` out of Segal's category with Kan levels, the map to the resolution of
`A` induces a bijection on the path components of every level of the closed cells. -/
theorem symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective
      (SSet.mapπ₀ ((closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app K)) :=
  (isWeakEquivalence_closedCellsMap_app k (symmMonoidalFun.resolutionUnit A) kA
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
    (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M)
    K).bijective_mapπ₀

/-- The strict model of the homotopy coherent map given by a natural transformation `a` acts
on closed cells as `a` followed by the map to the resolution. -/
theorem symmMonoidalFun.closedCellsMap_strictify_ofNatTrans (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (a : F ⟶ A) :
    closedCellsMap k (symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a)) =
      closedCellsMap k a ≫ closedCellsMap k (symmMonoidalFun.resolutionUnit A) := by
  rw [symmMonoidalFun.strictify_ofNatTrans, closedCellsMap_comp]

namespace barGamma

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The levels of the `Γ`-object of the bar construction are Kan complexes. -/
theorem kanComplex_obj_obj (M : Type u) [AddCommMonoid M] (m : SegalGamma)
    (K : (Fin k → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((barGamma k).obj (AddCommMonCat.of M)).obj m).obj K) :=
  discrete_kanComplex _

/-- The strict model of the map of `k`-fold bar constructions induced by a homomorphism `φ`
of commutative monoids sends a closed cell `c` into the path component of the image of a
closed cell `ω` if and only if the scalar of `ω` is the image under `φ` of the scalar of
`c`. -/
theorem π₀_mk_closedCellsMap_strictify_eq_iff (φ : M →+ N)
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj) :
    SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))))) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)))) ω) ↔
      closedScalar k N ω = φ (closedScalar k M c) := by
  have hb := symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k (n := 0)
    ((barGamma (0 + k)).obj (AddCommMonCat.of N)) (kanComplex_obj_obj (0 + k) N)
    (op (zeroIndex 0))
  have e : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))))) c) =
      SSet.mapπ₀ ((closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)))).app (op (zeroIndex 0)))
        (SSet.π₀.mk (objMap (closedCellsMap k
          ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))) c)) := by
    rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans, SSet.mapπ₀_mk]
    rfl
  have e' : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)))) ω) =
      SSet.mapπ₀ ((closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)))).app (op (zeroIndex 0)))
        (SSet.π₀.mk ω) :=
    (SSet.mapπ₀_mk _ _).symm
  rw [e, e', hb.1.eq_iff, π₀_mk_closedCells_eq_iff, closedScalar_closedCellsMap]
  exact eq_comm

end barGamma

end HigherCat
