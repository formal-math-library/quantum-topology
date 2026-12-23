/-
The coordinate algebras of the Frobenius kernels of the general linear group.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate
import Canon.Published3.AlgebraicGroup.GLFrobeniusKernel

/-!
# The Frobenius kernels of the general linear group

The proofs present the coordinate algebra of a Frobenius kernel of the general linear group by the
entries of `g - 1` for the generic matrix `g`.  The official algebra has the entries of `g` as its
generators.  The two are isomorphic as bialgebras, hence as Hopf algebras.

## Main results

* `Published3.Links.FrobeniusKernel.coordinateEquiv`: the isomorphism.
* `Published3.Links.FrobeniusKernel.coordinateEquiv_entry`: it keeps the generic matrix.
-/

noncomputable section

open scoped TensorProduct

namespace Published3.Links.FrobeniusKernel

open GarsideBaxter.FiniteGeneration.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : Type) [DecidableEq n] (p r : ℕ) [CharP k p] [Fact p.Prime]

/-- The map of algebras from the official coordinate algebra that keeps the generic matrix. -/
def toCoordinate : GLFrobeniusKernel k n p r →ₐ[k] Coordinate k n p r :=
  GLFrobeniusKernel.lift (Coordinate.entry k n p r) Coordinate.map_entry_pow

/-- The map of algebras to the official coordinate algebra that keeps the generic matrix. -/
def ofCoordinate : Coordinate k n p r →ₐ[k] GLFrobeniusKernel k n p r :=
  Coordinate.lift (GLFrobeniusKernel.entry k n p r) GLFrobeniusKernel.entry_map

/-- The first map keeps the generic matrix. -/
theorem toCoordinate_entry (i j : n) :
    toCoordinate k n p r (GLFrobeniusKernel.entry k n p r i j) = Coordinate.entry k n p r i j :=
  GLFrobeniusKernel.lift_entry (Coordinate.entry k n p r) Coordinate.map_entry_pow i j

/-- The second map keeps the generic matrix. -/
theorem ofCoordinate_entry (i j : n) :
    ofCoordinate k n p r (Coordinate.entry k n p r i j) = GLFrobeniusKernel.entry k n p r i j :=
  Coordinate.lift_entry (GLFrobeniusKernel.entry k n p r) GLFrobeniusKernel.entry_map i j

variable [Fintype n]

/-- The coproduct of an entry of the official generic matrix. -/
theorem comul_entry (i j : n) :
    Bialgebra.comulAlgHom k _ (GLFrobeniusKernel.entry k n p r i j) =
      ∑ l, GLFrobeniusKernel.entry k n p r i l ⊗ₜ[k] GLFrobeniusKernel.entry k n p r l j :=
  (GLFrobeniusKernel.lift_entry _ (GLFrobeniusKernel.map_mul_map _ _) i j).trans <| by
    simp [Matrix.mul_apply]

/-- The counit of an entry of the official generic matrix. -/
theorem counit_entry (i j : n) :
    Bialgebra.counitAlgHom k _ (GLFrobeniusKernel.entry k n p r i j) = (1 : Matrix n n k) i j :=
  GLFrobeniusKernel.lift_entry 1 (Matrix.map_one _ (map_zero _) (map_one _)) i j

/-- **Frobenius kernels.**  The coordinate algebra in the entries of `g - 1` is the official one, as
a bialgebra. -/
def coordinateEquiv : GLFrobeniusKernel k n p r ≃ₐc[k] Coordinate k n p r :=
  .ofAlgEquiv
    (.ofAlgHom (toCoordinate k n p r) (ofCoordinate k n p r)
      (Coordinate.algHom_ext fun i j =>
        (congrArg _ (ofCoordinate_entry k n p r i j)).trans (toCoordinate_entry k n p r i j))
      (GLFrobeniusKernel.algHom_ext fun i j =>
        (congrArg _ (toCoordinate_entry k n p r i j)).trans (ofCoordinate_entry k n p r i j)))
    (GLFrobeniusKernel.algHom_ext fun i j =>
      ((congrArg _ (toCoordinate_entry k n p r i j)).trans (Coordinate.counit_entry i j)).trans
        (counit_entry k n p r i j).symm)
    (GLFrobeniusKernel.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, comul_entry, map_sum]
      refine Eq.trans ?_ ((congrArg (Bialgebra.comulAlgHom k _)
        (toCoordinate_entry k n p r i j)).trans (Coordinate.comul_entry i j)).symm
      exact Finset.sum_congr rfl fun l _ => (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[k] ·) (toCoordinate_entry k n p r i l) (toCoordinate_entry k n p r l j)))

/-- The isomorphism keeps the generic matrix. -/
theorem coordinateEquiv_entry (i j : n) :
    coordinateEquiv k n p r (GLFrobeniusKernel.entry k n p r i j) = Coordinate.entry k n p r i j :=
  toCoordinate_entry k n p r i j

end Published3.Links.FrobeniusKernel

end
