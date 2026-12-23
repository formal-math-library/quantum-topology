/-
The supremum of the two coordinates of a square.
-/
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# The supremum on the square

The map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` that sends a pair of vertices to the greater one is a natural
transformation from the identity of `Δ[1]` to the constant map at the vertex `1`.  Composed with
an edge `e` of a simplicial set it is a transformation from `e` to the constant edge at the
target of `e`, with components `e` and the degenerate edge at the target.

* `InfinityCat.supSquare`: the map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`.
* `InfinityCat.isInvertibleTransformation_supSquare_comp`: the transformation from an invertible
  edge to the constant edge at its target is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The supremum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`: on vertices, `(i, j) ↦ max i j`. -/
noncomputable def supSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (stdSimplex.objEquiv x.1).toOrderHom i ⊔ (stdSimplex.objEquiv x.2).toOrderHom i,
        fun _ _ h => sup_le_sup ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The supremum with the vertex `0` in the second coordinate is the first coordinate. -/
theorem lift_const_zero_supSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ supSquare = f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app (op ⦋d⦌) y) i ⊔ (0 : Fin 2) = (f.app (op ⦋d⦌) y) i
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The supremum with the vertex `1` in the second coordinate is the vertex `1`. -/
theorem lift_const_one_supSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ supSquare =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app _ y) i ⊔ 1 = 1
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The supremum with the vertex `0` in the first coordinate is the second coordinate. -/
theorem lift_zero_const_supSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) f ≫ supSquare = f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (0 : Fin 2) ⊔ (f.app (op ⦋d⦌) y) i = (f.app (op ⦋d⦌) y) i
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The supremum with the vertex `1` in the first coordinate is the vertex `1`. -/
theorem lift_one_const_supSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ supSquare =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change 1 ⊔ (f.app _ y) i = 1
  generalize (f.app _ y) i = a
  revert a
  decide

/-- Over the vertex `0` the supremum is the identity of `Δ[1]`. -/
theorem ι₀_supSquare : ι₀ ≫ supSquare = 𝟙 (Δ[1] : SSet.{u}) :=
  lift_const_zero_supSquare (𝟙 _)

/-- Over the vertex `1` the supremum is the constant map at the vertex `1`. -/
theorem ι₁_supSquare :
    ι₁ ≫ supSquare = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :=
  lift_const_one_supSquare (𝟙 _)

variable {X : SSet.{u}}

/-- The edge of a constant map is the degenerate edge. -/
theorem yonedaEquiv_const_edge (x : X _⦋0⦌) :
    yonedaEquiv (const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x := by
  change X.map _ x = X.map _ x
  have : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
  rw [this]

/-- The transformation from an edge `g` to the constant edge at its target, given by the
supremum on the square, is invertible as soon as the edge is: its components are the edge
itself and the degenerate edge at its target. -/
theorem isInvertibleTransformation_supSquare_comp (g : (Δ[1] : SSet.{u}) ⟶ X)
    (hg : IsInvertibleEdge (Edge.mk' (yonedaEquiv g))) :
    IsInvertibleTransformation (supSquare ≫ g) := by
  intro k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    revert i
    decide
  · have h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ supSquare ≫ g =
        g := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ g) (lift_zero_const_supSquare (𝟙 _))).trans (Category.id_comp g)
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv g))
      (congrArg SSet.yonedaEquiv h0).symm hg
  · have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ supSquare ≫ g =
        const (g.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ g) (lift_one_const_supSquare (𝟙 _))).trans (const_comp _ g)
    exact isInvertibleEdge_of_edge_eq (f := Edge.id (g.app _ (stdSimplex.obj₀Equiv.symm 1)))
      ((yonedaEquiv_const_edge _).symm.trans (congrArg SSet.yonedaEquiv h1).symm)
      (isInvertibleEdge_id _)

end InfinityCat
