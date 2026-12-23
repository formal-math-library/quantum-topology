import Canon.Lemmas.HigherCat.ClosedValueBar

/-!
# The scalar of closed cells of the bar construction under the maps of `Γ`

The closed cells of dimension `k` of the `k`-fold bar construction of a commutative monoid `M`
are the elements of `M`, by their scalar. The scalar of the closed cell on a cell of the shape
`(1, …, 1)` is the value of its box function on the opposite corners of the cube, and a map of
`Γ` acts on the cells by pushing tuples of box functions forward. So the fold map `⟨2⟩ ⟶ ⟨1⟩`,
which induces the monoidal product, adds scalars: the scalar of the product of two cells is the
sum of their scalars.

## Main results

* `HigherCat.barGamma.closedScalar_ofCell`: the scalar of the closed cell on a cell.
* `HigherCat.barGamma.closedScalar_ofCell_congr`: it depends on the cell alone.
* `HigherCat.barGamma.closedScalar_ofCell_map`: the scalar of the closed cell on the image of a
  cell of the value at `⟨m⟩` under a map `⟨m⟩ ⟶ ⟨1⟩`.
* `HigherCat.barGamma.closedScalar_ofCell_map_fold`: the scalar of the image under the fold map
  is the sum of the scalars of the images under the two Segal morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace barGamma

variable (k : ℕ) (M : Type u) [AddCommMonoid M]

/-- The scalar of the closed cell on a cell of the shape `(1, …, 1)` of the `k`-fold bar
construction is the value of its box function on the pair of opposite corners of the cube. -/
theorem closedScalar_ofCell
    (p : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) :
    closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0) p (hasUnitFaces k M p)) =
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
        ((show Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) from p) 0) :=
  congrArg (fun t : Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) =>
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (t 0))
    (closedCells.toCell_ofCell k _ (zeroIndex 0) p (hasUnitFaces k M p))

/-- The scalar of the closed cell on a cell depends on the cell alone. -/
theorem closedScalar_ofCell_congr
    {p p' : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌} (h : p = p') :
    closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0) p (hasUnitFaces k M p)) =
      closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0) p' (hasUnitFaces k M p')) := by
  subst h
  rfl

/-- The scalar of the closed cell on the image of a cell of the value at `⟨m⟩` under a map
`f : ⟨m⟩ ⟶ ⟨1⟩` of `Γ` is the value on the opposite corners of the cube of the tuple of box
functions pushed forward along `f`. -/
theorem closedScalar_ofCell_map {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (c : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj m).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) :
    closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0) (((((barGamma (0 + k)).obj (AddCommMonCat.of M)).map f).app _).app _ c)
        (hasUnitFaces k M _)) =
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
        (gammaPush f.hom.toFun
          (show Fin m → boxSubmonoid M (loopIndex k (zeroIndex 0)) from c) 0) :=
  closedScalar_ofCell k M _

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` adds scalars: the scalar of the closed cell on the image of a cell
of the value at `⟨2⟩` under the fold map is the sum of the scalars of the closed cells on its
images under the two Segal morphisms. -/
theorem closedScalar_ofCell_map_fold
    (c : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (2 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) :
    closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0)
        (((((barGamma (0 + k)).obj (AddCommMonCat.of M)).map SegalGamma.fold).app _).app _ c)
        (hasUnitFaces k M _)) =
      closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0) (((((barGamma (0 + k)).obj (AddCommMonCat.of M)).map
            (SegalGamma.segalMorphism 2 0)).app _).app _ c) (hasUnitFaces k M _)) +
        closedScalar k M (closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0) (((((barGamma (0 + k)).obj (AddCommMonCat.of M)).map
            (SegalGamma.segalMorphism 2 1)).app _).app _ c) (hasUnitFaces k M _)) := by
  have h₀ : ∀ a : Fin 2 → boxSubmonoid M (loopIndex k (zeroIndex 0)),
      gammaPush SegalGamma.fold.hom.toFun a 0 = a 0 + a 1 := fun a => by
    simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]
  have h₁ : ∀ (β : Fin 2) (a : Fin 2 → boxSubmonoid M (loopIndex k (zeroIndex 0))),
      gammaPush (SegalGamma.segalMorphism 2 β).hom.toFun a 0 = a β := fun β a => by
    fin_cases β <;> simp [gammaPush, Fin.sum_univ_two, SegalGamma.segalMorphism]
  rw [closedScalar_ofCell_map, closedScalar_ofCell_map, closedScalar_ofCell_map, h₀, h₁, h₁]
  exact map_add _ _ _

end barGamma

end HigherCat
