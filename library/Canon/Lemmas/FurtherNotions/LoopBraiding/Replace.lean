/-
Comparisons of double loops with given comparisons of endomorphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique
import Canon.Lemmas.FurtherNotions.LoopBraiding.Conjugate
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Replacing the comparisons of endomorphisms

Let `d` exhibit a braided category `B` as the category of endomorphisms of the identity of an object
`x`, and let `c` be comparisons of `B` with these endomorphisms under composition alone.  If the
comparison functors of `d` and `c` are isomorphic, compatibly with the products and the units, then
`c` extends to comparisons of double loops: those of `d`, moved along the isomorphism.

* `FurtherNotions.LoopBraiding.replace`: the extension.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions.LoopBraiding

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

section Cells

variable {G G' : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B} (α : G ≅ G')
  (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))

omit [MonoidalCategory B] in
/-- The isomorphism of the values at a cell of a grid. -/
def cellIso {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) (T : hoCat (gridSpace X x a b)) :
    (cellFunctor X x G f g).obj T ≅ (cellFunctor X x G' f g).obj T :=
  α.app (cellArrow X x f g T)

/-- Composition along `x`, moved along the isomorphism. -/
def horizontalReplace :
    (cellFunctor X x G' (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G' (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G' (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) :=
  NatIso.ofComponents
    (fun T => conjugate (cellIso α (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) T)
      (cellIso α (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) T)
      (cellIso α (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) T) (η.app T))
    fun f => conjugate_naturality α _ _ _ (η.hom.naturality f)

/-- The moved comparison at a triangle and a row of a grid. -/
theorem horizontalIsoAt_replace {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (gridSpace X x a b)) :
    horizontalIsoAt X x G' (horizontalReplace α η) φ g hp hq hr T =
      conjugate (cellIso α p g T) (cellIso α q g T) (cellIso α r g T)
        (horizontalIsoAt X x G η φ g hp hq hr T) :=
  conjugate_transport α (cellArrow_gridMap φ g hp (Category.id_comp g) T)
    (cellArrow_gridMap φ g hq (Category.id_comp g) T)
    (cellArrow_gridMap φ g hr (Category.id_comp g) T)
    (η.app ((hoCat.map (gridMap X x φ g)).obj T))

/-- The comparison of the unit along `x`, moved along the isomorphism. -/
def horizontalUnitReplace (t : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)) :
    (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x G' (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) :=
  t ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ α)

end Cells

variable [BraidedCategory B] (d : GridComparisons X x B)
  (c : EndComparisons (X.homSpace x x) (X.idHom x) B) (α : d.realize ≅ c.realize)
  (ht : ∀ T, c.tensorIso.app T =
    conjugate (α.app (edgeArrow _ _ (SimplexCategory.δ (0 : Fin 3)) |>.obj T))
      (α.app (edgeArrow _ _ (SimplexCategory.δ (2 : Fin 3)) |>.obj T))
      (α.app (edgeArrow _ _ (SimplexCategory.δ (1 : Fin 3)) |>.obj T)) (d.tensorIso.app T))

/-- Comparisons of double loops with the comparisons of endomorphisms replaced by isomorphic
ones. -/
def replace : GridComparisons X x B :=
  LoopUnits.ofInterchange c (horizontalReplace α d.horizontalIso)
    (horizontalUnitReplace α d.horizontalUnitIso)
    (horizontalLeftUnitor_eq := fun T => by
      rw [horizontalIsoAt_replace]
      refine conjugate_leftUnitor _ _ ?_ (d.horizontalLeftUnitor_eq T)
      simp only [cellCompIso, eqToIso.inv]
      exact unit_transport α (cellArrow_gridMap _ _ rfl (Category.id_comp _) T) _)
    (horizontalRightUnitor_eq := fun T => by
      rw [horizontalIsoAt_replace]
      refine conjugate_rightUnitor _ _ ?_ (d.horizontalRightUnitor_eq T)
      simp only [cellCompIso, eqToIso.inv]
      exact unit_transport α (cellArrow_gridMap _ _ rfl (Category.id_comp _) T) _)
    (horizontalAssociator_eq := fun T => by
      simp only [horizontalIsoAt_replace]
      exact conjugate_associator _ _ _ _ _ _ (d.horizontalAssociator_eq T))
    (interchange_eq := fun T => by
      have e := fun W => congrArg Iso.hom (ht W)
      simp only [Iso.app_hom] at e
      simp only [horizontalIsoAt_replace, e]
      exact conjugate_interchange _ _ _ _ _ _ _ _ _ (V := d.tensorIso.app _)
        (V₁ := d.tensorIso.app _) (V₂ := d.tensorIso.app _) (d.interchange_eq T))

end FurtherNotions.LoopBraiding
