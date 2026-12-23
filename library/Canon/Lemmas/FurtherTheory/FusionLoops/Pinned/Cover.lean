import Canon.HigherCat.DualizableObject
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NFold
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.Suspension

/-!
# Squares of Segal spaces that are homotopy pullbacks at every level

* `exists_point_of_cover`: Points of the two sides with images in one path component of the base
  are, up to paths, the images of a point of the corner.
* `isSegalSpace_cells_row`: the rows of the cells of an n-uple Segal space are Segal spaces.
* `isSegalSpace_cells_column`: the columns of the cells of an n-uple Segal space are Segal spaces.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {W A B C : SimplicialObject SSet.{u}} {da : W ⟶ A} {db : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

/-- The comparison of a square with the levelwise homotopy fibre product. -/
theorem hoPullbackFunctor.lift_comp_fst (h : da ≫ f = db ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.fst f g = da :=
  NatTrans.ext (funext fun b =>
    hoPullback.lift_fst (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]))

/-- The comparison of a square with the levelwise homotopy fibre product, on the second side. -/
theorem hoPullbackFunctor.lift_comp_snd (h : da ≫ f = db ≫ g) :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.snd f g = db :=
  NatTrans.ext (funext fun b =>
    hoPullback.lift_snd (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]))

section Cover

variable (hW : ∀ b, SSet.KanComplex (W.obj b)) (hA : ∀ b, SSet.KanComplex (A.obj b))
  (hB : ∀ b, SSet.KanComplex (B.obj b)) (hC : ∀ b, SSet.KanComplex (C.obj b))
  (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))

include h in
/-- A square that is a homotopy pullback at every level commutes. -/
theorem comp_eq_of_cover : da ≫ f = db ≫ g := NatTrans.ext (funext fun b => (h b).w)

include hA hB hC h in
/-- The comparison of a square that is a homotopy pullback at every level is a levelwise weak
equivalence. -/
theorem isWeakEquivalence_lift_of_cover (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.lift (comp_eq_of_cover h)).app b) := by
  have := hA b
  have := hB b
  have := hC b
  exact (h b).isWeakEquivalence_lift

include hA hB hC h in
/-- Points of the two sides with images in one path component of the base are, up to paths, the
images of a point of the corner. -/
theorem exists_point_of_cover (a : (A _⦋0⦌) _⦋0⦌) (b : (B _⦋0⦌) _⦋0⦌)
    (e : SSet.π₀.mk ((f.app (op ⦋0⦌)).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((g.app (op ⦋0⦌)).app (op ⦋0⦌) b)) :
    ∃ s : (W _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk ((da.app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk a ∧
        SSet.π₀.mk ((db.app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk b := by
  have := hC (op ⦋0⦌)
  obtain ⟨P, hP₁, hP₂⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
    (f := f.app (op ⦋0⦌)) (g := g.app (op ⦋0⦌)) a b e
  obtain ⟨c, hc⟩ :=
    (isWeakEquivalence_lift_of_cover hA hB hC h (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk P)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨s, ?_, ?_⟩
  · rw [← hP₁, ← hoPullbackFunctor.lift_comp_fst (comp_eq_of_cover h)]
    exact Bridge.π₀_mk_app_eq ((hoPullbackFunctor.fst f g).app (op ⦋0⦌)) hc
  · rw [← hP₂, ← hoPullbackFunctor.lift_comp_snd (comp_eq_of_cover h)]
    exact Bridge.π₀_mk_app_eq ((hoPullbackFunctor.snd f g).app (op ⦋0⦌)) hc

end Cover

namespace HoPoint

/-- Identifications of the ends do not change the arrow of a morphism. -/
theorem arrow_eqToHom_comp_comp_eqToHom {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (hp : p' = p) (hq : q = q') (v : p ⟶ q) :
    arrow (eqToHom hp ≫ v ≫ eqToHom hq) = arrow v := by
  subst hp hq
  simp

end HoPoint

end HigherCat

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N j : ℕ}

/-- With the first simplex fixed, the index of the cells varies at the place `j` only. -/
theorem sectR_comp_cellIndexFunctor (hj : j < N) (a : SimplexCategory) :
    Prod.sectR a SimplexCategory ⋙ cellIndexFunctor j N =
      sliceFunctor ⟨j, hj⟩ ((cellIndexFunctor j N).obj (a, ⦋0⦌)) := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [sliceFunctor, cellIndexFunctor, Functor.assoc, Functor.pi'_eval, Functor.pi'_eval]
  simp only [Functor.pi'_obj, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- With the second simplex fixed, the index of the cells varies at the place `j - 1` only. -/
theorem sectL_comp_cellIndexFunctor (hj₀ : 0 < j) (hj : j < N) (b : SimplexCategory) :
    Prod.sectL SimplexCategory b ⋙ cellIndexFunctor j N =
      sliceFunctor ⟨j - 1, by omega⟩ ((cellIndexFunctor j N).obj (⦋0⦌, b)) := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [sliceFunctor, cellIndexFunctor, Functor.assoc, Functor.pi'_eval, Functor.pi'_eval]
  simp only [Functor.pi'_obj, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

variable {X : NUpleSimplicialSpace.{u} N}

/-- The rows of the cells of an n-uple Segal space are Segal spaces. -/
theorem IsNUpleSegal.isSegalSpace_cells_row (hX : IsNUpleSegal X) (hj : j < N)
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((X.cells j).obj a) := by
  have h : IsSegalSpace ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor j N).op ⋙ X) := by
    rw [sectR_comp_cellIndexFunctor hj a.unop]
    exact hX _ _
  exact h

/-- The columns of the cells of an n-uple Segal space are Segal spaces. -/
theorem IsNUpleSegal.isSegalSpace_cells_column (hX : IsNUpleSegal X) (hj₀ : 0 < j) (hj : j < N)
    (b : SimplexCategoryᵒᵖ) : IsSegalSpace (X.cells j ⋙ (evaluation _ _).obj b) := by
  have h : IsSegalSpace ((Prod.sectL SimplexCategory b.unop ⋙ cellIndexFunctor j N).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor hj₀ hj b.unop]
    exact hX _ _
  exact h

end HigherCat

end FurtherTheory.FusionLoops
