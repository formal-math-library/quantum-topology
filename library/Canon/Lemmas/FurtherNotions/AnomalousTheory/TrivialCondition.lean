/-
The vector spaces of the trivial field theory.
-/
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.FurtherNotions.HoTensorStructure.UnitLoops

/-!
# The trivial field theory

A field theory that is constant at a unit of its target gives the ground field to every closed
3-morphism: its values factor through the closed cells of the point, and a symmetric monoidal
functor sends these to the unit.

* `FurtherNotions.nonempty_valueEndofunctor_unitObj_iso`: the statement.
-/

universe v u

open CategoryTheory Limits MonoidalCategory Opposite HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor BrTensPresentation Checks.StateSpaceProduct
open scoped Simplicial

namespace FurtherNotions

/-- A functor out of the homotopy category of a space with terminal levels is constant. -/
theorem nonempty_iso_const_of_isTerminal {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) {D : Type*} [Category* D] (V : hoCat X ⥤ D)
    (c : hoCat X) : Nonempty (V ≅ (Functor.const _).obj (V.obj c)) := by
  obtain ⟨h₀⟩ := hX (op (zeroIndex (n + 1)))
  have hs := subsingleton_vertices_of_isTerminal h₀
  have hob : ∀ a b : hoCat X, a = b := fun a b => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 a
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 b
    exact congrArg hoCat.mk (Subsingleton.elim (α := X.Obj) x y)
  have hid : ∀ {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y), f = eqToHom (hob _ _) := fun f => by
    refine hoCat.hom_induction (P := fun {x y} f => f = eqToHom (hob _ _)) (fun x => rfl)
      (fun {x y z} f a hf => ?_) f
    subst hf
    obtain rfl : y = z := Subsingleton.elim (α := X.Obj) y z
    obtain ⟨h⟩ := nonempty_isTerminal_homSpace_obj X hX y y (op (zeroIndex n))
    have := subsingleton_vertices_of_isTerminal h
    rw [Subsingleton.elim a (X.idHom y), hoCat.homMk_idHom, Category.comp_id]
  refine ⟨NatIso.ofComponents (fun a => V.mapIso (eqToIso (hob a c))) fun {a b} f => ?_⟩
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 a
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 b
  rw [hid f]
  simp [eqToHom_map]

/-- A symmetric monoidal functor on the closed cells of a target reads the theory that is constant at
a unit as the unit. -/
theorem HoTensorStructure.nonempty_closedCellsValue_unitObj_iso {C D : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [Category* D] {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)}
    {V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ D} {W : D ⥤ C}
    (T : HoTensorStructure (closedCellsGamma d (n := 1) (symmMonoidalFun.resolution A))
      (onClosedCells (V ⋙ W))) (F : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d))
    (c : (A.obj (0 : ℕ)).Obj) :
    Nonempty ((hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1)
      (symmMonoidalFun.unitObj F A c)) ⋙ V) ⋙ W ≅ (Functor.const _).obj (𝟙_ C)) := by
  let α : pointGamma.{v} (1 + d) ⟶ symmMonoidalFun.resolution A :=
    unitTransFrom (pointGamma (1 + d)) A c ≫ symmMonoidalFun.resolutionUnit A
  -- an object of the point that comes from the unit part
  obtain ⟨h₀⟩ := nonempty_isTerminal_relLooping_obj.{v} d (n := 1)
    ((pointGamma.{v} (1 + d)).map (SegalGamma.unitHom (0 : ℕ)))
    (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)
    (op (zeroIndex 1))
  let x := hoCat.mk (X := (closedCellsGamma d (n := 1) (pointGamma.{v} (1 + d))).obj (0 : ℕ))
    (SSet.yonedaEquiv (h₀.from Δ[0]))
  have i₀ := (T.comp (closedCellsGammaMap d (n := 1) α)).unitIso.app x
  obtain ⟨i₁⟩ := nonempty_iso_const_of_isTerminal
    (X := closedCells d (n := 1) (pointGamma.{v} (1 + d)))
    (closedCells.nonempty_isTerminal_pointGamma_obj d)
    (hoCat.map (closedCellsMap d (n := 1) α) ⋙ V ⋙ W)
    ((hoCat.map ((closedCellsGamma d (n := 1) (pointGamma.{v} (1 + d))).map
      (SegalGamma.unitHom (1 : ℕ)))).obj x)
  have e : hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1)
      (symmMonoidalFun.unitObj F A c)) = hoCat.map (closedCellsMap d (n := 1) (toPointGamma F)) ⋙
        hoCat.map (closedCellsMap d (n := 1) α) := by
    rw [← hoCat.map_comp, closedCellsMap_comp]
    exact congrArg hoCat.map (symmMonoidalFun.closedCellsMap_strictify_unitObj d (n := 1) c)
  exact ⟨eqToIso (congrArg (· ⋙ V ⋙ W) e) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ i₁ ≪≫
    NatIso.ofComponents (fun _ => i₀.symm) fun _ => (Category.id_comp _).trans
      (Category.comp_id _).symm⟩

/-- The field theory that is constant at a unit gives the ground field to every closed 3-morphism,
and the identity to every morphism between these. -/
theorem nonempty_valueEndofunctor_unitObj_iso {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : IsStrictAtUnitTwo P e)
    (F : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4) (c : (A.obj (0 : ℕ)).Obj) :
    Nonempty (valueEndofunctor hP (symmMonoidalFun.unitObj F A c) ⋙ evalAtField ≅
      (Functor.const _).obj (ModuleCat.of k k)) := by
  obtain ⟨T⟩ := nonempty_hoTensorStructure_unitLoops hP
  exact T.nonempty_closedCellsValue_unitObj_iso (d := 3) F c

end FurtherNotions
