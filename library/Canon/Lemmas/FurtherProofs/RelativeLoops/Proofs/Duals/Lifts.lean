/-
Cells over two labels of a staircase.
-/
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Components
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Invertible

/-!
# Cells over two labels of a staircase

The unit and the counit of the fold of a staircase come from cells over two labels, because one of
the three components does not move along their edges.

## Main statements

* `FurtherProofs.RelativeLoops.exists_lift_counit`
* `FurtherProofs.RelativeLoops.exists_lift_unit`
* `FurtherProofs.RelativeLoops.exists_components`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram FusionFieldTheory.SegalSnake

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m)) (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
  (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a)
  {f y : levelPoint (W.obj (1 : ℕ)) 1} {Z : levelPoint (W.obj (3 : ℕ)) 3}

include hP hinv in
/-- A cell between edges of the fold of a staircase comes from a cell over two labels, when a
component does not leave a vertex along these edges. -/
private theorem exists_lift {x : Fin 3 → levelPoint (W.obj (1 : ℕ)) 1} (hZ : IsStaircase hW Z x)
    {g : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ)} (hg : g ≫ gammaFold = foldThree) {β : Fin 2}
    {q : Fin 3} (hq : g ≫ SegalGamma.segalMorphism 2 β = SegalGamma.segalMorphism 3 q)
    {i j i' j' : Fin 4} (v : Fin 2) (h : edgeStep i j q = vertexMap v)
    (h' : edgeStep i' j' q = vertexMap v)
    (ε : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldThree) Z) i j)
      (edgeOf _ (mapPoint (W.map foldThree) Z) i' j')) :
    ∃ ε' : (hW (2 : ℕ)).Cell (edgeOf _ (mapPoint (W.map g) Z) i j)
        (edgeOf _ (mapPoint (W.map g) Z) i' j'),
      HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map gammaFold) ε') =
          HoPoint.arrow ε ∧
        IsIso ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 β)) ε') := by
  let C := simplexDiagram hW 1
  obtain ⟨φ⟩ := hZ.nonempty_iso_image q h (edgeOf_mapPoint hq Z i j)
  obtain ⟨φ'⟩ := hZ.nonempty_iso_image q h' (edgeOf_mapPoint hq Z i' j')
  obtain ⟨m, hm⟩ := HoPoint.exists_arrow_eq (hZ := (hW (1 : ℕ)).segal 1) (HoPoint.arrow ε)
    (p := (gammaPr C gammaFold).obj ⟨edgeOf _ (mapPoint (W.map g) Z) i j⟩)
    (q := (gammaPr C gammaFold).obj ⟨edgeOf _ (mapPoint (W.map g) Z) i' j'⟩)
    (edgeOf_mapPoint hg Z i j) (edgeOf_mapPoint hg Z i' j')
  obtain ⟨F, ⟨h₁, h₂⟩, -⟩ := existsUnique_map_of_hasInverse (hP 1) β (φ ≪≫ φ'.symm)
    (hZ.hasInverse_edge hP hinv v h (edgeOf_mapPoint hq Z i j)) m
  have hF (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map s) F) =
        HoPoint.arrow ((gammaPr C s).map F) :=
    (hW (2 : ℕ)).arrow_mapEdge (hW (1 : ℕ)) (W.map s) F
  have hφ := (HoPoint.isIso_iff (φ ≪≫ φ'.symm).hom).1 inferInstance
  exact ⟨F, (hF gammaFold).trans ((congrArg HoPoint.arrow h₂).trans hm), (HoPoint.isIso_iff _).2
    (((hF _).trans (congrArg HoPoint.arrow h₁)).symm ▸ hφ)⟩

variable (hZ : IsStaircase hW Z ![f, y, f])
include hP hinv hZ

/-- The counit of the fold of a staircase comes from a cell over two labels: the third component of
the staircase does not move before the last step. -/
theorem exists_lift_counit
    (ε : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldThree) Z) 0 2)
      (edgeOf _ (mapPoint (W.map foldThree) Z) 2 2)) :
    ∃ ε' : (hW (2 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldHeadMap) Z) 0 2)
        (edgeOf _ (mapPoint (W.map foldHeadMap) Z) 2 2),
      HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map gammaFold) ε') =
          HoPoint.arrow ε ∧
        IsIso ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 1)) ε') :=
  exists_lift hW hP hinv hZ (SegalGamma.hom_ext (by decide)) (q := 2)
    (SegalGamma.hom_ext (by decide)) 0 (by decide) (by decide) ε

/-- The unit of the fold of a staircase comes from a cell over two labels: the first component of
the staircase does not move after the first step. -/
theorem exists_lift_unit
    (η : (hW (1 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldThree) Z) 1 1)
      (edgeOf _ (mapPoint (W.map foldThree) Z) 1 3)) :
    ∃ η' : (hW (2 : ℕ)).Cell (edgeOf _ (mapPoint (W.map foldLastMap) Z) 1 1)
        (edgeOf _ (mapPoint (W.map foldLastMap) Z) 1 3),
      HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map gammaFold) η') =
          HoPoint.arrow η ∧
        IsIso ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ)) (W.map (SegalGamma.segalMorphism 2 0)) η') :=
  exists_lift hW hP hinv hZ (SegalGamma.hom_ext (by decide)) (q := 0)
    (SegalGamma.hom_ext (by decide)) 1 (by decide) (by decide) η

omit hinv in
/-- The components of a staircase before the last step. -/
theorem exists_components (hy : HasInverseEnds hW (hP 0) f y) :
    Nonempty ((⟨f⟩ : gammaLevel (simplexDiagram hW 1) 1) ≅
      (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 0)).obj (headEdge hW Z)) ∧
    Nonempty ((⟨y⟩ : gammaLevel (simplexDiagram hW 1) 1) ≅
      (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 2 1)).obj (headEdge hW Z)) ∧
    Nonempty ((hP 1).unitObj ≅ headVertex hW Z) := by
  let C := simplexDiagram hW 1
  have h₀ : headPairMap ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 :=
    SegalGamma.hom_ext (by decide)
  have h₁ : headPairMap ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 1 :=
    SegalGamma.hom_ext (by decide)
  have hid (z : levelPoint (W.obj (1 : ℕ)) 1) : levelMap (𝟙 ⦋1⦌) z = z := by simp [levelMap]
  obtain ⟨a⟩ := hZ.nonempty_iso_image 0 (ψ := 𝟙 _) (by decide) (edgeOf_mapPoint h₀ Z 0 2)
  obtain ⟨b⟩ := hZ.nonempty_iso_image 1 (ψ := 𝟙 _) (by decide) (edgeOf_mapPoint h₁ Z 0 2)
  obtain ⟨c⟩ := hZ.nonempty_iso_image 0 (ψ := vertexMap 1) (by decide) (edgeOf_mapPoint h₀ Z 2 2)
  obtain ⟨d⟩ := hZ.nonempty_iso_image 1 (ψ := vertexMap 1) (by decide) (edgeOf_mapPoint h₁ Z 2 2)
  rw [hid] at a b
  refine ⟨⟨a.symm⟩, ⟨b.symm⟩, ?_⟩
  let σ := simplexMap hW (SimplexCategory.σ (0 : Fin 1))
  have hend (z : levelPoint (W.obj (1 : ℕ)) 1) :
      (⟨levelMap (vertexMap 1) z⟩ : gammaLevel C 1) = (levelFunctor σ 1).obj ⟨endOf z⟩ :=
    congrArg HoPoint.mk (IsPinned.levelMap_levelMap (by decide) z).symm
  obtain ⟨-, ⟨t⟩⟩ := hy
  let X : gammaLevel C 2 := ⟨edgeOf _ (mapPoint (W.map headPairMap) Z) 2 2⟩
  have hX : headVertex hW Z = (gammaPr C gammaFold).obj X := by
    refine congrArg HoPoint.mk ?_
    rw [mapPoint_mapPoint (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))]
    exact edgeOf_mapPoint (SegalGamma.hom_ext (by decide)) Z 2 2
  rw [hX]
  exact ⟨unitMapIso σ (hP 0) (hP 1) ≪≫ (levelFunctor σ 1).mapIso t.symm ≪≫
    (tensorMapIso σ (hP 0) (hP 1) _ _).symm ≪≫
    (hP 1).tensorFunctor.mapIso (Iso.prod (eqToIso (hend f).symm ≪≫ c.symm)
      (eqToIso (hend y).symm ≪≫ d.symm)) ≪≫ (hP 1).pairIso.app X⟩

end FurtherProofs.RelativeLoops
