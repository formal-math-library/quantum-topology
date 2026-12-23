import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.SpacesStrictPullback
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.CofreeCochains
import Mathlib.Algebra.Field.ZMod

/-!
# Loop squares of Eilenberg–MacLane spaces

The `n`-cocycles times the contractible space of all cochains are a space `K(A, n)`.  It is the
fibre product over `K(A, n + 1)` of two contractible spaces mapped by a Kan fibration, so it is the
upper left corner of a pullback square of spaces with terminal corners at `(1, 0)` and `(0, 1)`
and `K(A, n + 1)` at `(1, 1)`.  For `A` with two elements the space `K(A, 0)` retracts onto two
points, so it is not terminal.

## Main results

* `InfinityCat.EilenbergMacLaneSquares.exists_loopSquare`.
* `InfinityCat.EilenbergMacLaneSquares.nonempty_edge_point_stage`.
* `InfinityCat.EilenbergMacLaneSquares.not_isHomTerminal_stage_zero`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen SSet.cofreeCochains

noncomputable section

namespace InfinityCat.EilenbergMacLaneSquares

variable (A : Type w) [AddCommGroup A]

/-- The `n`-cocycles times all cochains. -/
def stage (n : ℕ) : Kan.{w} :=
  ⟨cocycleSpace A n ⊗ allDegrees A,
    have := cocycleSpace.kanComplex A n
    have := kanComplex (A := A) (deg := (Prod.fst : ℕ × ℕ → ℕ))
    HigherCat.kanComplex_tensor (cocycleSpace A n) (allDegrees A)⟩

/-- All cochains. -/
def total : Kan.{w} := ⟨allDegrees A, kanComplex⟩

/-- The space of all cochains is terminal. -/
theorem isHomTerminal_total :
    IsHomTerminal infinityCategoryOfSpaces.{w} (CoherentNerve.vertexOf (total A)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  refine (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_contractible ?_)
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_toUnit (A := A) (deg := (Prod.fst : ℕ × ℕ → ℕ))
  exact ⟨cofreeCochains.lift fun _ => 0,
    ⟨{ h := H
       h₀ := h₀
       h₁ := h₁
       rel := by ext n ⟨⟨y, hy⟩, t⟩; exact hy.elim }⟩,
    ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm
      (toUnit_unique _ _))⟩⟩

/-- **The loop square of the stage `n + 1`.** -/
theorem exists_loopSquare (n : ℕ) :
    ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 0 1)) ∧
        s.app _ (unitSquareVertex 0 0) = CoherentNerve.vertexOf (stage A n) ∧
        s.app _ (unitSquareVertex 1 1) = CoherentNerve.vertexOf (stage A (n + 1)) := by
  let p : total A ⟶ stage A (n + 1) := ObjectProperty.homMk (nextStage A n)
  have : Fibration p.hom := fibration_nextStage
  obtain ⟨s, hs, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPullbackSquare_spaces p p
    (X := stage A n) (ObjectProperty.homMk (addCocycle A n)) (ObjectProperty.homMk (snd _ _))
    isPullback_nextStage
  exact ⟨s, hs, h₁₀.symm ▸ isHomTerminal_total A, h₀₁.symm ▸ isHomTerminal_total A, h₀₀, h₁₁⟩

/-- The edge of spaces of a map of Kan complexes. -/
def mapEdge {K L : Kan.{w}} (f : K ⟶ L) :
    Edge (X := kanComplexNerve.{w}) (CoherentNerve.vertexOf K)
      (CoherentNerve.vertexOf L) :=
  ((nerve.edgeMk f).map (CoherentNerve.ofNerve Kan.{w})).ofEq
    (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)

/-- Every stage has the zero as a point. -/
theorem nonempty_edge_point_stage (n : ℕ) :
    Nonempty (Edge (X := kanComplexNerve.{w}) kanComplexNerve.point.{w}
      (CoherentNerve.vertexOf (stage A n))) :=
  ⟨(mapEdge (K := kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩) (ObjectProperty.homMk
    (CartesianMonoidalCategory.lift (cocycleSpace.lift 0 coboundary_zero)
      (cofreeCochains.lift fun _ => 0)))).ofEq (SpacesPoint.vertex_ext _ _ rfl) rfl⟩

/-- The stage `0` of a group with two elements is not terminal. -/
theorem not_isHomTerminal_stage_zero :
    ¬ IsHomTerminal infinityCategoryOfSpaces.{w}
      (CoherentNerve.vertexOf (stage (ULift.{w} (ZMod 2)) 0)) := by
  intro (ht : IsHomTerminal kanComplexNerve.{w} _)
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  let B := ULift.{w} (ZMod 2)
  let K : Kan.{w} := DerivedGeometry.discreteKanComplex.obj B
  let s : K ⟶ stage B 0 := ObjectProperty.homMk
    (CartesianMonoidalCategory.lift (cocycleSpace.ofConst B) (cofreeCochains.lift fun _ => 0))
  let r : stage B 0 ⟶ K := ObjectProperty.homMk (fst _ _ ≫ cocycleSpace.toConst B)
  have hsr : s ≫ r = 𝟙 K := ObjectProperty.hom_ext _ ((lift_fst_assoc _ _ _).trans
    (cocycleSpace.zeroIso B).inv_hom_id)
  have hv : CoherentNerve.vertexOf K = SpacesPoint.twoPoints.{w} := SpacesPoint.vertex_ext _ _ rfl
  let S := (mapEdge s).ofEq hv rfl
  let R := (mapEdge r).ofEq rfl hv
  have hc : Truncated.HomotopyCategory.homMk S.toTruncated ≫
      Truncated.HomotopyCategory.homMk R.toTruncated =
        Truncated.HomotopyCategory.homMk (Edge.id SpacesPoint.twoPoints.{w}).toTruncated := by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff s r (𝟙 K)).2 hsr
    rw [nerve.edgeMk_id] at c
    have c' := c.map (CoherentNerve.ofNerve Kan.{w})
    refine Truncated.HomotopyCategory.homMk_comp_homMk
      ((c'.ofEq (f₀₁ := S) (f₁₂ := R) (f₀₂ := Edge.id _) rfl rfl ?_).toTruncated)
    exact (congrArg Edge.edge (Edge.map_id _ _)).trans
      (congrArg (kanComplexNerve.{w}.σ 0) (SpacesPoint.vertex_ext _ _ rfl))
  obtain ⟨e₀, e₁, he⟩ := SpacesPoint.exists_edges_ne.{w}
  refine he.false (Classical.choice ((TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2 ?_))
  let S' := Truncated.HomotopyCategory.homMk S.toTruncated
  let p₀ := Truncated.HomotopyCategory.homMk e₀.toTruncated
  let p₁ := Truncated.HomotopyCategory.homMk e₁.toTruncated
  obtain ⟨c₀, hc₀⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{w}) (p₀ ≫ S')
  obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{w}) (p₁ ≫ S')
  obtain ⟨τ⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 ht).nonempty_compStruct c₀ (Edge.id _) c₁
  have e := (TwoCells.nonempty_compStruct_iff c₀ (Edge.id _) c₁).1 ⟨τ⟩
  rw [Edge.toTruncated_id] at e
  have e' := (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans e)
  exact (congrArg (_ ≫ ·) hc.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hc₀.symm.trans (e'.trans hc₁))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hc.trans (Truncated.HomotopyCategory.homMk_id _))).trans
        (Category.comp_id _)))))

end InfinityCat.EilenbergMacLaneSquares

end
