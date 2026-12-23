import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersInduction
import Canon.Lemmas.InfinityCat.Stable.CoreflectionOfPullback
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Connective covers in a t-structure as coreflections

For a t-structure `(P, Q)` spheres of arrows from `P` to the loops of objects of `Q` fill, so in a
truncation triangle `x' ⟶ x ⟶ x''` the first edge is strongly final among the arrows from `P` to
`x`: the connective part is coreflective (Lurie, *Higher algebra*, Proposition 1.2.1.5).

## Main results

* `InfinityCat.IsTStructure.arrowsFill`: spheres of arrows from `P` to loops of `Q` fill.
* `InfinityCat.IsTStructure.exists_isStronglyFinal_overObjects`: the coreflection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- The source of the right edge of a square, on the collapsed cone. -/
theorem cospanFirst_cospanCollapse_app_zero (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) :
    (cospanFirst (cospanCollapse ≫ z)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      z.app _ (unitSquareVertex 1 0) := by
  rw [cospanFirst, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inl_desc,
    Edge.yonedaEquiv_symm_app_zero]

/-- The source of the lower edge of a square, on the collapsed cone. -/
theorem cospanSecond_cospanCollapse_app_zero (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) :
    (cospanSecond (cospanCollapse ≫ z)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      z.app _ (unitSquareVertex 0 1) := by
  rw [cospanSecond, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inr_desc,
    Edge.yonedaEquiv_symm_app_zero]

/-- The target of the right edge of a square, on the collapsed cone. -/
theorem cospanFirst_cospanCollapse_app_one (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) :
    (cospanFirst (cospanCollapse ≫ z)).app _ (stdSimplex.obj₀Equiv.symm 1) =
      z.app _ (unitSquareVertex 1 1) := by
  rw [cospanFirst, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inl_desc,
    Edge.yonedaEquiv_symm_app_one]

namespace IsTStructure

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)

include h

/-- A loop of an object of `Q` is the apex of a pullback square between zero objects, and is
again a loop of an object of `Q`. -/
theorem exists_loop_cone {y : C _⦋0⦌} (hy : ∃ q ∈ Q, IsSuspension C y q) :
    ∃ (g : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (w : C _⦋0⦌),
      ι₀ ≫ g = SSet.const w ∧ IsFinalCone g w ∧ (∃ q ∈ Q, IsSuspension C w q) ∧
      (cospanFirst g).app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧
      IsStronglyFinal ((cospanFirst g).app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsStronglyFinal ((cospanSecond g).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨q, hq, hyq⟩ := hy
  obtain ⟨o, ho⟩ := h.isStableCategory.exists_zero
  obtain ⟨e⟩ := SSet.IsHomInitial.nonempty_edge ho.1 y
  obtain ⟨x'', y'', f'', g, g'', k, τ₁, τ₂, hy'', hpb⟩ := h.isStableCategory.exists_fiber e
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hiff := NerveSquare.isPullbackSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have h10 : z.app _ (unitSquareVertex 1 0) = o := by
    refine ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans (Eq.trans ?_ e.src_eq)
    refine congrArg (C.δ 1) ?_
    rw [← τ₂.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₀.symm
  have h11 : z.app _ (unitSquareVertex 1 1) = y := by
    refine ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans (Eq.trans ?_ e.tgt_eq)
    refine congrArg (C.δ 0) ?_
    rw [← τ₂.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₀.symm
  have hz01 : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) := hv.symm ▸ hy''
  refine ⟨cospanCollapse ≫ z, z.app _ (unitSquareVertex 0 0), ι₀_cospanCollapse_comp z,
    (isPullbackSquare_iff_isFinalCone z).1 (hiff.2 hpb), ⟨y, h.coconnective_loop hyq hq, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨diagramVertex z, (vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_, ?_, ?_⟩
    · unfold IsCoexactTriangle squareCorner
      rw [homOfVertex_diagramVertex_eq]
      exact ⟨⟨hz01, (h.isStableCategory.pullback_iff_pushout _ _ hz01).1 (hiff.2 hpb)⟩,
        h10.symm ▸ ho⟩
    · rw [squareCorner, homOfVertex_diagramVertex_eq]
    · rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact h11
  · rw [cospanFirst_cospanCollapse_app_one, h11]
  · rw [cospanFirst_cospanCollapse_app_zero, h10, isStronglyFinal_iff_isHomTerminal]
    exact ho.2
  · rw [cospanSecond_cospanCollapse_app_zero, isStronglyFinal_iff_isHomTerminal]
    exact hz01.2

/-- **Spheres of arrows from the connective part to loops of the coconnective part fill.** -/
theorem arrowsFill [Quasicategory C] {v y : C _⦋0⦌} (hv : v ∈ P)
    (hy : ∃ q ∈ Q, IsSuspension C y q) (n : ℕ) : ArrowsFill v y n :=
  arrowsFill_of_loops {w | ∃ q ∈ Q, IsSuspension C w q}
    (fun _ hw a b => by
      obtain ⟨q, hq, hwq⟩ := hw
      exact @Subsingleton.elim _ (h.hom_subsingleton hv hq hwq) _ _)
    (fun _ hw => h.exists_loop_cone hw) n y hy

/-- **The connective part is coreflective**: each object receives an arrow from the connective
part that is strongly final among all of them. -/
theorem exists_isStronglyFinal_overObjects (x : C _⦋0⦌) :
    ∃ t : (overObjects (fullSubcomplex C P).ι x) _⦋0⦌, IsStronglyFinal t := by
  have := h.isStableCategory.quasicategory
  obtain ⟨F, hF, rfl, hP, hQ⟩ := h.exists_triangle x
  rw [squareCorner, ← cospanFirst_cospanCollapse_app_zero (homOfVertex F)]
  refine ⟨_, isStronglyFinal_coreflectionArrow (ι₀_cospanCollapse_comp _) hP
    ((isPullbackSquare_iff_isFinalCone _).1
      ((h.isStableCategory.pullback_iff_pushout _ _ hF.1).2 hF.2)) ?_ fun v hv n =>
        h.arrowsFill hv ?_ n⟩
  · rw [cospanSecond_cospanCollapse_app_zero, isStronglyFinal_iff_isHomTerminal]
    exact hF.1.2
  · rw [cospanFirst_cospanCollapse_app_one]
    exact hQ

end IsTStructure

end InfinityCat
