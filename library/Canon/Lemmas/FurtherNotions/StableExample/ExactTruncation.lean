import Canon.InfinityCat.RightComplete.Completion
import Canon.InfinityCat.RightExact
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersLift
import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# Exact functors and truncation

An exact functor between stable infinity-categories with t-structures is t-exact exactly when it
carries the covers `τ_{≥ n} x → x` to such covers.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `FurtherNotions.StableExample.isTruncationEdge_comp`: t-exact functors carry covers to covers.
* `FurtherNotions.StableExample.isTExact_iff_isTruncationEdge`: the characterisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherNotions.StableExample

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
  {P Q : Set (C _⦋0⦌)} {P' Q' : Set (D _⦋0⦌)}

/-- An exact functor carries zero objects to zero objects. -/
theorem isZeroVertex_app_of_isRightExact (hD : IsStableCategory D) (hF : InfinityCat.IsRightExact F)
    {x : C _⦋0⦌} (hx : IsZeroVertex C x) : IsZeroVertex D (F.app _ x) :=
  isZeroVertex_of_isStronglyInitial hD.exists_zero (isStronglyInitial_app_of_isRightExact
    ((isRightExact_iff_isColimitCocone F).2 fun K _ _ _ h => hF K _ _ h)
    (isStronglyInitial_of_isHomInitial hx.1))

/-- **An exact and t-exact functor carries covers to covers.** -/
theorem isTruncationEdge_comp (hD : IsStableCategory D) (hF : InfinityCat.IsRightExact F)
    (h : IsTExact F P Q P' Q') {k : ℤ} {e : Δ[1] ⟶ C} (he : IsTruncationEdge C P Q k e) :
    IsTruncationEdge D P' Q' k (e ≫ F) := by
  have hpo := hF (Λ[2, 0] : SSet.{u})
  have h₀ := fun x hx => isZeroVertex_app_of_isRightExact (x := x) hD hF hx
  have hs := fun x y (hxy : InfinityCat.IsSuspension C x y) => isSuspension_map hpo h₀ hxy
  obtain ⟨G, ⟨hz, hG⟩, rfl, ⟨x, hx, hx'⟩, y, hy, hy'⟩ := he
  refine ⟨diagramVertex (homOfVertex G ≫ F), ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨⟨h₀ _ hz, isPushoutSquare_comp_of_preserves hpo hG⟩, (Category.assoc _ _ _).symm,
    ⟨_, h.1 _ hx, hx'.map hs⟩, _, h.2 _ hy, hy'.map hs⟩

/-- The map from a zero object to a coconnective one is the cover of its target. -/
theorem isTruncationEdge_of_isZeroVertex {k : ℤ} {x y : C _⦋0⦌} (f : Edge x y)
    (hx : IsZeroVertex C x) (hP : x ∈ connectiveFrom C P (-k))
    (hQ : y ∈ coconnectiveUpTo C Q (-(k + 1))) :
    IsTruncationEdge C P Q k (yonedaEquiv.symm f.edge) := by
  have h := (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst (yonedaEquiv.symm f.edge))
  obtain ⟨h₀, h₁⟩ := yonedaEquiv_symm_edge_app f
  refine ⟨diagramVertex (fst (Δ[1] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm f.edge), ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨⟨h₀.symm ▸ hx, h⟩, lift_fst_assoc _ _ _, h₀.symm ▸ hP, h₁.symm ▸ hQ⟩

/-- A connective object is its own cover. -/
theorem isTruncationEdge_const {k : ℤ} {x y : C _⦋0⦌} (f : Edge x y) (hy : IsZeroVertex C y)
    (hP : x ∈ connectiveFrom C P (-k)) (hQ : y ∈ coconnectiveUpTo C Q (-(k + 1))) :
    IsTruncationEdge C P Q k (SSet.const x) := by
  have h := (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd (yonedaEquiv.symm f.edge))
  obtain ⟨h₀, h₁⟩ := yonedaEquiv_symm_edge_app f
  refine ⟨diagramVertex (snd (Δ[1] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm f.edge), ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  refine ⟨⟨h₁.symm ▸ hy, h⟩, ?_, h₀.symm ▸ hP, h₁.symm ▸ hQ⟩
  rw [lift_snd_assoc, const_comp, h₀]

omit [Quasicategory D] in
/-- The start of the upper edge of a square, and the edge itself. -/
private theorem upperEdge_app {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} {e : Δ[1] ⟶ D}
    (h : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s = e) :
    s.app _ (unitSquareVertex 0 0) = e.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      s.app _ (unitSquareEdge 0 0 1 0).edge = e.app _ (stdSimplex.edge 1 0 1 (by decide)) := by
  subst h
  exact ⟨congrArg (s.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)),
    congrArg (s.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))⟩

/-- **An exact functor is t-exact exactly when it carries covers to covers.** -/
theorem isTExact_iff_isTruncationEdge (hC : IsTStructure C P Q) (hD : IsTStructure D P' Q')
    (hF : InfinityCat.IsRightExact F) :
    IsTExact F P Q P' Q' ↔ ∀ (k : ℤ) (e : Δ[1] ⟶ C),
      IsTruncationEdge C P Q k e → IsTruncationEdge D P' Q' k (e ≫ F) := by
  refine ⟨fun h k e he => isTruncationEdge_comp hD.isStableCategory hF h he, fun H => ?_⟩
  obtain ⟨z, hz⟩ := hC.isStableCategory.exists_zero
  have hz' := isZero_hoObj hz
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (hz'.from_ (hoObj x))
    obtain ⟨G, -, hG, ⟨x', hx', h₁⟩, -⟩ := H 0 _ (isTruncationEdge_const f hz
      ⟨x, hx, ⟨Iso.refl _⟩⟩ ((SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff hC _ _).2
        fun w _ => ⟨fun a b => hz'.eq_of_tgt a b⟩))
    obtain ⟨i⟩ : Nonempty (hoObj x' ≅ hoObj (squareCorner D G 0 0)) := h₁
    rw [const_comp] at hG
    exact hD.connective_of_iso ⟨i ≪≫ eqToIso (congrArg hoObj
      ((upperEdge_app hG).1.trans (SSet.const_app_vertex _ _)))⟩ hx'
  · obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (hz'.to_ (hoObj y))
    obtain ⟨h₀, h₁⟩ := yonedaEquiv_symm_edge_app f
    obtain ⟨G, ⟨hG₀, hG⟩, hGe, -, y', hy', h₂⟩ := H (-1) _ (isTruncationEdge_of_isZeroVertex f hz
      (neg_neg (1 : ℤ) ▸ (FurtherTheory.mem_connectiveFrom_iff hC 0 _).2
        fun w _ => ⟨fun a b => hz'.eq_of_src a b⟩)
      (by rw [neg_add_cancel, neg_zero]; exact ⟨y, hy, ⟨Iso.refl _⟩⟩))
    obtain ⟨j⟩ : Nonempty (hoObj y' ≅ hoObj (squareCorner D G 1 1)) := h₂
    have hs := (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst (yonedaEquiv.symm f.edge ≫ F))
    obtain ⟨i⟩ := nonempty_iso_corner_of_isPushoutSquare hG₀
      (z₀ := fst Δ[1] Δ[1] ≫ yonedaEquiv.symm f.edge ≫ F) (by
        change IsZeroVertex D (F.app _ ((yonedaEquiv.symm f.edge).app _
          (stdSimplex.obj₀Equiv.symm 0)))
        rw [h₀]
        exact isZeroVertex_app_of_isRightExact hD.isStableCategory hF hz)
      (upperEdge_app hGe).2.symm hG hs
    have h₃ : F.app _ ((yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 1)) = F.app _ y :=
      congrArg _ h₁
    exact hD.coconnective_of_iso ⟨j ≪≫ i ≪≫ eqToIso (congrArg hoObj h₃)⟩ hy'

end FurtherNotions.StableExample
