import Canon.Lemmas.InfinityCat.SectionsTStructure

/-!
# t-structures from truncations of values

An exact functor `E : C ⟶ N` of stable infinity-categories gives `C` the t-structure of `N` when
the truncation of each value of `E` comes from an arrow of `C` and there are no maps from objects
with connective value to loops of objects with coconnective value.  The functor need not be fully
faithful.

## Main results

* `InfinityCat.IsTStructure.of_isTruncationArrow`: the preimages of both parts form a t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- **t-structures from truncation arrows of values.**  Let `E` be an exact functor to a stable
infinity-category with a t-structure.  If every object has an arrow to it whose value is a
truncation arrow and objects with connective value have no maps to loops of objects with
coconnective value, the objects with connective value and those with coconnective value form a
t-structure. -/
theorem IsTStructure.of_isTruncationArrow {C N : SSet.{u}} {P Q : Set (N _⦋0⦌)}
    (ht : IsTStructure N P Q) (hst : IsStableCategory C) {E : C ⟶ N}
    (hE : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) E)
    (hE₀ : ∀ v, IsZeroVertex C v → IsZeroVertex N (E.app _ v))
    (hsub : ∀ {x y y' : C _⦋0⦌}, E.app _ x ∈ P → E.app _ y' ∈ Q → IsSuspension C y y' →
      Subsingleton (hoObj x ⟶ hoObj y))
    (htr : ∀ x, ∃ ε : Δ[1] ⟶ C, ε.app _ (stdSimplex.obj₀Equiv.symm 1) = x ∧
      IsTruncationArrow P Q (ε ≫ E)) :
    IsTStructure C (E.app _ ⁻¹' P) (E.app _ ⁻¹' Q) := by
  have := hst.quasicategory
  have := ht.isStableCategory.quasicategory
  have hiso {x y : C _⦋0⦌} : Nonempty (hoObj x ≅ hoObj y) →
      Nonempty (hoObj (E.app _ x) ≅ hoObj (E.app _ y)) := fun ⟨i⟩ =>
    ⟨(hoFunctor.map E).toFunctor.mapIso i⟩
  refine ⟨hst, fun i hx => ht.connective_of_iso (hiso i) hx,
    fun i hx => ht.coconnective_of_iso (hiso i) hx,
    fun hs hx => ht.connective_suspension (isSuspension_map hE hE₀ hs) hx,
    fun hs hy => ht.coconnective_loop (isSuspension_map hE hE₀ hs) hy, hsub, fun x => ?_⟩
  obtain ⟨ε, hε₁, w, hw, hw₀₁, hwpo, hwP, q, hq, hwq⟩ := htr x
  let g : Edge (ε.app _ (stdSimplex.obj₀Equiv.symm 0)) x := Edge.mk (SSet.yonedaEquiv ε)
    (δ_yonedaEquiv_eq_app ε 1) ((δ_yonedaEquiv_eq_app ε 0).trans hε₁)
  obtain ⟨z, hg, h₀₁, hpo⟩ := exists_nullPushout hst g
  have htop : squareTop z 0 = ε := by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ hg)
    rw [squareTop, SSet.yonedaEquiv_comp]
    exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have h₁₀ : z.app _ (unitSquareVertex 1 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) hg).trans g.tgt_eq)
  have hpo' : IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ E))
      ((unitSquareTriangle 1 0).map (z ≫ E)) := by
    rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
    have := hE _ _ hpo
    rwa [Category.assoc] at this
  have hc : squareTop w 0 = squareTop (z ≫ E) 0 :=
    hw.trans (by rw [← htop]; exact Category.assoc _ _ _)
  refine ⟨diagramVertex z, ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  obtain ⟨y, hy⟩ := exists_isSuspension hst (z.app _ (unitSquareVertex 1 1))
  refine ⟨⟨h₀₁, hpo⟩, h₁₀, ?_, y, ?_, hy⟩
  · refine (congrArg (· ∈ P) ?_).mp hwP
    have hv (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ N) : s.app _ (unitSquareVertex 0 0) =
        (squareTop s 0).app _ (stdSimplex.obj₀Equiv.symm 0) :=
      congrArg (s.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    rw [hv, hc, ← hv]
    rfl
  · obtain ⟨i⟩ := nonempty_iso_corner_of_squareTop_eq hc hw₀₁ (hE₀ _ h₀₁) hwpo hpo'
    obtain ⟨q', hq', hs'⟩ := exists_isSuspension_of_iso ht.coconnective_of_iso i hwq hq
    exact ht.coconnective_of_iso (nonempty_iso_of_isSuspension hs' (isSuspension_map hE hE₀ hy)) hq'

end InfinityCat
