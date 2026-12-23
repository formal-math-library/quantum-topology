import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.TStructureCoreflection
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Truncation arrows of a t-structure

A truncation arrow is the upper edge of a pushout square with zero lower left corner, connective
first corner and last corner a loop of a coconnective object.  It is a coreflection into the
connective part, its class is stable under invertible transformations, and exact functors that
respect both parts preserve it.

## Main definitions and results

* `InfinityCat.IsTruncationArrow`: the predicate.
* `InfinityCat.IsTruncationArrow.exists_coreflection`: a truncation arrow is strongly final.
* `InfinityCat.IsTruncationArrow.of_invertible`: invariance.
* `InfinityCat.IsTruncationArrow.map`: preservation by exact functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

variable (P Q) in
/-- A truncation arrow: the upper edge of a null pushout square from `P` to the loops of `Q`. -/
def IsTruncationArrow (η : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C, squareTop z 0 = η ∧
    IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
    z.app _ (unitSquareVertex 0 0) ∈ P ∧
    ∃ q ∈ Q, IsSuspension C (z.app _ (unitSquareVertex 1 1)) q

/-- Each object has a truncation arrow. -/
theorem IsTStructure.exists_isTruncationArrow (h : IsTStructure C P Q) (x : C _⦋0⦌) :
    ∃ η, IsTruncationArrow P Q η ∧ η.app _ (stdSimplex.obj₀Equiv.symm 1) = x := by
  obtain ⟨F, hF, rfl, hP, hQ⟩ := h.exists_triangle x
  refine ⟨_, ⟨homOfVertex F, rfl, hF.1, hF.2, hP, hQ⟩, ?_⟩
  exact congrArg ((homOfVertex F).app (op ⦋0⦌)) (Prod.ext rfl
    (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- Loops of the coconnective part are closed under isomorphisms. -/
theorem exists_isSuspension_of_iso [Quasicategory C] {y y' q : C _⦋0⦌}
    (hQ : ∀ {a b : C _⦋0⦌}, Nonempty (hoObj a ≅ hoObj b) → a ∈ Q → b ∈ Q)
    (i : hoObj y ≅ hoObj y') (hy : IsSuspension C y q) (hq : q ∈ Q) :
    ∃ q' ∈ Q, IsSuspension C y' q' := by
  obtain ⟨F, hF, rfl, rfl⟩ := hy
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF
  obtain ⟨z', rfl, hiso, hpo'⟩ := exists_square_corner_eq (homOfVertex F) 0 0 i
  exact ⟨_, hQ (hiso _) hq, isSuspension_of_square z'
    (isZeroVertex_of_iso (hiso _).some h₀₁) (isZeroVertex_of_iso (hiso _).some h₁₀) (hpo' hpo)⟩

/-- The leg at the first arm of the collapsed cone of a square is its upper edge. -/
theorem firstLeg_cospanCollapse (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) :
    firstLeg (cospanCollapse ≫ z) = squareTop z 0 := by
  have hmin : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ squareMin =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    ext d t
    exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)
  rw [firstLeg, ← const_comp (X := (Δ[1] : SSet.{u})) _ horn₂₂.ι₀₂, ← lift_whiskerRight_assoc,
    ← Category.assoc (horn₂₂.ι₀₂ ▷ _), ι₀₂_cospanCollapse, ← Category.assoc, comp_lift, lift_snd,
    hmin]

/-- **A truncation arrow is a coreflection.** -/
theorem IsTruncationArrow.exists_coreflection (h : IsTStructure C P Q) {η : Δ[1] ⟶ C}
    (hη : IsTruncationArrow P Q η) :
    ∃ (x : C _⦋0⦌) (e : (overObjects (fullSubcomplex C P).ι x) _⦋0⦌), IsStronglyFinal e ∧
      η = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm e) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨z, rfl, h₀₁, hpo, hP, hQ⟩ := hη
  refine ⟨_, coreflectionArrow (ι₀_cospanCollapse_comp z) hP, isStronglyFinal_coreflectionArrow _ hP
    ((isPullbackSquare_iff_isFinalCone _).1
      ((h.isStableCategory.pullback_iff_pushout _ _ h₀₁).2 hpo)) ?_ fun v hv n =>
        h.arrowsFill hv ?_ n, ?_⟩
  · rw [cospanSecond_cospanCollapse_app_zero, isStronglyFinal_iff_isHomTerminal]
    exact h₀₁.2
  · rw [cospanFirst_cospanCollapse_app_one]
    exact hQ
  · rw [coreflectionArrow, Equiv.symm_apply_apply, overObjects.homotopy_mk, lift_snd_assoc,
      Category.id_comp, firstLeg_cospanCollapse]

/-- The upper edge of a square moves along an invertible transformation, to a pointwise
isomorphic square that is a pushout when the given one is. -/
theorem exists_square_top_eq [Quasicategory C] (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C)
    {η' : Δ[1] ⟶ C} (c : Δ[1] ⊗ Δ[1] ⟶ C) (hc₀ : ι₀ ≫ c = squareTop z 0) (hc₁ : ι₁ ≫ c = η')
    (hc : IsInvertibleTransformation c) :
    ∃ z' : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C, squareTop z' 0 = η' ∧
      (∀ k, Nonempty (hoObj (z.app _ k) ≅ hoObj (z'.app _ k))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have : Mono j := mono_of_mono_fac (lift_fst (𝟙 _) _)
  obtain ⟨I⟩ := hc.isInvertibleEdge_curry
  let b : Edge (((MonoidalClosed.pre j).app C).app _ (diagramVertex z)) (diagramVertex η') :=
    Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry c))
      (by
        rw [pre_app_diagramVertex, δ_one_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
        exact hc₀.trans (homOfVertex_diagramVertex_eq _).symm)
      (by
        rw [δ_zero_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
        exact hc₁.trans (homOfVertex_diagramVertex_eq _).symm)
  obtain ⟨w, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := C) j).2.2.2 (diagramVertex z) _ b
    ⟨I.ofEq rfl⟩
  refine ⟨homOfVertex w, ?_, fun k => ?_, fun hpo => ?_⟩
  · have e : ((MonoidalClosed.pre j).app C).app _ w = diagramVertex η' :=
      (E.map ((MonoidalClosed.pre j).app C)).tgt_eq.symm.trans
        ((congrArg (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) hE).trans b.tgt_eq)
    have e' := congrArg homOfVertex e
    rw [homOfVertex_pre_app_vertex, homOfVertex_diagramVertex_eq] at e'
    exact e'
  · have : IsIso (Truncated.HomotopyCategory.homMk (E.map (evalAt C k)).toTruncated) :=
      isIso_homMk_of_invStruct (J.map _)
    exact ⟨eqToIso (congrArg hoObj (evalAt_app_diagramVertex z k).symm) ≪≫ @asIso _ _ _ _ _ this ≪≫
      eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app w k))⟩
  · refine isPushoutSquare_of_invertible (z' := z)
      (J.inv.ofEq (diagramVertex_homOfVertex_eq w).symm rfl) ?_ hpo
    exact ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩

/-- **Truncation arrows are stable under invertible transformations.** -/
theorem IsTruncationArrow.of_invertible (h : IsTStructure C P Q) {η η' : Δ[1] ⟶ C}
    (hη : IsTruncationArrow P Q η) (c : Δ[1] ⊗ Δ[1] ⟶ C) (hc₀ : ι₀ ≫ c = η) (hc₁ : ι₁ ≫ c = η')
    (hc : IsInvertibleTransformation c) : IsTruncationArrow P Q η' := by
  have := h.isStableCategory.quasicategory
  obtain ⟨z, rfl, h₀₁, hpo, hP, q, hq, hy⟩ := hη
  obtain ⟨z', hz', hiso, hpo'⟩ := exists_square_top_eq z c hc₀ hc₁ hc
  exact ⟨z', hz', isZeroVertex_of_iso (hiso _).some h₀₁, hpo' hpo, h.connective_of_iso (hiso _) hP,
    exists_isSuspension_of_iso h.coconnective_of_iso (hiso _).some hy hq⟩

/-- **Exact functors that respect both parts preserve truncation arrows.** -/
theorem IsTruncationArrow.map {D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {P' Q' : Set (D _⦋0⦌)} {F : C ⟶ D}
    (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
    (hF₀ : ∀ v, IsZeroVertex C v → IsZeroVertex D (F.app _ v)) (hP : ∀ v ∈ P, F.app _ v ∈ P')
    (hQ : ∀ v, (∃ q ∈ Q, IsSuspension C v q) → ∃ q ∈ Q', IsSuspension D (F.app _ v) q)
    {η : Δ[1] ⟶ C} (hη : IsTruncationArrow P Q η) : IsTruncationArrow P' Q' (η ≫ F) := by
  obtain ⟨z, rfl, h₀₁, hpo, hP₀, hQ₁⟩ := hη
  refine ⟨z ≫ F, (Category.assoc _ _ _).symm, hF₀ _ h₀₁, ?_, hP _ hP₀, hQ _ hQ₁⟩
  rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
  have := hF _ _ hpo
  rwa [Category.assoc] at this

end InfinityCat
