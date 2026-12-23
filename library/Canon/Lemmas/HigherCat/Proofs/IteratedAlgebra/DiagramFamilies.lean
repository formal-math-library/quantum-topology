import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianSections

/-!
# Families of algebras for a Cartesian structure over `Δⁿ`

Let `ϖ : Y ⟶ X` be a Cartesian structure on the `Δⁿ`-monoidal infinity-category `q`.  A family of
algebras in `q`, with any simplicial set `K` of parameters, is determined up to equivalence by its
values, and these can be any family of monoid diagrams in `X` (Lurie, *Higher algebra*,
Proposition 2.4.2.5, for the `n`-fold simplex category).

## Main results

* `InfinityCat.IsCartesianFamily.exists_family`: every family of monoid diagrams arises;
* `InfinityCat.IsCartesianFamily.areNaturallyEquivalentOver_family`: families of algebras with
  equivalent values are equivalent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory

noncomputable section

namespace InfinityCat

variable {n : ℕ} {K Y X : SSet.{u}} {q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {ϖ : Y ⟶ X}

namespace InertArrow

variable (n K) in
/-- The targets of the inert arrows out of the members of a family. -/
def familyTarget : pairs (fst (nerve (DeltaN.{u} n)ᵒᵖ) K) ⟶ nerve (DeltaN.{u} n)ᵒᵖ ⊗ K :=
  lift (pairs.snd _ ≫ nerveMap (target n)) (pairs.fst _ ≫ snd _ _)

/-- The functors from the inert arrows that a family of diagrams gives. -/
def ofDiagrams (M : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ X) :
    nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ functors n X :=
  ofValues (familyTarget n K ≫ M)

/-- Their values at the identities are the values of the diagrams. -/
theorem ofDiagrams_evalWhole (M : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ X) :
    ofDiagrams M ≫ evalWhole n X = M :=
  ofValues_evalWhole _

/-- The functors that a member of a family of diagrams gives. -/
theorem lift_const_ofDiagrams (M : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ X) (k : K _⦋0⦌) :
    lift (𝟙 _) (SSet.const k) ≫ ofDiagrams M = ofDiagram (lift (𝟙 _) (SSet.const k) ≫ M) := by
  rw [ofDiagrams, comp_ofValues (τ := 𝟙 _) _ (lift_fst _ _)]
  rfl

variable {A : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ Y} (hA : A ≫ q = fst _ _)
  (hA' : ∀ k e, NDelta.IsInertEdge e →
    IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const k) ≫ A).app _ e))

include hA hA'

/-- A family of algebras is transported along the inert arrows to itself. -/
theorem isTransportOf_familyTarget : IsTransportOf q (restriction n)
    (pairs.snd (fst (nerve (DeltaN.{u} n)ᵒᵖ) K)) (pairs.fst _ ≫ A) (familyTarget n K ≫ A) := by
  refine ⟨lift (pairs.snd _ ▷ Δ[1] ≫ nerveHomotopy (restriction n))
    (fst _ _ ≫ pairs.fst _ ≫ snd _ _) ≫ A, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hA, lift_fst]
  · rw [comp_lift_assoc, ι₀_comp_assoc, ι₀_nerveHomotopy, ← pairs.condition]
    rfl
  · rw [comp_lift_assoc, ι₁_comp_assoc, ι₁_nerveHomotopy]
    rfl
  · obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective k.1.2
    have h := hA' k.1.1.2 (ComposableArrows.mk₁ ((restriction n).app a)) a.property
    rw [← component_nerveHomotopy (restriction n) a, ha, ← SSet.yonedaEquiv_comp] at h
    exact h

/-- The functors that a family of algebras gives are those of its diagrams. -/
theorem areNaturallyEquivalentOver_family_values [Quasicategory X]
    (hq : IsCoCartesianFibration q) :
    AreNaturallyEquivalentOver (functorsProj n X) (A ≫ values hq ϖ) (ofDiagrams (A ≫ ϖ)) := by
  rw [values, comp_ofValues A hA]
  refine areNaturallyEquivalentOver_ofValues ?_
  have := hq.1
  have h := ((isTransportOf_push hq).comp_left (pairs.map A hA)).equivalent hq
    (isTransportOf_familyTarget hA hA') (AreNaturallyEquivalentOver.refl q _)
  exact h.areNaturallyEquivalent.comp_right ϖ

end InertArrow

open InertArrow

namespace IsCartesianFamily

variable [Quasicategory X] (h : IsCartesianFamily q ϖ)

include h

/-- Every family of monoid diagrams is, up to equivalence, that of the values of a family of
algebras. -/
theorem exists_family {M : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ X}
    (hM : ∀ k : K _⦋0⦌, IsMonoidDiagram (lift (𝟙 _) (SSet.const k) ≫ M)) :
    ∃ A : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ Y, A ≫ q = fst _ _ ∧
      (∀ (k : K _⦋0⦌) e, NDelta.IsInertEdge e →
        IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const k) ≫ A).app _ e)) ∧
          AreNaturallyEquivalent (A ≫ ϖ) M := by
  have hq := h.isDeltaMonoidal.isCoCartesianFibration
  obtain ⟨A, hA, hAM, hA'⟩ := Tori.exists_map_through_fibrewiseImage (a := ofDiagrams M)
    (ofValues_comp _) isCoCartesianFibration_functorsProj hq (fun _ => isCoCartesianEdge_values h)
    (h.isFullyFaithful_fibreMap_values hq) (r := q) (r' := functorsProj n X) (ρ := 𝟙 _)
    (isIsofibration_of_isCoCartesianFibration hq) (ofValues_comp _) (Category.comp_id _)
    (fun ⟨x, k⟩ => by
      have hx : (lift (𝟙 _) (SSet.const k)).app (op ⦋0⦌) x = (x, k) :=
        Prod.ext rfl (const_app_zero k x)
      rw [← hx, ← NatTrans.comp_app_apply, lift_const_ofDiagrams]
      exact h.ofDiagram_mem_fibrewiseImage hq (hM k) x)
  refine ⟨A, hA, fun k e he => hA' _ ?_, ?_⟩
  · have := isCoCartesianEdge_ofDiagram (lift (𝟙 _) (SSet.const k) ≫ M) he
    rwa [← lift_const_ofDiagrams] at this
  · have h' := hAM.areNaturallyEquivalent.comp_right (evalWhole n X)
    rw [Category.assoc, ofDiagrams_evalWhole] at h'
    exact ((areNaturallyEquivalent_values_evalWhole hq).comp_left A).trans h'

/-- Families of algebras with equivalent values are equivalent. -/
theorem areNaturallyEquivalentOver_family {A A' : nerve (DeltaN.{u} n)ᵒᵖ ⊗ K ⟶ Y}
    (hA : A ≫ q = fst _ _) (hA' : ∀ (k : K _⦋0⦌) e, NDelta.IsInertEdge e →
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const k) ≫ A).app _ e))
    (hB : A' ≫ q = fst _ _) (hB' : ∀ (k : K _⦋0⦌) e, NDelta.IsInertEdge e →
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const k) ≫ A').app _ e))
    (hAB : AreNaturallyEquivalent (A ≫ ϖ) (A' ≫ ϖ)) : AreNaturallyEquivalentOver q A A' := by
  have hq := h.isDeltaMonoidal.isCoCartesianFibration
  have hf := isCoCartesianFibration_functorsProj (n := n) (X := X)
  refine areNaturallyEquivalentOver_of_fibrewise (ofValues_comp _) hf hq
    (fun _ => isCoCartesianEdge_values h) (h.isFullyFaithful_fibreMap_values hq) ?_
  exact CatTransfer.areNaturallyEquivalentOver_trans hf
    (areNaturallyEquivalentOver_family_values hA hA' hq)
    (CatTransfer.areNaturallyEquivalentOver_trans hf
      (areNaturallyEquivalentOver_ofValues (hAB.comp_left _))
      (CatTransfer.areNaturallyEquivalentOver_symm hf
        (areNaturallyEquivalentOver_family_values hB hB' hq)))

end IsCartesianFamily

end InfinityCat

end
