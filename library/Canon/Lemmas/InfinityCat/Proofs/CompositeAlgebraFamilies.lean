import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraColimits

/-!
# Families of composite algebras

The value of a composite algebra at a morphism from the corolla is the colimit of its values at the
cellular objects.  For a family of composite algebras these colimits form a family.

## Main results

* `InfinityCat.exists_underlyingPushforward_of_composites`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding cone core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace InfinityCat

variable {n : ℕ} {C L : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- The cellular objects with an active morphism to `ξ`, and `ξ` itself as cone point. -/
abbrev cellularCone (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    cone (cellularSlice ξ : SSet.{u}) ⟶ NDelta.over.{u} I :=
  activeCone (NDelta.overProj I) _ (corollaVertex ξ) ≫ (activePart _).ι

/-- **Values of families of composite algebras**: pushed forward to the underlying
infinity-category, the values at the cellular objects over `ξ` form a family of colimit cocones with
the value at `ξ` as cone point. -/
theorem exists_underlyingPushforward_of_composites (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {Φ : NDelta.over.{u} I ⊗ L ⟶ C} (hΦ : Φ ≫ p = fst _ _ ≫ NDelta.overProj.{u} I)
    (hM : ∀ l : L _⦋0⦌, DeltaAlg.IsComposite p I (lift (𝟙 _) (SSet.const l) ≫ Φ))
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    ∃ P : cone (cellularSlice ξ : SSet.{u}) ⊗ L ⟶ (deltaUnderlying n p : SSet.{u}),
      IsUnderlyingPushforward p (cellularCone ξ ▷ L ≫ Φ) P ∧
        ∀ l : L _⦋0⦌, IsColimitCocone (pushout.inl _ _ ≫ lift (𝟙 _) (SSet.const l) ≫ P)
          (P.app _ (coneVertex _, l)) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨P, G, hG, hG₀, hG₁⟩ := exists_isUnderlyingPushforward hc (F := cellularCone ξ ▷ L ≫ Φ) (by
    intro y
    have e : (cellularCone ξ ▷ L ≫ Φ) ≫ p = (fst _ _ ≫ activeCone (NDelta.overProj I) _
        (corollaVertex ξ)) ≫ (activePart _).ι ≫ NDelta.overProj.{u} I := by
      rw [Category.assoc, hΦ, whiskerRight_fst_assoc, Category.assoc, Category.assoc]
    exact e ▸ isActiveEdge_app _ y)
  refine ⟨P, ⟨G, hG, hG₀, hG₁⟩, fun l => ?_⟩
  obtain ⟨F, hF⟩ := exists_isConeAt (hM l).2.2.1.1 ξ
  obtain ⟨G', hG', h₀, h₁⟩ := IsUnderlyingPushforward.comp ⟨G, hG, hG₀, hG₁⟩
    (lift (𝟙 (cone (cellularSlice ξ : SSet.{u}))) (SSet.const l))
  have key := (isWeakDeltaOperadicColimit_iff hG' (h₀.trans (Eq.trans (b := cellularCone ξ ≫
    lift (𝟙 _) (SSet.const l) ≫ Φ) (by
      rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, comp_const,
        Category.comp_id]) ((Category.assoc _ _ _).trans hF.symm))) h₁).1
    ((isComposite_iff hp hgood (hM l).2.2.1).1 (hM l) ξ F hF)
  have e : (lift (𝟙 _) (SSet.const l) : cone (cellularSlice ξ : SSet.{u}) ⟶ _).app (op ⦋0⦌)
      (coneVertex _) = (coneVertex _, l) := Prod.ext rfl (SSet.const_app_vertex _ _)
  exact (congrArg (IsColimitCocone _) (congrArg (P.app _) e)).mp key

end InfinityCat

end
