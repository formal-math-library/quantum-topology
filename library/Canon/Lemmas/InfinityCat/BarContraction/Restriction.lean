import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Restriction along the section of a contraction

Let two transformations of `P` have coCartesian components for `q : P ⟶ S` and agree at the
start, one ending at the identity and the other at `μ ≫ σ`, where `μ` inverts coCartesian edges
and `σ ≫ μ` is equivalent to the identity.  Then the maps out of `P` that invert coCartesian
edges are determined by their restrictions along `σ`: the restriction is an equivalence of
functor categories, with inverse restriction along `μ`.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_inverts`: the ends of the transformations after a map
  that inverts coCartesian edges.
* `InfinityCat.isEquivalence_invertingFunctors_pre`: the equivalence of functor categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {P S U E : SSet.{u}} {q : P ⟶ S}

/-- Two transformations with coCartesian components out of one map give equivalent ends after a
map that inverts coCartesian edges. -/
theorem areNaturallyEquivalent_of_inverts {K : SSet.{u}} [Quasicategory E] {G : P ⟶ E}
    (hG : ∀ e, IsCoCartesianEdge q e → IsInvertibleEdge (Edge.mk' (G.app _ e)))
    {h₁ h₂ : K ⊗ Δ[1] ⟶ P} (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂)
    (hc₁ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂))) :
    AreNaturallyEquivalent (ι₁ ≫ h₁ ≫ G) (ι₁ ≫ h₂ ≫ G) := by
  have e₁ : AreNaturallyEquivalent (ι₀ ≫ h₁ ≫ G) (ι₁ ≫ h₁ ≫ G) :=
    ⟨h₁ ≫ G, rfl, rfl, fun v => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hG _ (hc₁ v)⟩
  have e₂ : AreNaturallyEquivalent (ι₀ ≫ h₁ ≫ G) (ι₁ ≫ h₂ ≫ G) :=
    ⟨h₂ ≫ G, by rw [reassoc_of% h₀], rfl, fun v => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hG _ (hc₂ v)⟩
  exact e₁.symm.trans e₂

/-- **Restriction along the section of a contraction** is an equivalence from the functors that
invert coCartesian edges to all functors out of its source. -/
theorem isEquivalence_invertingFunctors_pre [Quasicategory U] [Quasicategory E]
    {μ : P ⟶ U} (hμ : ∀ e, IsCoCartesianEdge q e → IsInvertibleEdge (Edge.mk' (μ.app _ e)))
    {σ : U ⟶ P} (hσμ : AreNaturallyEquivalent (σ ≫ μ) (𝟙 U))
    {h₁ h₂ : P ⊗ Δ[1] ⟶ P} (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _)
    (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ)
    (hc₁ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂))) :
    IsEquivalence ((fullSubcomplex ((ihom P).obj E)
      (invertingFunctors {e | IsCoCartesianEdge q e} E)).ι ≫ (pre σ).app E) := by
  let F := fullSubcomplex ((ihom P).obj E) (invertingFunctors {e | IsCoCartesianEdge q e} E)
  have : Quasicategory (F : SSet.{u}) := quasicategory_fullSubcomplex _
  have hle : Subcomplex.range ((pre μ).app E) ≤ F := by
    refine range_le_fullSubcomplex _ fun x => ?_
    rw [CatTransfer.mem_invertingFunctors_iff]
    intro e he
    rw [homVertexEquiv_symm_pre_app]
    exact isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (μ.app _ e)).map ((homVertexEquiv U E).symm x)) rfl
      ((hμ e he).map ((homVertexEquiv U E).symm x))
  refine ⟨inferInstance, inferInstance, Subcomplex.lift _ hle, ?_, ?_⟩
  · refine areNaturallyEquivalent_of_comp_ι ?_
    have hG : ∀ e, IsCoCartesianEdge q e →
        IsInvertibleEdge (Edge.mk' ((swapVariables F.ι).app _ e)) := fun e he =>
      (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun k => by
        have hk := (isInvertibleEdge_iff_edge _).1
          ((CatTransfer.mem_invertingFunctors_iff _ _).1
            ((vertex_mem_fullSubcomplex_iff _).1 k.2) e he)
        refine Eq.subst (motive := fun z => E.IsInvertibleEdge z) ?_ hk
        rw [homVertexEquiv_symm_eq_lift_ev]
        change _ = ((β_ (F : SSet.{u}) P).hom ≫ uncurry F.ι).app (op ⦋1⦌)
          ((F : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k, P.map (𝟙 _) e)
        rw [Functor.map_id_apply]
        rfl)
    have h := areNaturallyEquivalent_of_inverts hG h₀ hc₁ hc₂
    rw [reassoc_of% h₁₁, reassoc_of% h₂₁, ← Category.assoc μ σ, ← swapVariables_comp_pre,
      areNaturallyEquivalent_iff_natEquiv] at h
    have h' := natEquiv_swapVariables h
    rw [swapVariables_swapVariables, swapVariables_swapVariables] at h'
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, areNaturallyEquivalent_iff_natEquiv,
      Category.assoc, ← NatTrans.comp_app, ← pre_map]
    exact h'
  · rw [← Category.assoc, Subcomplex.lift_ι, areNaturallyEquivalent_iff_natEquiv,
      ← NatTrans.comp_app, ← pre_map]
    have h := natEquiv_pre_app (E := E) (areNaturallyEquivalent_iff_natEquiv.1 hσμ)
    rwa [pre_id, NatTrans.id_app] at h

end InfinityCat
