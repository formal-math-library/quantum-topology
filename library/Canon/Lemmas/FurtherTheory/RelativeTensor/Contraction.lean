import Canon.Lemmas.InfinityCat.BarContraction.Restriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Relative tensor products from a contraction of the bar construction

Let `P` be a balanced functor out of a two-sided bar construction with a section `σ` up to
equivalence, such that the identity of the bar construction and `P ≫ σ` are joined by two
transformations with coCartesian components.  If balanced functors restrict along `σ` to functors
that preserve small colimits, then `P` is universal.

## Main results

* `FurtherTheory.isEquivalence_balancedRestriction_of_contraction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat MonoidalClosed

namespace FurtherTheory

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {T E : SSet.{u}}
  {P : pullback r l ⟶ T}

/-- **A contraction makes a balanced functor universal.** -/
theorem isEquivalence_balancedRestriction_of_contraction [Quasicategory T] [Quasicategory E]
    (hP : IsBalancedCocontinuous.{w} p r l P) {σ : T ⟶ pullback r l}
    (hσP : AreNaturallyEquivalent (σ ≫ P) (𝟙 T))
    {h₁ h₂ : pullback r l ⊗ Δ[1] ⟶ pullback r l} (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _)
    (h₂₁ : ι₁ ≫ h₂ = P ≫ σ)
    (hc₁ : ∀ v, IsCoCartesianEdge (barToBase p r l)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge (barToBase p r l)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)))
    (hσ : ∀ G : pullback r l ⟶ E, IsBalancedCocontinuous.{w} p r l G →
      SSet.PreservesSmallColimits.{w} (σ ≫ G)) :
    InfinityCat.IsEquivalence (balancedRestriction hP E) := by
  -- restriction along `σ` is an equivalence on the functors that invert coCartesian edges
  let I := InfinityCat.fullSubcomplex ((ihom (pullback r l)).obj E)
    (invertingFunctors {e | IsCoCartesianEdge (barToBase p r l) e} E)
  obtain ⟨hI, -, S, hS, -⟩ : InfinityCat.IsEquivalence (I.ι ≫ (pre σ).app E) :=
    isEquivalence_invertingFunctors_pre (E := E) hP.1 hσP h₀ h₁₁ h₂₁ hc₁ hc₂
  have hσP' : AreNaturallyEquivalent ((pre P).app E ≫ (pre σ).app E) (𝟙 ((ihom T).obj E)) := by
    have h := natEquiv_pre_app (E := E) (areNaturallyEquivalent_iff_natEquiv.1 hσP)
    rw [pre_id, NatTrans.id_app, pre_map, NatTrans.comp_app] at h
    exact areNaturallyEquivalent_iff_natEquiv.2 h
  -- with restriction along `P` as its inverse
  have hK : Subcomplex.range ((pre P).app E) ≤ I := by
    refine range_le_fullSubcomplex _ fun x => ?_
    rw [CatTransfer.mem_invertingFunctors_iff]
    intro e he
    rw [homVertexEquiv_symm_pre_app]
    exact isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (P.app _ e)).map ((homVertexEquiv T E).symm x)) rfl
      ((hP.1 e he).map ((homVertexEquiv T E).symm x))
  let K : (ihom T).obj E ⟶ (I : SSet.{u}) := Subcomplex.lift _ hK
  have hKι : K ≫ I.ι = (pre P).app E := Subcomplex.lift_ι _ _
  have hKS : AreNaturallyEquivalent K S := by
    have h₁ := hS.comp_left K
    have h₂ := hσP'.comp_right S
    rw [Category.comp_id, Category.assoc, reassoc_of% hKι] at h₁
    rw [Category.id_comp, Category.assoc] at h₂
    exact h₁.trans h₂
  have hback : AreNaturallyEquivalent (I.ι ≫ (pre σ).app E ≫ K) (𝟙 (I : SSet.{u})) := by
    have := (hKS.comp_left (I.ι ≫ (pre σ).app E)).trans hS.symm
    rwa [Category.assoc] at this
  -- the two restrictions between the full subcategories
  let B := balancedFunctors.{w} p r l E
  have hB : ∀ x : (B : SSet.{u}) _⦋0⦌,
      IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ _).symm x.1) := fun x =>
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hL : Subcomplex.range (B.ι ≫ (pre σ).app E) ≤ cocontinuousFunctors.{w} T E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    have := hσ _ (hB x)
    rw [← homVertexEquiv_symm_pre_app] at this
    exact (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 this)
  let L : (B : SSet.{u}) ⟶ (cocontinuousFunctors.{w} T E : SSet.{u}) := Subcomplex.lift _ hL
  have hLι : L ≫ (cocontinuousFunctors.{w} T E).ι = B.ι ≫ (pre σ).app E := Subcomplex.lift_ι _ _
  have hR := balancedRestriction_ι hP E
  refine ⟨inferInstance, inferInstance, L, areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · have h := (hσP'.symm).comp_left (cocontinuousFunctors.{w} T E).ι
    rw [Category.comp_id, ← Category.assoc, ← hR] at h
    change AreNaturallyEquivalent (𝟙 _ ≫ (cocontinuousFunctors.{w} T E).ι)
      ((balancedRestriction hP E ≫ L) ≫ (cocontinuousFunctors.{w} T E).ι)
    rw [Category.id_comp, Category.assoc, hLι, ← Category.assoc]
    exact h
  · let j : (B : SSet.{u}) ⟶ (I : SSet.{u}) := Subcomplex.lift B.ι (range_le_fullSubcomplex _
      fun x => (CatTransfer.mem_invertingFunctors_iff _ _).2 (hB x).1)
    have hj : j ≫ I.ι = B.ι := Subcomplex.lift_ι _ _
    have h := (hback.comp_left j).comp_right I.ι
    rw [Category.comp_id, hj, Category.assoc, Category.assoc, Category.assoc, hKι,
      reassoc_of% hj] at h
    change AreNaturallyEquivalent ((L ≫ balancedRestriction hP E) ≫ B.ι) (𝟙 _ ≫ B.ι)
    rw [Category.assoc, hR, reassoc_of% hLι, Category.id_comp]
    exact h

end FurtherTheory
