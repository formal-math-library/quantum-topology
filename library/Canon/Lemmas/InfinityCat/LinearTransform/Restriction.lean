import Canon.Lemmas.InfinityCat.LinearTransform.Inverse

/-!
# Restriction along an equivalence of linear functors

Restriction of linear functors along a linear functor that is an equivalence on underlying
infinity-categories is an equivalence: a linear inverse restricts back.

## Main results

* `InfinityCat.areNaturallyEquivalent_linearRestriction_comp`
* `InfinityCat.IsLinearFunctor.isEquivalence_linearRestriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {s : E ⟶ A}
  {F : M ⟶ N} {G : N ⟶ M}

/-- Restriction along `G` followed by restriction along `F` is naturally equivalent to the
identity when there is a transformation over `A` from `F ≫ G` to the identity that is invertible
at the underlying infinity-category. -/
theorem areNaturallyEquivalent_linearRestriction_comp [InnerFibration s]
    (hE : IsLeftTensored p s) (hM : IsCoCartesianFibration (r ≫ p))
    {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop}
    (hF : IsLinearFunctor p r r' F) (hG : IsLinearFunctor p r' r G)
    (hQP : ∀ K : N ⟶ E, IsLinearFunctor p r' s K → Q K → P (F ≫ K))
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → Q (G ≫ K))
    (H : M ⊗ Δ[1] ⟶ M) (h₀ : ι₀ ≫ H = F ≫ G) (h₁ : ι₁ ≫ H = 𝟙 M)
    (hH : H ≫ r = fst M Δ[1] ≫ r)
    (hinv : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const m.1) (𝟙 Δ[1]) ≫ H)))) :
    AreNaturallyEquivalent (linearRestriction hG hPQ ≫ linearRestriction hF hQP)
      (𝟙 (linearFunctorsOn p r s P : SSet.{u})) := by
  let X : SSet.{u} := linearFunctorsOn p r s P
  let ev : M ⊗ X ⟶ E := MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι
  have hle : linearFunctorsOn p r s P ≤ sections s r := inf_le_left.trans inf_le_left
  have hev : ev ≫ s = fst _ _ ≫ r := uncurry_sections_comp (Subcomplex.homOfLE hle)
  let d : (M ⊗ X) ⊗ Δ[1] ⟶ M ⊗ X :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H) (fst _ _ ≫ snd _ _)
  refine areNaturallyEquivalent_linearFunctorsOn hE hM (d ≫ ev) ?_ ?_ ?_ fun m x => ?_
  · have e : ι₀ ≫ d = (F ≫ G) ▷ X := by
      rw [← h₀]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [d, Category.assoc, lift_fst, whiskerRight_fst]
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp [d]
    rw [reassoc_of% e, Category.assoc, linearRestriction_ι, linearRestriction_ι_assoc,
      MonoidalClosed.uncurry_natural_left]
    rw [show (MonoidalClosed.pre G).app E ≫ (MonoidalClosed.pre F).app E =
      (MonoidalClosed.pre (F ≫ G)).app E from by rw [MonoidalClosed.pre_map]; rfl]
    rw [MonoidalClosed.uncurry_pre]
    simp only [ev, MonoidalClosed.uncurry_eq, ← Category.assoc, whisker_exchange]
    rfl
  · have e : ι₁ ≫ d = 𝟙 (M ⊗ X) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [d, Category.assoc, lift_fst, Category.id_comp]
        rw [← Category.assoc]
        refine Eq.trans (congrArg (· ≫ H) (?_ : _ = fst M X ≫ ι₁)) ?_
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · rw [Category.assoc, h₁, Category.comp_id]
      · simp [d]
    rw [reassoc_of% e, Category.id_comp]
  · rw [Category.assoc, hev]
    simp only [d, lift_fst_assoc, Category.assoc, hH]
    rfl
  · have hF' := (linearFunctorsOn_vertex x).1
    refine isInvertibleEdge_of_edge_eq ?_ ((hinv m).map ((homVertexEquiv M E).symm x.1))
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    refine congrArg yonedaEquiv ?_
    rw [show (homVertexEquiv M E).symm x.1 = lift (𝟙 M) (SSet.const x) ≫ ev from
      homVertexEquiv_symm_family (linearFunctorsOn p r s P).ι x]
    simp only [← Category.assoc]
    refine congrArg (· ≫ ev) ?_
    ext n t <;> rfl

/-- **Restriction along a linear functor that is an equivalence on underlying infinity-categories
is an equivalence.** -/
theorem IsLinearFunctor.isEquivalence_linearRestriction (hF : IsLinearFunctor p r r' F)
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r') (hE : IsLeftTensored p s)
    (h : IsEquivalence hF.underlying) :
    IsEquivalence (linearRestriction (P := fun _ => True) (Q := fun _ => True) (s := s) hF
      fun _ _ _ => trivial) := by
  have := hE.isIsofibration.2.2.1
  obtain ⟨G, hG, H, K, -, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hF.exists_linear_inverse hM hN h
  exact ⟨quasicategory_linearFunctorsOn _, quasicategory_linearFunctorsOn _,
    linearRestriction hG fun _ _ _ => trivial,
    (areNaturallyEquivalent_linearRestriction_comp hE hN.isCoCartesianFibration hG hF
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) K K₀ K₁ hK fun m => hKi m.1).symm,
    areNaturallyEquivalent_linearRestriction_comp hE hM.isCoCartesianFibration hF hG
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) H H₀ H₁ hH fun m => hHi m.1⟩

end InfinityCat
