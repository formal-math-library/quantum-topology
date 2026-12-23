import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LinearTransform.Families

/-!
# Postcomposition of linear functors

The linear functors into tensored infinity-categories depend covariantly on the target: a linear
functor `F` composes them, within any properties that composition respects, such as preserving
small colimits on the underlying infinity-categories.  If `F` has a linear inverse up to
transformations over `A` that are invertible at the underlying infinity-category, composition
with `F` is an equivalence of the infinity-categories of linear functors.

## Main definitions and results

* `InfinityCat.linearPostcomposition`: composition with a linear functor.
* `InfinityCat.cocontinuousPostcomposition`: its case of colimit-preserving linear functors.
* `InfinityCat.isEquivalence_linearPostcomposition`: it is an equivalence for an equivalence.
* `InfinityCat.isEquivalence_cocontinuousPostcomposition`: its cocontinuous case.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A} {s' : E' ⟶ A}
  {P : (M ⟶ E) → Prop} {P' : (M ⟶ E') → Prop} {F : E ⟶ E'} {G : E' ⟶ E}

/-- Composition with a linear functor carries linear functors to linear functors. -/
theorem range_linearPostcomposition_le (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F)) :
    Subcomplex.range ((linearFunctorsOn p r s P).ι ≫ (ihom M).map F) ≤
      linearFunctorsOn p r s' P' := by
  have hmap : (ihom M).map F ≫ (ihom M).map s' = (ihom M).map s := by
    rw [← Functor.map_comp, hF.1]
  refine le_inf (le_inf ?_ ?_) ?_
  · rintro Δ _ ⟨x, rfl⟩
    exact range_fibre_le _ hmap _ Δ ⟨⟨x.1, x.2.1.1⟩, rfl⟩
  · refine range_le_fullSubcomplex _ fun x => ?_
    change IsLinearFunctor p r s' ((homVertexEquiv M E').symm (((ihom M).map F).app _ x.1))
    rw [homVertexEquiv_symm_ihom_map]
    exact (linearFunctorsOn_vertex x).1.comp hF
  · refine range_le_fullSubcomplex _ fun x => ?_
    change P' ((homVertexEquiv M E').symm (((ihom M).map F).app _ x.1))
    rw [homVertexEquiv_symm_ihom_map]
    exact hPQ _ (linearFunctorsOn_vertex x).1 (linearFunctorsOn_vertex x).2

/-- Composition of linear functors with a linear functor. -/
noncomputable def linearPostcomposition (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F)) :
    (linearFunctorsOn p r s P : SSet.{u}) ⟶ (linearFunctorsOn p r s' P' : SSet.{u}) :=
  Subcomplex.lift _ (range_linearPostcomposition_le hF hPQ)

/-- Composition of linear functors is postcomposition. -/
@[reassoc]
theorem linearPostcomposition_ι (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F)) :
    linearPostcomposition hF hPQ ≫ (linearFunctorsOn p r s' P').ι =
      (linearFunctorsOn p r s P).ι ≫ (ihom M).map F :=
  rfl

/-- The values of composition with a linear functor are the composites. -/
theorem homVertexEquiv_symm_linearPostcomposition (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F))
    (x : (linearFunctorsOn p r s P : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E').symm ((linearPostcomposition hF hPQ).app _ x).1 =
      (homVertexEquiv M E).symm x.1 ≫ F :=
  homVertexEquiv_symm_ihom_map F x.1

/-- Composition with `F` followed by composition with `G` is naturally equivalent to the identity
as soon as there is a transformation over `A` from `F ≫ G` to the identity that is invertible at
the underlying infinity-category. -/
theorem areNaturallyEquivalent_linearPostcomposition_comp [InnerFibration s]
    (hE : IsLeftTensored p s) (hM : IsCoCartesianFibration (r ≫ p))
    (hF : IsLinearFunctor p s s' F) (hG : IsLinearFunctor p s' s G)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F))
    (hQP : ∀ K : M ⟶ E', IsLinearFunctor p r s' K → P' K → P (K ≫ G))
    (H : E ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = F ≫ G) (h₁ : ι₁ ≫ H = 𝟙 E)
    (hH : H ≫ s = fst E Δ[1] ≫ s)
    (hinv : ∀ e : (tensoredUnderlying p s : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const e.1) (𝟙 Δ[1]) ≫ H)))) :
    AreNaturallyEquivalent (linearPostcomposition hF hPQ ≫ linearPostcomposition hG hQP)
      (𝟙 (linearFunctorsOn p r s P : SSet.{u})) := by
  let ev := MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι
  have hle : linearFunctorsOn p r s P ≤ sections s r := inf_le_left.trans inf_le_left
  have hev : ev ≫ s = fst _ _ ≫ r := uncurry_sections_comp (Subcomplex.homOfLE hle)
  refine areNaturallyEquivalent_linearFunctorsOn hE hM ((ev ▷ Δ[1]) ≫ H) ?_ ?_ ?_
    fun m x => ?_
  · rw [ι₀_comp_assoc, h₀, Category.assoc, linearPostcomposition_ι, ← Category.assoc
      (linearPostcomposition hF hPQ), linearPostcomposition_ι,
      Category.assoc, ← Functor.map_comp, MonoidalClosed.uncurry_natural_right]
  · rw [ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, hev]
  · have hK := (linearFunctorsOn_vertex x).1
    have hval : ((homVertexEquiv M E).symm x.1).app _ m.1 = ev.app _ (m.1, x) := by
      have hx : (homVertexEquiv M E).symm x.1 = lift (𝟙 M) (SSet.const x) ≫ ev :=
        homVertexEquiv_symm_family (linearFunctorsOn p r s P).ι x
      rw [hx]
      simp only [NatTrans.comp_app_apply]
      refine congrArg (ev.app _) (Prod.ext rfl ?_)
      exact const_app_zero x _
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hinv (hK.underlying.app _ m))
    refine congrArg yonedaEquiv ?_
    rw [lift_whiskerRight_assoc, const_comp]
    exact congrArg (fun e => lift (SSet.const e) (𝟙 Δ[1]) ≫ H) hval

/-- **Composition with an equivalence of linear functors is an equivalence.** -/
theorem isEquivalence_linearPostcomposition (hE : IsLeftTensored p s)
    (hE' : IsLeftTensored p s') (hM : IsCoCartesianFibration (r ≫ p))
    (hF : IsLinearFunctor p s s' F) (hG : IsLinearFunctor p s' s G)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F))
    (hQP : ∀ K : M ⟶ E', IsLinearFunctor p r s' K → P' K → P (K ≫ G))
    (H : E ⊗ Δ[1] ⟶ E) (H₀ : ι₀ ≫ H = F ≫ G) (H₁ : ι₁ ≫ H = 𝟙 E)
    (hH : H ≫ s = fst E Δ[1] ≫ s)
    (hHi : ∀ e : (tensoredUnderlying p s : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const e.1) (𝟙 Δ[1]) ≫ H))))
    (K : E' ⊗ Δ[1] ⟶ E') (K₀ : ι₀ ≫ K = G ≫ F) (K₁ : ι₁ ≫ K = 𝟙 E')
    (hK : K ≫ s' = fst E' Δ[1] ≫ s')
    (hKi : ∀ e : (tensoredUnderlying p s' : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const e.1) (𝟙 Δ[1]) ≫ K)))) :
    IsEquivalence (linearPostcomposition hF hPQ) := by
  have := hE.isIsofibration.2.2.1
  have := hE'.isIsofibration.2.2.1
  exact ⟨quasicategory_linearFunctorsOn P, quasicategory_linearFunctorsOn P',
    linearPostcomposition hG hQP,
    AreNaturallyEquivalent.symm
      (areNaturallyEquivalent_linearPostcomposition_comp hE hM hF hG hPQ hQP H H₀ H₁ hH hHi),
    areNaturallyEquivalent_linearPostcomposition_comp hE' hM hG hF hQP hPQ K K₀ K₁ hK hKi⟩

/-- Composition of colimit-preserving linear functors with a linear functor whose underlying
functor preserves small colimits. -/
noncomputable def cocontinuousPostcomposition (hF : IsLinearFunctor p s s' F)
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying) :
    (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p r s' : SSet.{u}) :=
  linearPostcomposition
    (P := fun K => ∃ h : IsLinearFunctor p r s K, SSet.PreservesSmallColimits.{w} h.underlying)
    (P' := fun K => ∃ h : IsLinearFunctor p r s' K, SSet.PreservesSmallColimits.{w} h.underlying)
    hF fun _ _ hK => exists_preservesSmallColimits_comp hK.1 hK.2 ⟨hF, hFc⟩

/-- Composition of colimit-preserving linear functors with an equivalence of linear functors is an
equivalence. -/
theorem isEquivalence_cocontinuousPostcomposition (hE : IsLeftTensored p s)
    (hE' : IsLeftTensored p s') (hM : IsCoCartesianFibration (r ≫ p))
    (hF : IsLinearFunctor p s s' F) (hFc : SSet.PreservesSmallColimits.{w} hF.underlying)
    (hG : IsLinearFunctor p s' s G) (hGc : SSet.PreservesSmallColimits.{w} hG.underlying)
    (H : E ⊗ Δ[1] ⟶ E) (H₀ : ι₀ ≫ H = F ≫ G) (H₁ : ι₁ ≫ H = 𝟙 E)
    (hH : H ≫ s = fst E Δ[1] ≫ s)
    (hHi : ∀ e : (tensoredUnderlying p s : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const e.1) (𝟙 Δ[1]) ≫ H))))
    (K : E' ⊗ Δ[1] ⟶ E') (K₀ : ι₀ ≫ K = G ≫ F) (K₁ : ι₁ ≫ K = 𝟙 E')
    (hK : K ≫ s' = fst E' Δ[1] ≫ s')
    (hKi : ∀ e : (tensoredUnderlying p s' : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const e.1) (𝟙 Δ[1]) ≫ K)))) :
    IsEquivalence (cocontinuousPostcomposition (r := r) hF hFc) :=
  isEquivalence_linearPostcomposition
    (P := fun L => ∃ h : IsLinearFunctor p r s L, SSet.PreservesSmallColimits.{w} h.underlying)
    (P' := fun L => ∃ h : IsLinearFunctor p r s' L, SSet.PreservesSmallColimits.{w} h.underlying)
    hE hE' hM hF hG (fun _ _ hL => exists_preservesSmallColimits_comp hL.1 hL.2 ⟨hF, hFc⟩)
    (fun _ _ hL => exists_preservesSmallColimits_comp hL.1 hL.2 ⟨hG, hGc⟩)
    H H₀ H₁ hH hHi K K₀ K₁ hK hKi

end InfinityCat
