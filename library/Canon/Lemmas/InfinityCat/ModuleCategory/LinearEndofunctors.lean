import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence

/-!
# Linear functors between equivalent tensored infinity-categories

The colimit-preserving linear functors between two tensored infinity-categories depend on them up to
equivalence only, where the monoidal infinity-category may change by an equivalence too.  So
equivalent left-tensored infinity-categories have equivalent infinity-categories of linear
endofunctors.

## Main results

* `InfinityCat.exists_isEquivalence_cocontinuousLinearFunctors_target`: another target.
* `InfinityCat.exists_isEquivalence_cocontinuousLinearFunctors_source`: another source.
* `InfinityCat.IsLeftTensored.exists_isEquivalence_cocontinuousLinearFunctors`: endofunctors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

open FoundationalLemmas.PrL FurtherTheory.ModuleAlong FoundationalLemmas

variable {T T' L M M' : SSet.{u}} {p' : T' ⟶ NDelta.{u} 1} {l : L ⟶ T'} {r' : M' ⟶ T'}

/-- The property of being linear and of preserving small colimits. -/
abbrev IsCocontinuousLinear (p : T ⟶ NDelta.{u} 1) (r : L ⟶ T) (s : M ⟶ T) (F : L ⟶ M) : Prop :=
  IsLinearFunctor p r s F ∧ ∃ h : IsLinearFunctor p r s F, PreservesSmallColimits.{w} h.underlying

/-- Being linear and preserving small colimits is invariant under equivalence over the base. -/
theorem IsCocontinuousLinear.of_areNaturallyEquivalentOver (hM : IsCoCartesianFibration (r' ≫ p'))
    {F G : L ⟶ M'} (hF : F ≫ r' = l) (h : AreNaturallyEquivalentOver r' F G)
    (hG : IsCocontinuousLinear.{w} p' l r' G) : IsCocontinuousLinear.{w} p' l r' F := by
  have := hM.1
  obtain ⟨H, H₀, H₁, hH, hi⟩ := h.exists_invertibleTransformation
  have h' : AreNaturallyEquivalentOver (r' ≫ p') F G :=
    areNaturallyEquivalentOver_of_transformation H H₀ H₁
      (by rw [reassoc_of% hH]) hi
  have hFl : IsLinearFunctor p' l r' F :=
    ⟨hF, fun e he => (CatTransfer.isCoCartesianEdge_app_iff hM h' e).2 (hG.1.2 e he)⟩
  obtain ⟨hGl, hGc⟩ := hG.2
  have : Quasicategory (tensoredUnderlying p' r' : SSet.{u}) := quasicategory_fibre _ _
  refine ⟨hFl, hFl, (preservesSmallColimits_iff_of_areNaturallyEquivalent ?_).2 hGc⟩
  exact h'.fibreMap (hF := by rw [← Category.assoc, hF]) (hG := by rw [← Category.assoc, hGl.1]) _

/-- After an equivalence over the base a map preserves the same colimits on a fibre. -/
theorem preservesSmallColimits_fibreMap_comp_iff {S : SSet.{u}} {s : S _⦋0⦌} {F : L ⟶ M}
    {m : M ⟶ M'} {a a' : L ⟶ S} {b : M ⟶ S} {c : M' ⟶ S} (hF : F ≫ b = a) (hm : m ≫ c = b)
    (hFm : (F ≫ m) ≫ c = a') (hμ : IsEquivalence (fibreMap m hm s)) :
    PreservesSmallColimits.{w} (fibreMap (F ≫ m) hFm s) ↔
      PreservesSmallColimits.{w} (fibreMap F hF s) := by
  obtain rfl : a' = a := by rw [← hFm, Category.assoc, hm, hF]
  have e : fibreMap (F ≫ m) hFm s = fibreMap F hF s ≫ fibreMap m hm s :=
    (cancel_mono (fibre c s).ι).1 rfl
  have := hμ.1
  have := hμ.2.1
  rw [e]
  exact ⟨preservesSmallColimits_of_comp hμ,
    fun h => PresentableObj.preservesSmallColimits_comp h hμ.preservesSmallColimits⟩

/-- Before an equivalence over the base a map preserves the same colimits on a fibre. -/
theorem preservesSmallColimits_fibreMap_iff_comp {S : SSet.{u}} {s : S _⦋0⦌} {F : M ⟶ M'}
    {m : L ⟶ M} {a a' : L ⟶ S} {b : M ⟶ S} {c : M' ⟶ S} (hm : m ≫ b = a) (hF : F ≫ c = b)
    (hFm : (m ≫ F) ≫ c = a') (hμ : IsEquivalence (fibreMap m hm s))
    [Quasicategory (fibre c s : SSet.{u})] :
    PreservesSmallColimits.{w} (fibreMap F hF s) ↔
      PreservesSmallColimits.{w} (fibreMap (m ≫ F) hFm s) := by
  obtain rfl : a' = a := by rw [← hFm, Category.assoc, hF, hm]
  have e : fibreMap (m ≫ F) hFm s = fibreMap m hm s ≫ fibreMap F hF s :=
    (cancel_mono (fibre c s).ι).1 rfl
  have := hμ.1
  have := hμ.2.1
  rw [e]
  refine ⟨fun h => PresentableObj.preservesSmallColimits_comp hμ.preservesSmallColimits h,
    fun h => ?_⟩
  obtain ⟨_, _, G, hG, hG'⟩ := id hμ
  have hGe : IsEquivalence G := ⟨‹_›, ‹_›, _, hG'.symm, hG.symm⟩
  have e' := hG'.comp_right (fibreMap F hF s)
  rw [Category.id_comp, Category.assoc] at e'
  exact (preservesSmallColimits_iff_of_areNaturallyEquivalent e').1
    (PresentableObj.preservesSmallColimits_comp hGe.preservesSmallColimits h)

/-- **Linear functors into an equivalent tensored infinity-category.** -/
theorem exists_isEquivalence_cocontinuousLinearFunctors_target {p : T ⟶ NDelta.{u} 1} {l : L ⟶ T}
    {r : M ⟶ T} (hr : IsIsofibration r) (hr' : IsIsofibration r')
    (hM : IsCoCartesianFibration (r ≫ p)) (hM' : IsCoCartesianFibration (r' ≫ p'))
    {t : T ⟶ T'} {m : M ⟶ M'} (ht : IsEquivalence t) (hm : IsEquivalence m) (hp : t ≫ p' = p)
    (w : m ≫ r' = r ≫ t) :
    ∃ e : (cocontinuousLinearFunctors.{w} p l r : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p' (l ≫ t) r' : SSet.{u}), IsEquivalence e := by
  subst hp
  have := quasicategory_nDelta_one.{u}
  have hmp : m ≫ r' ≫ p' = r ≫ t ≫ p' := by rw [reassoc_of% w]
  have := hM.1
  have := hM'.1
  have : InnerFibration (m ≫ r' ≫ p') := hmp ▸ hM.1
  rw [cocontinuousLinearFunctors_eq, cocontinuousLinearFunctors_eq, linearFunctorsOn_eq,
    linearFunctorsOn_eq]
  refine exists_isEquivalence_sectionsWith hr hr' (hm.ihom_map L) (ht.ihom_map L)
    (by rw [← Functor.map_comp, w, Functor.map_comp])
    ((homVertexEquiv L T').symm.injective (by
      rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]))
    (fun F hF => ?_) fun F G h hF hG =>
      IsCocontinuousLinear.of_areNaturallyEquivalentOver hM' hF h hG
  rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply]
  have hlin : IsLinearFunctor (t ≫ p') l r F ↔ IsLinearFunctor p' (l ≫ t) r' (F ≫ m) := by
    refine and_congr ⟨fun h => by rw [Category.assoc, w, reassoc_of% h], fun _ => hF⟩
      (forall_congr' fun e => imp_congr (by rw [Category.assoc]) ?_)
    rw [← hmp]
    exact (isCoCartesianEdge_app_iff hm _).symm
  have hμ : IsEquivalence (fibreMap m hmp (NDelta.pt fun _ => ⦋0⦌)) :=
    (hm.isEquivalenceOver hM hM' hmp).isEquivalence_fibreMap _
  refine and_congr hlin ⟨fun ⟨h, hc⟩ => ⟨hlin.1 h, ?_⟩, fun ⟨h, hc⟩ => ⟨hlin.2 h, ?_⟩⟩
  · exact (preservesSmallColimits_fibreMap_comp_iff _ hmp _ hμ).2 hc
  · exact (preservesSmallColimits_fibreMap_comp_iff _ hmp _ hμ).1 hc

/-- **Linear functors out of an equivalent tensored infinity-category.** -/
theorem exists_isEquivalence_cocontinuousLinearFunctors_source {a : L ⟶ M} {k : M ⟶ T'}
    (hr' : IsIsofibration r') (hL : IsCoCartesianFibration (l ≫ p'))
    (hM : IsCoCartesianFibration (k ≫ p')) (hM' : IsCoCartesianFibration (r' ≫ p'))
    (ha : IsEquivalence a) (w : a ≫ k = l) :
    ∃ e : (cocontinuousLinearFunctors.{w} p' k r' : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p' l r' : SSet.{u}), IsEquivalence e := by
  have := quasicategory_nDelta_one.{u}
  have := hr'.1
  have := hr'.2.1
  have := hM.1
  have := hM'.1
  have hap : a ≫ k ≫ p' = l ≫ p' := by rw [reassoc_of% w]
  rw [cocontinuousLinearFunctors_eq, cocontinuousLinearFunctors_eq, linearFunctorsOn_eq,
    linearFunctorsOn_eq]
  refine exists_isEquivalence_sectionsWith hr' hr' (CatTransfer.isEquivalence_pre ha M')
    (CatTransfer.isEquivalence_pre ha T') (((MonoidalClosed.pre a).naturality r').symm)
    (congrArg (homVertexEquiv L T') w)
    (fun F hF => ?_) fun F G h hF hG =>
      IsCocontinuousLinear.of_areNaturallyEquivalentOver hM' hF h hG
  rw [HigherCat.pre_app_homVertexEquiv, Equiv.symm_apply_apply]
  have hae := ha.isEquivalenceOver hL hM hap
  obtain ⟨-, ha', G, hG, hG', -, hGa⟩ := CatTransfer.exists_inverse_preserving hL hM hae
  have hFp : F ≫ r' ≫ p' = k ≫ p' := by rw [reassoc_of% hF]
  have hlin : IsLinearFunctor p' k r' F ↔ IsLinearFunctor p' l r' (a ≫ F) := by
    refine ⟨fun h => ⟨by rw [Category.assoc, hF, w], fun e he => h.2 _ (ha' e he)⟩,
      fun h => ⟨hF, fun e he => ?_⟩⟩
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := r' ≫ p') F hFp hGa
    rw [Category.id_comp] at h₁
    exact (CatTransfer.isCoCartesianEdge_app_iff hM' h₁ e).1 (h.2 _ (hG' e he))
  have hμ : IsEquivalence (fibreMap a hap (NDelta.pt fun _ => ⦋0⦌)) :=
    have := hL.1
    hae.isEquivalence_fibreMap _
  have : Quasicategory (tensoredUnderlying p' r' : SSet.{u}) := quasicategory_fibre _ _
  refine and_congr hlin ⟨fun ⟨h, hc⟩ => ⟨hlin.1 h, ?_⟩, fun ⟨h, hc⟩ => ⟨hlin.2 h, ?_⟩⟩
  · exact (preservesSmallColimits_fibreMap_iff_comp hap hFp _ hμ).1 hc
  · exact (preservesSmallColimits_fibreMap_iff_comp hap hFp _ hμ).2 hc

/-- **Equivalent left-tensored infinity-categories have equivalent linear endofunctors.** -/
theorem IsLeftTensored.exists_isEquivalence_cocontinuousLinearFunctors {p : T ⟶ NDelta.{u} 1}
    {r : M ⟶ T} (hr : IsLeftTensored p r) (hr' : IsLeftTensored p' r') {t : T ⟶ T'} {m : M ⟶ M'}
    (ht : IsEquivalence t) (hm : IsEquivalence m) (hp : t ≫ p' = p)
    (h : AreNaturallyEquivalentOver p' (m ≫ r') (r ≫ t)) :
    ∃ e : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) ⟶
      (cocontinuousLinearFunctors.{w} p' r' r' : SSet.{u}), IsEquivalence e := by
  obtain ⟨H, H₀, H₁, hH, hi⟩ := h.exists_invertibleTransformation
  obtain ⟨N, N₀, hN, hNi⟩ := hr'.isIsofibration.exists_lift_transformation m H H₀.symm hi
  have hm₁ : IsEquivalence (ι₁ ≫ N) := hm.of_areNaturallyEquivalent ⟨N, N₀, rfl, hNi⟩
  have w : (ι₁ ≫ N) ≫ r' = r ≫ t := by rw [Category.assoc, hN, H₁]
  obtain ⟨e, he⟩ := exists_isEquivalence_cocontinuousLinearFunctors_target.{w} (l := r)
    hr.isIsofibration hr'.isIsofibration hr.isCoCartesianFibration hr'.isCoCartesianFibration ht hm₁
    hp w
  obtain ⟨f, hf⟩ := exists_isEquivalence_cocontinuousLinearFunctors_source.{w} (l := r ≫ t)
    hr'.isIsofibration (by rw [Category.assoc, hp]; exact hr.isCoCartesianFibration)
    hr'.isCoCartesianFibration hr'.isCoCartesianFibration hm₁ w
  obtain ⟨_, _, g, hg, hg'⟩ := id hf
  exact ⟨e ≫ g, he.comp ⟨‹_›, ‹_›, f, hg'.symm, hg.symm⟩⟩

end InfinityCat
