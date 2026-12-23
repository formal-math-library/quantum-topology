import Canon.Lemmas.InfinityCat.LinearTransform.Restriction
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullInclusions
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# Linear functors over a part of the scalars

Let `i : A' ⟶ A` be a monomorphism of monoidal infinity-categories, `N` tensored over `A` and
`R : N' ⟶ N` a full inclusion of an infinity-category tensored over `A'`.  The functors to `N'` that
are linear over `A'` are a full part of the functors to `N` that are linear over `A`.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_transportedFunctors`
* `FurtherTheorems.IntegralTransforms.exists_transportedFunctors_app_eq`
* `FurtherTheorems.IntegralTransforms.isIso_transportedFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A A' M' N N' K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {i : A' ⟶ A}
  {r' : M' ⟶ A'} {s : N ⟶ A} {s' : N' ⟶ A'} {k : K ⟶ A} {R : N' ⟶ N} {θ : M' ≅ K}

/-- The linear functors lie over the map of their source. -/
theorem linearFunctorsOn_ι_map (Q : (M' ⟶ N') → Prop) :
    (linearFunctorsOn p' r' s' Q).ι ≫ (ihom M').map s' = SSet.const (homVertexEquiv M' A' r') := by
  rw [← Subcomplex.homOfLE_ι (show linearFunctorsOn p' r' s' Q ≤ fibre ((ihom M').map s')
    (homVertexEquiv M' A' r') from inf_le_left.trans inf_le_left), Category.assoc,
    fibre_ι_comp, comp_const]

/-- A linear functor over a part of the scalars, as one over all of them. -/
theorem isLinearFunctor_transported (hi : i ≫ p = p') (hRs : R ≫ s = s' ≫ i)
    (hRc : ∀ e, IsCoCartesianEdge (s' ≫ p') e → IsCoCartesianEdge (s ≫ p) (R.app _ e))
    (hθ : θ.hom ≫ k = r' ≫ i) {F : M' ⟶ N'} (hF : IsLinearFunctor p' r' s' F) :
    IsLinearFunctor p k s (θ.inv ≫ F ≫ R) := by
  refine ⟨?_, fun e he => hRc _ (hF.2 _ ?_)⟩
  · rw [Category.assoc, Category.assoc, hRs, reassoc_of% hF.1, Iso.inv_comp_eq, hθ]
  · refine (SatakeTheory.isCoCartesianEdge_iff_of_iso θ.symm (.refl _) ?_ e).2 he
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← hi, ← reassoc_of% hθ, Iso.refl_hom, Category.comp_id]

/-- **Linear functors over a part of the scalars are a full part of those over all of them.** -/
theorem exists_transportedFunctors [Mono i] (hi : i ≫ p = p') (hR : IsFullInclusion R)
    (hRs : R ≫ s = s' ≫ i)
    (hRc : ∀ e, IsCoCartesianEdge (s' ≫ p') e → IsCoCartesianEdge (s ≫ p) (R.app _ e))
    (hθ : θ.hom ≫ k = r' ≫ i) (Q : (M' ⟶ N') → Prop) :
    ∃ J : (linearFunctorsOn p' r' s' Q : SSet.{u}) ⟶
        (linearFunctorsOn p k s (fun _ => True) : SSet.{u}),
      IsFullInclusion J ∧ J ≫ Subcomplex.ι _ =
        Subcomplex.ι _ ≫ (ihom M').map R ≫ (MonoidalClosed.pre θ.inv).app N := by
  let L := linearFunctorsOn p' r' s' Q
  let f : (L : SSet.{u}) ⟶ (ihom K).obj N :=
    L.ι ≫ (ihom M').map R ≫ (MonoidalClosed.pre θ.inv).app N
  have hs : L.ι ≫ (ihom M').map s' = SSet.const (homVertexEquiv M' A' r') :=
    linearFunctorsOn_ι_map Q
  have hpre : ∀ {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z),
      ((MonoidalClosed.pre a).app Z).app _ (homVertexEquiv Y Z b) = homVertexEquiv X Z (a ≫ b) :=
    fun _ _ => rfl
  have hf : ∀ x : (L : SSet.{u}) _⦋0⦌, f.app _ x =
      homVertexEquiv K N (θ.inv ≫ (homVertexEquiv M' N').symm x.1 ≫ R) := fun x =>
    (congrArg ((((ihom M').map R ≫ (MonoidalClosed.pre θ.inv).app N).app _))
      ((homVertexEquiv M' N').apply_symm_apply x.1)).symm
  have hinv : (MonoidalClosed.pre θ.inv).app N ≫ (MonoidalClosed.pre θ.hom).app N = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, θ.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  have hle : Subcomplex.range f ≤ linearFunctorsOn p k s (fun _ => True) := by
    refine le_inf (le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun x => ?_))
      (range_le_fullSubcomplex _ fun _ => trivial)
    · rw [Category.assoc, Category.assoc, ← NatTrans.naturality, ← Functor.map_comp_assoc, hRs,
        Functor.map_comp_assoc, reassoc_of% hs, const_comp]
      refine congrArg SSet.const ((hpre θ.inv (r' ≫ i)).trans (congrArg _ ?_))
      rw [← hθ, θ.inv_hom_id_assoc]
    · change IsLinearFunctor p k s ((homVertexEquiv K N).symm (f.app _ x))
      rw [hf, Equiv.symm_apply_apply]
      exact isLinearFunctor_transported hi hRs hRc hθ (linearFunctorsOn_vertex x).1
  have hRi := hR.ihom M'
  have hRm := hRi.mono
  refine ⟨Subcomplex.lift f hle, ⟨?_, fun {T} g hg => ?_⟩, Subcomplex.lift_ι f hle⟩
  · have h : IsIso ((MonoidalClosed.pre θ.inv).app N) := ⟨(MonoidalClosed.pre θ.hom).app N, hinv, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, θ.inv_hom_id, MonoidalClosed.pre_id]
      rfl⟩
    have : Mono (Subcomplex.lift f hle ≫ Subcomplex.ι _) := by
      rw [Subcomplex.lift_ι]
      infer_instance
    exact mono_of_mono _ (Subcomplex.ι _)
  · have hgk : g ≫ (linearFunctorsOn p k s fun _ => True).ι ≫ (ihom K).map s =
        SSet.const (homVertexEquiv K A k) := by
      rw [linearFunctorsOn_ι_map, comp_const]
    have hx : ∀ t : T _⦋0⦌, ∃ x : (L : SSet.{u}) _⦋0⦌, ((ihom M').map R).app _ x.1 =
        (g ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre θ.hom).app N).app _ t := fun t => by
      obtain ⟨x, hx⟩ := hg t
      have h₁ : f.app _ x = (g.app _ t).1 := congrArg Subtype.val hx
      exact ⟨x, (congrArg (fun φ => φ.app _ (((ihom M').map R).app _ x.1)) hinv).symm.trans
        (congrArg (((MonoidalClosed.pre θ.hom).app N).app _) h₁)⟩
    obtain ⟨h, hh⟩ := hRi.exists_lift (g ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre θ.hom).app N)
      fun t => ⟨_, (hx t).choose_spec⟩
    have hv : ∀ t : T _⦋0⦌, ∃ x : (L : SSet.{u}) _⦋0⦌, x.1 = h.app _ t := fun t => by
      obtain ⟨x, hx⟩ := hx t
      exact ⟨x, hRi.app_injective (hx.trans (congrArg (fun φ => φ.app _ t) hh).symm)⟩
    have hhL : Subcomplex.range h ≤ L := by
      refine le_inf (le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_))
        (range_le_fullSubcomplex _ fun t => ?_)
      · rw [← cancel_mono ((ihom M').map i), Category.assoc, ← Functor.map_comp, ← hRs,
          Functor.map_comp, reassoc_of% hh, ← NatTrans.naturality, reassoc_of% hgk, const_comp,
          const_comp, hpre, hθ]
        rfl
      · obtain ⟨x, hx⟩ := hv t
        exact hx ▸ (linearFunctorsOn_vertex x).1
      · obtain ⟨x, hx⟩ := hv t
        exact hx ▸ (linearFunctorsOn_vertex x).2
    refine ⟨Subcomplex.lift h hhL, (cancel_mono (Subcomplex.ι _)).1 ?_⟩
    have hinv' : (MonoidalClosed.pre θ.hom).app N ≫ (MonoidalClosed.pre θ.inv).app N = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, θ.inv_hom_id, MonoidalClosed.pre_id]
      rfl
    rw [Category.assoc, Subcomplex.lift_ι f hle]
    change Subcomplex.lift h hhL ≫ L.ι ≫ _ = _
    rw [Subcomplex.lift_ι_assoc, reassoc_of% hh, hinv', Category.comp_id]

/-- The linear functors over all scalars that come from such functors. -/
theorem exists_transportedFunctors_app_eq {Q : (M' ⟶ N') → Prop}
    {J : (linearFunctorsOn p' r' s' Q : SSet.{u}) ⟶
      (linearFunctorsOn p k s (fun _ => True) : SSet.{u})}
    (hJ : J ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (ihom M').map R ≫ (MonoidalClosed.pre θ.inv).app N)
    {F : M' ⟶ N'} (hF : IsLinearFunctor p' r' s' F) (hQ : Q F)
    {x : (linearFunctorsOn p k s (fun _ => True) : SSet.{u}) _⦋0⦌}
    (hx : F ≫ R = θ.hom ≫ (homVertexEquiv K N).symm x.1) : ∃ y, J.app _ y = x := by
  let y : (linearFunctorsOn p' r' s' Q : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv M' N' F, (vertex_mem_linearFunctors_iff _).2 (by rwa [Equiv.symm_apply_apply]),
      (vertex_mem_fullSubcomplex_iff _).2 (by rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply])⟩
  refine ⟨y, Subtype.ext ((congrArg (fun φ => φ.app _ y) hJ).trans ?_)⟩
  refine Eq.trans (b := homVertexEquiv K N (θ.inv ≫ F ≫ R)) rfl ?_
  rw [hx, θ.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- If `N'` is the restriction of `N` to the scalars in `A'`, then all linear functors over `A` come
from linear functors over `A'`. -/
theorem isIso_transportedFunctors (hi : i ≫ p = p') (hR : IsFullInclusion R)
    (sq : IsPullback R s' s i) (hθ : θ.hom ≫ k = r' ≫ i)
    {J : (linearFunctorsOn p' r' s' (fun _ => True) : SSet.{u}) ⟶
      (linearFunctorsOn p k s (fun _ => True) : SSet.{u})} (hJ : IsFullInclusion J)
    (hJι : J ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (ihom M').map R ≫ (MonoidalClosed.pre θ.inv).app N) : IsIso J := by
  refine isIso_of_isFullInclusion hJ fun x => ?_
  obtain ⟨hx, -⟩ := linearFunctorsOn_vertex x
  let F := sq.lift (θ.hom ≫ (homVertexEquiv K N).symm x.1) r' (by rw [Category.assoc, hx.1, hθ])
  have hF : F ≫ R = θ.hom ≫ (homVertexEquiv K N).symm x.1 := sq.lift_fst _ _ _
  refine exists_transportedFunctors_app_eq hJι (F := F) ⟨sq.lift_snd _ _ _, fun e he => ?_⟩ trivial
    hF
  have h := isCoCartesianEdge_of_isFullInclusion hR (p := s ≫ p) (e := F.app _ e) ?_
  · rwa [reassoc_of% sq.w, hi] at h
  · refine (congrArg (fun φ => IsCoCartesianEdge _ (φ.app _ e)) hF).mpr (hx.2 _ ?_)
    refine (SatakeTheory.isCoCartesianEdge_iff_of_iso θ (.refl _) ?_ e).2 he
    rw [reassoc_of% hθ, hi, Iso.refl_hom, Category.comp_id]

end FurtherTheorems.IntegralTransforms
