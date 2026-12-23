import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.RestrictionFullyFaithful

/-!
# Linear functors between full parts

Linear functors that carry one full part into another restrict to these parts.  Following the
restrictions by a functor that is defined on the second part only keeps the colimits of linear
functors that are computed on values and that this functor preserves.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_restrictedFunctors`
* `FurtherTheorems.IntegralTransforms.isColimitCocone_restrictedFunctors_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {M N : SSet.QCat.{u}} {r : M.obj ⟶ A}
  {s : N.obj ⟶ A} {P : Set (M.obj _⦋0⦌)} {Q : Set (N.obj _⦋0⦌)}

/-- **Linear functors that carry one full part into another restrict to linear functors between the
parts**, in families. -/
theorem exists_restrictedFunctors (hr : IsCoCartesianFibration (r ≫ p))
    (hP : IsPushforwardClosed (r ≫ p) P) {R : (M.obj ⟶ N.obj) → Prop}
    (hR : ∀ H, IsLinearFunctor p r s H → R H → ∀ x ∈ P, H.app _ x ∈ Q) :
    ∃ T : (linearFunctorsOn p r s R : SSet.{u}) ⟶
        (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
          ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) (fun _ => True) : SSet.{u}),
      T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex N.obj Q).ι =
        Subcomplex.ι _ ≫
          (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app N.obj := by
  let i := (InfinityCat.fullSubcomplex M.obj P).ι
  let j := (InfinityCat.fullSubcomplex N.obj Q).ι
  let f : (linearFunctorsOn p r s R : SSet.{u}) ⟶
      (ihom (InfinityCat.fullSubcomplex M.obj P : SSet.{u})).obj N.obj :=
    Subcomplex.ι _ ≫ (MonoidalClosed.pre i).app N.obj
  have hv : ∀ H : (linearFunctorsOn p r s R : SSet.{u}) _⦋0⦌,
      ∃ H' : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex N.obj Q : SSet.{u}),
      H' ≫ j = i ≫ (homVertexEquiv M.obj N.obj).symm H.1 ∧
        IsLinearFunctor p (i ≫ r) (j ≫ s) H' := fun H =>
    exists_restricted_linearFunctor hr hP (linearFunctorsOn_vertex H).1
      (hR _ (linearFunctorsOn_vertex H).1 (linearFunctorsOn_vertex H).2)
  have hf : ∀ (H : (linearFunctorsOn p r s R : SSet.{u}) _⦋0⦌) (H' : (InfinityCat.fullSubcomplex
      M.obj P : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex N.obj Q : SSet.{u})),
      H' ≫ j = i ≫ (homVertexEquiv M.obj N.obj).symm H.1 →
        ((ihom _).map j).app _ (homVertexEquiv _ _ H') = f.app _ H := fun H H' hH' => by
    refine (congrArg (homVertexEquiv _ _) hH' : _ = _).trans ?_
    exact congrArg (((MonoidalClosed.pre i).app N.obj).app _)
      ((homVertexEquiv M.obj N.obj).apply_symm_apply H.1)
  have hj := (isFullInclusion_infinityCat_fullSubcomplex Q).ihom
    (InfinityCat.fullSubcomplex M.obj P : SSet.{u})
  obtain ⟨g, hg⟩ := hj.exists_lift f fun H => by
    obtain ⟨H', hH', -⟩ := hv H
    exact ⟨homVertexEquiv _ _ H', hf H H' hH'⟩
  refine ⟨Subcomplex.lift g (le_inf (le_inf (range_le_fibre _ _ _ ?_)
    (range_le_fullSubcomplex _ fun H => ?_)) (range_le_fullSubcomplex _ fun _ => trivial)), hg⟩
  · have h : (linearFunctorsOn p r s R).ι ≫ (ihom M.obj).map s =
        SSet.const (homVertexEquiv M.obj A r) := by
      rw [← Subcomplex.homOfLE_ι (show linearFunctorsOn p r s R ≤ fibre ((ihom M.obj).map s)
        (homVertexEquiv M.obj A r) from inf_le_left.trans inf_le_left), Category.assoc,
        fibre_ι_comp, comp_const]
    rw [Functor.map_comp, reassoc_of% hg, Category.assoc, ← NatTrans.naturality, reassoc_of% h,
      const_comp]
    rfl
  · obtain ⟨H', hH', hl⟩ := hv H
    have h : g.app _ H = homVertexEquiv _ _ H' := hj.app_injective
      ((congrArg (fun φ => φ.app _ H) hg).trans (hf H H' hH').symm)
    change IsLinearFunctor p _ _ ((homVertexEquiv _ _).symm (g.app _ H))
    rwa [h, Equiv.symm_apply_apply]

/-- A cocone in the underlying infinity-category of a full part is a colimit cocone when it is one
in the underlying infinity-category of the whole. -/
theorem isColimitCocone_of_comp_underlying (hι : IsLinearFunctor p
      ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) r (InfinityCat.fullSubcomplex M.obj P).ι)
    {L : SSet.{u}}
    {c : L ⊗ Δ[1] ⟶ (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u})}
    {y : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u}) _⦋0⦌}
    (h : IsColimitCocone (c ≫ hι.underlying) (hι.underlying.app _ y)) : IsColimitCocone c y := by
  obtain ⟨θ₀, hθ₀, hθ₀ι⟩ := exists_isIso_fibre_fullSubfamily (r ≫ p) P (NDelta.pt fun _ => ⦋0⦌)
  let θ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u}) ⟶
    (InfinityCat.fullSubcomplex (tensoredUnderlying p r : SSet.{u}) {x | x.1 ∈ P} : SSet.{u}) := θ₀
  have hθ : IsIso θ := hθ₀
  have hθι : θ ≫ (InfinityCat.fullSubcomplex (tensoredUnderlying p r : SSet.{u}) {x | x.1 ∈ P}).ι =
      hι.underlying := by
    rw [← cancel_mono (tensoredUnderlying p r).ι, Category.assoc]
    exact hθ₀ι
  refine (isColimitCocone_comp_iso_iff θ c y).1 (isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_)
  rw [Category.assoc, hθι]
  exact (congrArg (fun φ => IsColimitCocone (c ≫ hι.underlying) (φ.app _ y)) hθι).mpr h

/-- The value of a composite with a linear functor at an object. -/
theorem linearPostcomposition_evalAt {E E' K : SSet.{u}} {t : E ⟶ A} {t' : E' ⟶ A} {k : K ⟶ A}
    {F : E ⟶ E'} (hF : IsLinearFunctor p t t' F) {R : (K ⟶ E) → Prop} {R' : (K ⟶ E') → Prop}
    (hR : ∀ H : K ⟶ E, IsLinearFunctor p k t H → R H → R' (H ≫ F))
    (m : (tensoredUnderlying p k : SSet.{u}) _⦋0⦌) :
    linearPostcomposition hF hR ≫ linearFunctorsUnderlying p k t' R' ≫
        SSet.evalAt (tensoredUnderlying p t' : SSet.{u}) m =
      (linearFunctorsUnderlying p k t R ≫ SSet.evalAt (tensoredUnderlying p t : SSet.{u}) m) ≫
        hF.underlying := by
  rw [← cancel_mono (tensoredUnderlying p t').ι, Category.assoc, linearFunctorsUnderlying_evalAt_ι,
    linearPostcomposition_ι_assoc, InfinityFoundations.map_comp_evalAt]
  have h : hF.underlying ≫ (tensoredUnderlying p t').ι = (tensoredUnderlying p t).ι ≫ F :=
    rfl
  rw [Category.assoc, h]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F)
    (linearFunctorsUnderlying_evalAt_ι (P := R) m).symm).trans (Category.assoc _ _ _))

/-- The values of the restricted functors, in the whole. -/
theorem restrictedFunctors_evalAt {R : (M.obj ⟶ N.obj) → Prop}
    (hι : IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) r
      (InfinityCat.fullSubcomplex M.obj P).ι)
    (hκ : IsLinearFunctor p ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) s
      (InfinityCat.fullSubcomplex N.obj Q).ι)
    {T : (linearFunctorsOn p r s R : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
        ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) (fun _ => True) : SSet.{u})}
    (hT : T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex N.obj Q).ι =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app N.obj)
    (m : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) : SSet.{u}) _⦋0⦌) :
    (T ≫ linearFunctorsUnderlying p _ _ (fun _ => True) ≫ SSet.evalAt _ m) ≫ hκ.underlying =
      linearFunctorsUnderlying p r s R ≫ SSet.evalAt _ (hι.underlying.app _ m) := by
  have h₁ := linearPostcomposition_evalAt (R := fun _ => True) (R' := fun _ => True) hκ
    (fun _ _ _ => trivial) m
  rw [Category.assoc, ← h₁, ← cancel_mono (tensoredUnderlying p s).ι, Category.assoc,
    Category.assoc, linearFunctorsUnderlying_evalAt_ι, linearFunctorsUnderlying_evalAt_ι,
    linearPostcomposition_ι_assoc, reassoc_of% hT, SSet.pre_app_comp_evalAt]
  rfl

/-- **Restricting linear functors and composing with a functor defined on the part keeps the
colimits that are computed on values** and that this functor preserves. -/
theorem isColimitCocone_restrictedFunctors_comp {E L : SSet.{u}} {t : E ⟶ A}
    (hE : IsPresentablyLeftTensored.{w} p t) (hM : IsLeftTensored p r)
    (hN : IsCoCartesianFibration (s ≫ p)) (hP : IsPushforwardClosed (r ≫ p) P)
    (hQ : IsPushforwardClosed (s ≫ p) Q) {R : (M.obj ⟶ N.obj) → Prop}
    {T : (linearFunctorsOn p r s R : SSet.{u}) ⟶
      (linearFunctorsOn p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
        ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) (fun _ => True) : SSet.{u})}
    (hT : T ≫ Subcomplex.ι _ ≫ (ihom _).map (InfinityCat.fullSubcomplex N.obj Q).ι =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (InfinityCat.fullSubcomplex M.obj P).ι).app N.obj)
    {F : (InfinityCat.fullSubcomplex N.obj Q : SSet.{u}) ⟶ E}
    (hF : IsLinearFunctor p ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) t F)
    (hL : ∀ n, Small.{w} (L.obj n)) (hFL : PreservesColimitsOfShape L hF.underlying)
    {h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r s R : SSet.{u})}
    {x : (linearFunctorsOn p r s R : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, IsColimitCocone
      (h ≫ linearFunctorsUnderlying p r s R ≫ SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m)
      ((linearFunctorsUnderlying p r s R ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m).app _ x)) :
    IsColimitCocone (h ≫ T ≫ linearPostcomposition (P' := fun _ => True) hF fun _ _ _ => trivial)
      ((T ≫ linearPostcomposition (P' := fun _ => True) hF fun _ _ _ => trivial).app _ x) := by
  have hι := isLinearFunctor_fullSubcomplex_ι hM.isCoCartesianFibration hP
  have hκ := isLinearFunctor_fullSubcomplex_ι hN hQ
  refine isColimitCocone_restriction_of_evalAt hE hM hP hL (ι₁_comp_comp_eq_const _ hx) fun m => ?_
  let e := T ≫ linearFunctorsUnderlying p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
    ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) (fun _ => True) ≫ SSet.evalAt _ m
  have h₁ : (T ≫ linearPostcomposition (P' := fun _ => True) hF fun _ _ _ => trivial) ≫
      linearFunctorsUnderlying p _ t (fun _ => True) ≫ SSet.evalAt _ m = e ≫ hF.underlying := by
    rw [Category.assoc, linearPostcomposition_evalAt]
    rfl
  have h₂ := restrictedFunctors_evalAt hι hκ hT m
  have hc : IsColimitCocone (h ≫ e) (e.app _ x) := by
    refine isColimitCocone_of_comp_underlying hκ ?_
    rw [Category.assoc]
    exact (congrArg (fun φ => IsColimitCocone (h ≫ φ) (φ.app _ x)) h₂).mpr (hh _)
  rw [Category.assoc]
  exact (congrArg (fun φ => IsColimitCocone (h ≫ φ) (φ.app _ x)) h₁).mpr
    ((Category.assoc h e _).symm ▸ hFL _ _ hc)

end FurtherTheorems.IntegralTransforms
