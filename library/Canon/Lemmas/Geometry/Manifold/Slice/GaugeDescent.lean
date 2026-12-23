/-
Forms that descend to the quotient by a gauge group.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeQuotient
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.Manifold.SubmersionSection

/-!
# Descent of forms to the quotient by a gauge group

Let `q : N → M` present a finite-dimensional manifold `M` as the orbit space of the gauge group `Ω`
of a Banach manifold `N`, by a submersion. Then the retractions give smooth sections of `q`, and a
smooth form on `N` that is invariant under `Ω` and vanishes on the generating directions of `Ω` is
the pull-back of exactly one form on `M`, which is smooth and has the descended differential.

## Main results

* `Manifold.IsGaugeQuotient.exists_section`: the sections.
* `Manifold.IsGaugeQuotient.existsUnique_pullback_eq`: the descended form.
* `Manifold.extDeriv_eq_of_pullback_eq`: its differential.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction L N]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {Ψ : N → V} {q : N → M} {Φ : M → G}

omit [FiniteDimensional ℝ EM] in
/-- A form determined by its pull-back along a surjective submersion has the descended
differential. -/
theorem extDeriv_eq_of_pullback_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    (hq : ContMDiff I J ∞ q) (hsurj : Surjective q) (hd : ∀ z, Surjective (mfderiv I J q z))
    {η : (m : M) → TangentSpace J m [⋀^Fin k]→L[ℝ] W} (hη : IsSmoothForm J η)
    {θ : (m : M) → TangentSpace J m [⋀^Fin (k + 1)]→L[ℝ] W}
    (h : extDeriv I (pullback I J q η) = pullback I J q θ) : extDeriv J η = θ := by
  rw [extDeriv_pullback hη hq] at h
  funext m
  obtain ⟨z, rfl⟩ := hsurj m
  ext w
  choose v hv using fun i => hd z (w i)
  have h2 := congrArg (fun α : (z : N) → TangentSpace I z [⋀^Fin (k + 1)]→L[ℝ] W => α z v) h
  simp only [pullback_apply] at h2
  rwa [show (fun i => mfderiv I J q z (v i)) = w from funext hv] at h2

namespace IsGaugeQuotient

variable (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
  (hq : ContMDiff I J ∞ q) (hd : ∀ z, Surjective (mfderiv I J q z)) [I.Boundaryless]
include hQ h hq hd

/-- **The sections.** The retractions are smooth sections of a submersion to the orbit space. -/
theorem exists_section (i : ι) :
    ∃ s : M → N, ContMDiffOn J I ∞ s (Φ ⁻¹' U i) ∧
      ∀ z, q z ∈ Φ ⁻¹' U i → s (q z) = (g i (Ψ z))⁻¹ • z := by
  have hc := hQ.isRetractionCover h
  set r : N → N := fun z => (g i (Ψ z))⁻¹ • z
  set p : M → N := surjInv hc.isOpenQuotientMap.surjective
  have hp : ∀ m, q (p m) = m := surjInv_eq hc.isOpenQuotientMap.surjective
  refine ⟨fun m => r (p m), fun m hm => ContMDiffAt.contMDiffWithinAt ?_,
    fun z hz => hc.retraction_eq i _ _ (hp _) (by rwa [hp])⟩
  obtain ⟨t, ht, hts, htr⟩ := exists_contMDiffAt_section_of_finiteDimensional hq (hd (p m))
  rw [hp] at ht hts htr
  have hmem : q (p m) ∈ Φ ⁻¹' U i := by rwa [hp]
  have hr : ContMDiffAt I I ∞ r (t m) :=
    (hc.contMDiffOn i).contMDiffAt ((hc.isOpen_preimage i).mem_nhds (ht ▸ hmem))
  refine (hr.comp m hts.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [htr, (hc.isOpen i).mem_nhds hm] with y hy hyU
  exact hc.retraction_eq i _ _ ((hp y).trans hy.symm) (by rwa [hp])

/-- **The descended form.** A smooth form that is invariant under `Ω` and vanishes on the
velocities in `ker d(ev)` of the action, where `ev` is a map trivial on `Ω`, is the pull-back of
exactly one form, and that one is smooth. -/
theorem existsUnique_pullback_eq {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace HK G'] [One G'] {ev : L → G'}
    (hev : MDifferentiableAt IL IK ev 1) (hΩ : ∀ u ∈ Ω, ev u = 1)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    {β : (z : N) → TangentSpace I z [⋀^Fin k]→L[ℝ] W} (hβ : IsSmoothForm I β)
    (hinv : ∀ u ∈ Ω, pullback I I (fun z : N => u • z) β = β)
    (hhor : ∀ z (ξ : TangentSpace IL (1 : L)) (v : Fin k → TangentSpace I z),
      mfderiv IL IK ev 1 ξ = 0 →
      (∃ j, v j = mfderiv IL I (fun u : L => u • z) 1 ξ) → β z v = 0) :
    ∃ η : (m : M) → TangentSpace J m [⋀^Fin k]→L[ℝ] W,
      IsSmoothForm J η ∧ pullback I J q η = β ∧
      ∀ η', pullback I J q η' = β → η' = η := by
  have hsurj := hQ.isOpenQuotientMap.surjective
  obtain ⟨η, hη⟩ := exists_pullback_eq_of_basic (hq.mdifferentiable (by simp)) hsurj hd (α := β)
    (fun z v ⟨j, hj⟩ => by
      obtain ⟨c, hcd, hc₁, hcΩ, hcv⟩ :=
        hQ.exists_generator hq h (hQ.exists_section h hq hd) (v := v j) hj
      refine hhor z (mfderiv I IL c z (v j)) v ?_ ⟨j, hcv.symm⟩
      have h1 := mfderiv_comp_apply_of_eq (g := ev) (f := c) z hev hcd hc₁ (v j)
      have h2 : ev ∘ c =ᶠ[𝓝 z] fun _ => (1 : G') := by
        filter_upwards [hcΩ] with w hw
        exact hΩ _ hw
      rw [h2.mfderiv_eq, mfderiv_const] at h1
      exact h1.symm.trans rfl)
    (fun a b hab => by
      obtain ⟨u, hu, hub⟩ := (hQ.apply_eq_iff a b).1 hab
      refine ⟨fun z => u • z, ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk
        contMDiff_id)).mdifferentiable (by simp)) a, hub,
        Eventually.of_forall fun z => hQ.apply_smul hu z, congrFun (hinv u hu) a⟩)
  refine ⟨η, isSmoothForm_of_pullback_section (fun z => (hq.mdifferentiable (by simp)) z)
    (fun m => ?_) (hη ▸ hβ), hη, fun η' hη' => funext fun m => ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj m
    obtain ⟨t, -, hts, htr⟩ := exists_contMDiffAt_section_of_finiteDimensional hq (hd z)
    exact ⟨t, hts, htr⟩
  · obtain ⟨z, rfl⟩ := hsurj m
    ext w
    choose v hv using fun i => hd z (w i)
    have h2 := congrArg (fun α : (z : N) → TangentSpace I z [⋀^Fin k]→L[ℝ] W => α z v)
      (hη'.trans hη.symm)
    simp only [pullback_apply] at h2
    rwa [show (fun i => mfderiv I J q z (v i)) = w from funext hv] at h2

end IsGaugeQuotient

end Manifold
