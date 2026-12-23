import Canon.Lemmas.GaugeAnalysis.Marking.RotationMatrices
import Canon.Lemmas.GaugeAnalysis.Marking.Sections

/-!
# Isomorphisms of bundles glued from local ones

* `GaugeAnalysis.Marking.glue_algebra`: the algebra that makes the glued isomorphism independent of
  the section.
* `GaugeAnalysis.Marking.contMDiffAt_mul`: products of smooth maps to the endomorphisms of the fibre
  are smooth.
* `GaugeAnalysis.Marking.exists_isBundleIso_of_sections`: gluing of local isomorphisms. Rotations on a
  cover by sections that conjugate the changes of frames of `P` to those of `Q` are the values of
  an isomorphism of bundles.
-/

open scoped Manifold ContDiff Topology Ring
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {κ : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The algebra that makes the glued isomorphism independent of the section. -/
theorem glue_algebra {R : Type*} [Monoid R] {qia qib qab hb pbi ha pab pai : R}
    (hq : qib = qia * qab) (hp : pai = pab * pbi) (hc : ha * pab = qab * hb) :
    qia * ha * pai = qib * hb * pbi := by
  rw [hq, hp, ← mul_assoc, mul_assoc qia ha, hc]
  simp only [mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Products of smooth maps to the endomorphisms of the fibre are smooth. -/
theorem contMDiffAt_mul {f g : M → End3} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, End3) ∞ f p)
    (hg : ContMDiffAt I 𝓘(ℝ, End3) ∞ g p) :
    ContMDiffAt I 𝓘(ℝ, End3) ∞ (fun q => f q * g q) p :=
  ContMDiffAt.clm_comp hf hg

/-- **Gluing of local isomorphisms.**  Rotations on a cover by sections that conjugate the changes
of frames of `P` to those of `Q` are the values of an isomorphism of bundles. -/
theorem exists_isBundleIso_of_sections {P Q : BifoldBundle A} (s : κ → ChartSection A)
    {V : κ → Set M} (hV : ∀ a, IsOpen (V a)) (hVs : ∀ a, V a ⊆ (s a).baseSet)
    (hcov : ∀ p, ∃ a, p ∈ V a) (h : κ → M → End3)
    (hrot : ∀ a, ∀ p ∈ V a, IsRotation (h a p))
    (hsm : ∀ a, ∀ p ∈ V a, ContMDiffAt I 𝓘(ℝ, End3) ∞ (h a) p)
    (hconj : ∀ a b, ∀ p ∈ V a, p ∈ V b →
      h a p * cocycle P (s a) (s b) p = cocycle Q (s a) (s b) p * h b p) :
    ∃ τ, P.IsBundleIso Q τ ∧ ∀ a, ∀ p ∈ V a, τ (s a).index ((s a).toFun p) = h a p := by
  choose c hc using hcov
  -- the value in any section
  let val : A.Index → Coord n → κ → End3 := fun i x a =>
    Q.transition (s a).index i ((s a).toFun (A.chart i x)) x * h a (A.chart i x) *
      P.transition i (s a).index x ((s a).toFun (A.chart i x))
  have hval : ∀ i, ∀ x ∈ A.domain i, ∀ a b, A.chart i x ∈ V a → A.chart i x ∈ V b →
      val i x a = val i x b := by
    intro i x hx a b ha hb
    have hxr := isRegularPoint_of_mem_domain hx
    have hca := (s a).chart_toFun _ (hVs a ha)
    have hcb := (s b).chart_toFun _ (hVs b hb)
    exact glue_algebra
      (Q.transition_comp _ _ _ _ _ _ ((s b).isRegularPoint (hVs b hb))
        ((s a).isRegularPoint (hVs a ha)) hxr (by rw [hcb, hca]) hca).symm
      (P.transition_comp _ _ _ _ _ _ hxr ((s b).isRegularPoint (hVs b hb))
        ((s a).isRegularPoint (hVs a ha)) hcb.symm (by rw [hcb, hca])).symm
      (hconj a b _ ha hb)
  refine ⟨fun i x => val i x (c (A.chart i x)), ⟨fun i => ?_, fun i x hx => ?_,
    fun i j x y hx hy hxy => ?_⟩, fun a p hp => ?_⟩
  · intro x hx
    obtain ⟨σ, hσi, hxσ, hσx, W, hW, -, hWσ⟩ := exists_injOn_chartSection i hx
    subst hσi
    set a := c (A.chart σ.index x)
    have hpa := hc (A.chart σ.index x)
    have hev1 : ∀ᶠ r in 𝓝 x, A.chart σ.index r ∈ V a :=
      ((A.continuousOn_chart σ.index).continuousAt ((A.isOpen_domain σ.index).mem_nhds hx))
        |>.preimage_mem_nhds ((hV a).mem_nhds hpa)
    have hg : ContMDiffAt I 𝓘(ℝ, End3) ∞
        (fun q => cocycle Q σ (s a) q * h a q * cocycle P (s a) σ q) (A.chart σ.index x) :=
      contMDiffAt_mul (contMDiffAt_mul (contMDiffAt_cocycle hxσ (hVs a hpa)) (hsm a _ hpa))
        (contMDiffAt_cocycle (hVs a hpa) hxσ)
    refine (contMDiffAt_iff_contDiffAt.1 ((hg.comp x
      (A.contMDiffAt_chart σ.index x hx (isFree_of_mem_domain hx))).congr_of_eventuallyEq
        ?_)).contDiffWithinAt
    filter_upwards [hW, hev1, (A.isOpen_domain σ.index).mem_nhds hx] with r hrW hra hrd
    show val σ.index r (c (A.chart σ.index r)) = _
    rw [hval _ r hrd _ a (hc _) hra]
    simp only [val, cocycle, Function.comp_apply, (hWσ r hrW).2]
  · have ha := hc (A.chart i x)
    have hca := (s (c (A.chart i x))).chart_toFun _ (hVs _ ha)
    have hr : ∀ {u v : End3}, IsRotation u → IsRotation v → IsRotation (u * v) := fun hu hv =>
      isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 hu).mul (isRotation_iff_isRot.1 hv))
    exact hr (hr (Q.isRotation _ _ _ _ ((s _).isRegularPoint (hVs _ ha))
        (isRegularPoint_of_mem_domain hx) hca) (hrot _ _ ha))
      (P.isRotation _ _ _ _ (isRegularPoint_of_mem_domain hx) ((s _).isRegularPoint (hVs _ ha))
        hca.symm)
  · show Q.transition i j x y * val i x (c (A.chart i x)) =
      val j y (c (A.chart j y)) * P.transition i j x y
    rw [← hxy]
    simp only [val, ← hxy]
    set a := c (A.chart i x)
    have ha := (s a).isRegularPoint (hVs a (hc (A.chart i x)))
    have hca := (s a).chart_toFun _ (hVs a (hc (A.chart i x)))
    rw [← mul_assoc, ← mul_assoc, Q.transition_comp _ _ _ _ _ _ ha hx hy hca hxy,
      mul_assoc (Q.transition (s a).index j _ y * _),
      P.transition_comp _ _ _ _ _ _ hx hy ha hxy (by rw [← hxy, hca])]
  · have hp' := hVs a hp
    show val _ _ (c (A.chart (s a).index ((s a).toFun p))) = h a p
    rw [hval _ _ ((s a).mapsTo hp') _ a (hc _) (by rwa [(s a).chart_toFun p hp'])]
    simp only [val, (s a).chart_toFun p hp', P.transition_self _ _ ((s a).isRegularPoint hp'),
      Q.transition_self _ _ ((s a).isRegularPoint hp'), one_mul, mul_one]

end GaugeAnalysis.Marking

end
