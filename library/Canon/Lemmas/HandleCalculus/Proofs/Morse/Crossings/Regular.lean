/-
A small translation makes the crossings of a moving link with fixed circles transverse.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Push
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transverse crossings by a translation

The track of a core under an isotopy, read in the normal planes of the tubes of the fixed circles,
is a map of a surface to the plane.  By Sard's theorem arbitrarily small values are regular; a
push by such a value makes every crossing of the track with the circles transverse.

## Main results

* `HandleCalculus.Cerf.IsTransverseCrossing`.
* `HandleCalculus.Cerf.exists_family_transverse`.
-/

noncomputable section

open Set Filter Metric Function Real MeasureTheory
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

/-- The track of the core `i` crosses the circle `a` transversely at the time and the parameter
`p`: in coordinates of the tube of the circle the normal part has bijective derivative. -/
def IsTransverseCrossing (τ : Fin k → ℝ × ℂ → N) (K : ℝ → Fin m → ℝ × ℂ → N) (i : Fin m) (a : Fin k)
    (p : ℝ × ℝ) : Prop :=
  ∃ γ : ℝ × ℝ → ℝ × ℂ, ContDiffAt ℝ ∞ γ p ∧ (γ p).2 = 0 ∧
    (∀ᶠ q in 𝓝 p, τ a (γ q) = K q.1 i (q.2, 0)) ∧
    Bijective (fderiv ℝ (fun q => (γ q).2) p)

/-- The cut-off which is `1` on the unit disc of every normal plane. -/
def unitCutoff (_ : Fin k) (q : ℝ × ℂ) : ℝ := smoothTransition (2 - ‖q.2‖ ^ 2)

/-- It is a cut-off. -/
theorem isTubeCutoff_unitCutoff : IsTubeCutoff (unitCutoff (k := k)) where
  contDiff _ := smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd))
  periodic _ _ _ := rfl
  exists_radius := by
    refine ⟨2, fun a q h => not_lt.1 fun h' => h (smoothTransition.zero_of_nonpos ?_)⟩
    nlinarith

/-- On the unit disc it is `1`. -/
theorem unitCutoff_eq_one (a : Fin k) {q : ℝ × ℂ} (h : ‖q.2‖ ≤ 1) : unitCutoff a q = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg q.2])

omit [IsManifold (𝓡 3) ∞ N] in
/-- The track of a core is smooth. -/
theorem contMDiff_coreTrack {K : ℝ → Fin m → ℝ × ℂ → N} {i : Fin m}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => K p.1 i (p.2, 0) :=
  hK.comp (contDiff_fst.contMDiff.prodMk (contDiff_snd.contMDiff.prodMk contMDiff_const))

/-- A smooth map of a vector space into a product of the line and the plane has a derivative. -/
theorem contDiffAt_of_contMDiffAt_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℂ} {x : E} (h : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ f x) :
    ContDiffAt ℝ ∞ f x := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt

/-- The normal part of the track, in the tube of the circle `a`, where there is one. -/
def normalPart {X : Type*} (τ : Fin k → ℝ × ℂ → X) (f : ℝ × ℝ → X) (a : Fin k) (p : ℝ × ℝ) : ℂ :=
  Classical.epsilon fun z => ∃ t, τ a (t, z) = f p

omit [IsManifold (𝓡 3) ∞ N] in
/-- The normal part is that of any coordinates. -/
theorem normalPart_eq (hτ : IsTubes τ) {f : ℝ × ℝ → N} {a : Fin k} {p : ℝ × ℝ} {q : ℝ × ℂ}
    (h : τ a q = f p) : normalPart τ f a p = q.2 := by
  obtain ⟨t, ht⟩ := Classical.epsilon_spec (p := fun z => ∃ t, τ a (t, z) = f p) ⟨q.2, q.1, h⟩
  exact (hτ.injective a a _ _ _ _ (ht.trans h.symm)).2.1

/-- The values at which the normal part of the track is critical form a null set. -/
theorem addHaar_criticalValues (hτ : IsTubes τ) {f : ℝ × ℝ → N}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f) (a : Fin k) :
    volume (normalPart τ f a '' {p | (∃ q, τ a q = f p) ∧
      ¬Bijective (fderiv ℝ (normalPart τ f a) p)}) = 0 := by
  set z := normalPart τ f a
  set e := Complex.equivRealProdCLM
  set S := e ⁻¹' {p | (∃ q, τ a q = f p) ∧ ¬Bijective (fderiv ℝ z p)}
  have hd : ∀ x ∈ S, HasFDerivWithinAt (z ∘ e)
      ((fderiv ℝ z (e x)).comp (e : ℂ →L[ℝ] ℝ × ℝ)) S x := by
    rintro x ⟨⟨q, hq⟩, -⟩
    obtain ⟨γ, hγ, -, hev⟩ := hτ.exists_coord hf (y := e x) hq.symm
    replace hγ := hγ.self_of_nhds
    have hz : z =ᶠ[𝓝 (e x)] fun p => (γ p).2 := hev.mono fun p hp => normalPart_eq hτ hp
    have hzd : DifferentiableAt ℝ z (e x) :=
      (((contDiffAt_of_contMDiffAt_prod hγ).snd.differentiableAt (by simp))).congr_of_eventuallyEq hz
    exact (hzd.hasFDerivAt.comp x e.hasFDerivAt).hasFDerivWithinAt
  have hdet : ∀ x ∈ S, ((fderiv ℝ z (e x)).comp (e : ℂ →L[ℝ] ℝ × ℝ)).det = 0 := by
    rintro x ⟨-, hx⟩
    by_contra hne
    refine hx ?_
    have hb : Bijective ((fderiv ℝ z (e x)).comp (e : ℂ →L[ℝ] ℝ × ℝ)) :=
      (LinearMap.equivOfDetNeZero _ hne).bijective
    rw [ContinuousLinearMap.coe_comp] at hb
    exact (Bijective.of_comp_iff _ e.bijective).1 hb
  have h0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hd hdet
  rw [image_comp] at h0
  rwa [show e '' S = _ from image_preimage_eq _ e.surjective] at h0

variable [T2Space N]

/-- A link moving from a position off the circles to another is joined, at its ends, to one whose
crossings with the circles are all transverse. -/
theorem exists_family_transverse (hτ : IsTubes τ) {K : ℝ → Fin m → ℝ × ℂ → N}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (K u))
    (hoff : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, K u i (s, 0) ≠ τ a (t, 0)) :
    ∃ K' : ℝ → Fin m → ℝ × ℂ → N,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => K' q.1 i q.2) ∧
      (∀ u i t w, K' u i (t + 2 * π, w) = K' u i (t, w)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCores (K' u)) ∧
      (∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, K' u i (s, 0) ≠ τ a (t, 0)) ∧
      (∀ u ∈ ({0, 1} : Set ℝ), IsGermJoined τ (K u) (K' u)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K' u i (s, 0) = τ a (t, 0) →
        IsTransverseCrossing τ K' i a (u, s) := by
  have hχ := isTubeCutoff_unitCutoff (k := k)
  -- the pushed family
  set G : ℂ × ℝ → Fin m → ℝ × ℂ → N :=
    fun wu i p => push τ unitCutoff (0, -wu.1) (K wu.2 i p)
  have hG : ∀ i, ContMDiff (𝓘(ℝ, ℂ × ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : (ℂ × ℝ) × ℝ × ℂ => G q.1 i q.2 := fun i =>
    contMDiff_push_comp hτ hχ
      (contMDiff_const.prodMk (contDiff_fst.neg.contMDiff.comp contMDiff_fst))
      ((hK i).comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hGper : ∀ wu i t w, G wu i (t + 2 * π, w) = G wu i (t, w) := fun wu i t w => by
    simp only [G, hper]
  have hG0 : ∀ u i p, G (0, u) i p = K u i p := fun u i p => by
    show push τ unitCutoff ((0 : ℝ), -(0 : ℂ)) _ = _
    rw [neg_zero, show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, push_zero hτ hχ]
  obtain ⟨U, hU, hSU, hUc⟩ := exists_isCores hG hGper
    ((isCompact_singleton (x := (0 : ℂ))).prod isCompact_Icc) (by
      rintro ⟨w, u⟩ ⟨rfl : w = 0, hu⟩
      convert hcores u hu using 1
      funext i p
      exact hG0 u i p)
  obtain ⟨V, hV, hSV, r, hr, hVoff⟩ := exists_radius_off (τ := τ)
    (fun a => (hτ.contMDiff a).continuous.comp (continuous_id.prodMk continuous_const))
    (fun a t => hτ.periodic a t 0) (fun i => (hG i).continuous) hGper
    ((isCompact_singleton (x := (0 : ℂ))).prod (toFinite ({0, 1} : Set ℝ)).isCompact) (by
      rintro ⟨w, u⟩ ⟨rfl : w = 0, hu⟩ i a s t
      rw [hG0]
      exact hoff u hu i a s t)
  obtain ⟨A, B, hA, -, hA0, hB, hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU hSU
  obtain ⟨A', B', hA', -, hA'0, hB', hA'B⟩ :=
    generalized_tube_lemma isCompact_singleton (toFinite ({0, 1} : Set ℝ)).isCompact hV hSV
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hA.mem_nhds (hA0 rfl)) (hA'.mem_nhds (hA'0 rfl)))
  -- a small regular value
  obtain ⟨w, hwr, hwreg⟩ : ∃ w ∈ ball (0 : ℂ) (min ρ 1), ∀ i a,
      w ∉ normalPart τ (fun p : ℝ × ℝ => K p.1 i (p.2, 0)) a ''
        {p | (∃ q, τ a q = K p.1 i (p.2, 0)) ∧
          ¬Bijective (fderiv ℝ (normalPart τ (fun p : ℝ × ℝ => K p.1 i (p.2, 0)) a) p)} := by
    by_contra! h
    have hnull : volume (ball (0 : ℂ) (min ρ 1)) = 0 := measure_mono_null
      (fun w hw => mem_iUnion₂.2 (h w hw))
      (measure_iUnion_null fun i => measure_iUnion_null fun a =>
        addHaar_criticalValues hτ (contMDiff_coreTrack (hK i)) a)
    exact (measure_ball_pos volume (0 : ℂ) (lt_min hρ one_pos)).ne' hnull
  have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hwr).trans_le (min_le_right _ _)
  have hwρ : w ∈ ball (0 : ℂ) ρ := ball_subset_ball (min_le_left _ _) hwr
  refine ⟨fun u => G (w, u), fun i => (hG i).comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun u => hGper _, fun u hu => hUc _ (hAB (mk_mem_prod (hρA hwρ).1 (hB hu))),
    fun u hu i a s t => hVoff _ (hA'B (mk_mem_prod (hρA hwρ).2 (hB' hu))) i a s t 0
      (mem_ball_self hr), fun u hu => ?_, fun u hu i a s t he => ?_⟩
  · have hmem : ∀ v ∈ Icc (0 : ℝ) 1, v • w ∈ ball (0 : ℂ) ρ := fun v hv => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hv.2).trans_lt (mem_ball_zero_iff.1 hwρ)
    have h := isGermJoined_of_family hτ (K := fun v => G (v • w, u))
      (fun i => (hG i).comp ((((contDiff_id.smul contDiff_const).prodMk contDiff_const).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd))
      (fun v => hGper _)
      (fun v hv => hUc _ (hAB (mk_mem_prod (hρA (hmem v hv)).1
        (hB (by rcases hu with rfl | rfl <;> simp)))))
      (fun v hv i a s t => hVoff _ (hA'B (mk_mem_prod (hρA (hmem v hv)).2 (hB' hu))) i a s t 0
        (mem_ball_self hr))
    have e0 : G ((0 : ℝ) • w, u) = K u := by
      rw [zero_smul]
      funext i p
      exact hG0 u i p
    simpa only [e0, one_smul] using h
  · -- the crossing lies on the translate of the circle
    set f : ℝ × ℝ → N := fun p => K p.1 i (p.2, 0)
    have hstep : push τ unitCutoff (0, -w) (f (u, s)) = τ a (t, 0) := he
    by_cases hin : ∃ b q, τ b q = f (u, s)
    swap
    · rw [push, dif_neg hin] at hstep
      exact absurd ⟨a, (t, 0), hstep.symm⟩ hin
    obtain ⟨b, q, hq⟩ := hin
    rw [← hq, push_apply hτ hχ] at hstep
    obtain ⟨rfl, hz, -⟩ := hτ.injective b a _ _ _ _ hstep
    have hz' : q.2 = unitCutoff b q • w := by
      have : q.2 + unitCutoff b q • (-w) = 0 := hz
      rwa [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at this
    have hqn : ‖q.2‖ < 1 := by
      rw [hz', norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ unitCutoff b q from smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg w) (smoothTransition.le_one _)).trans_lt hw1
    rw [unitCutoff_eq_one b hqn.le, one_smul] at hz'
    obtain ⟨γ, hγ', hγq, hev⟩ := hτ.exists_coord (contMDiff_coreTrack (hK i)) (y := (u, s)) hq.symm
    have hγ := hγ'.self_of_nhds
    have hγd : ContDiffAt ℝ ∞ γ (u, s) := contDiffAt_of_contMDiffAt_prod hγ
    refine ⟨fun p => γ p + (0, -w), hγd.add contDiffAt_const, ?_, ?_, ?_⟩
    · show (γ (u, s) + ((0 : ℝ), -w)).2 = 0
      rw [hγq, Prod.snd_add, hz', add_neg_cancel]
    · have hsm : ∀ᶠ p in 𝓝 (u, s), ‖(γ p).2‖ < 1 :=
        hγd.continuousAt.snd.norm.eventually_lt continuousAt_const (by rwa [hγq])
      filter_upwards [hev, hsm] with p hp hp1
      show τ b (γ p + (0, -w)) = push τ unitCutoff (0, -w) (f p)
      rw [show f p = τ b (γ p) from hp.symm, push_apply hτ hχ, unitCutoff_eq_one b hp1.le, one_smul]
    · have hne := hwreg i b
      by_contra hnb
      refine hne ⟨(u, s), ⟨⟨q, hq⟩, ?_⟩, (normalPart_eq hτ hq).trans hz'⟩
      have hzeq : normalPart τ f b =ᶠ[𝓝 (u, s)] fun p => (γ p).2 :=
        hev.mono fun p hp => normalPart_eq hτ hp
      rw [hzeq.fderiv_eq]
      simpa [fderiv_add_const] using hnb

end HandleCalculus.Cerf

end
