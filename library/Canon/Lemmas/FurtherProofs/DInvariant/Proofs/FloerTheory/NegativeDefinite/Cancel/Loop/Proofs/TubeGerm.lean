import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeExistenceCompact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FindSyntax

/-!
# Tubes with a prescribed germ

A smooth map of a neighbourhood of the origin of `ℝ × ℂ` into a closed oriented three-manifold,
orientation preserving at the origin and running along a knot on the line through it, agrees near
the origin with a tube of the knot: in an auxiliary tube it is read as a germ of a map of `ℝ × ℂ`,
which is repeated periodically along the core.

## Main results

* `FurtherProofs.DInvariant.Knot.Link.exists_tube_eventuallyEq`: the tube.
-/

open Set Filter Function Metric

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

/-- The map which follows `q` near the parameters in `2πℤ` and is the identity far from them. -/
def germRepeat (σ : ℝ → ℝ) (q : ℝ × ℂ → ℝ × ℂ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1 + (q (σ x.1, x.2)).1 - σ x.1, (q (σ x.1, x.2)).2)

variable {σ : ℝ → ℝ} {q : ℝ × ℂ → ℝ × ℂ}

/-- The repeated germ commutes with the translations by the period. -/
theorem germRepeat_add (hσ : Periodic σ (2 * Real.pi)) (t : ℝ) (w : ℂ) (k : ℤ) :
    germRepeat σ q (t + k * (2 * Real.pi), w) =
      ((germRepeat σ q (t, w)).1 + k * (2 * Real.pi), (germRepeat σ q (t, w)).2) := by
  simp only [germRepeat, (hσ.int_mul k) t]
  exact Prod.ext (by ring) rfl

/-- A periodic function which is the identity near zero and small everywhere. -/
theorem exists_periodic_eq_id {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ σ ∧ Periodic σ (2 * Real.pi) ∧
      (∀ t, |σ t| ≤ δ) ∧ ∀ t, |t| < ε → σ t = t := by
  obtain ⟨d, hd0, hdδ, hd⟩ : ∃ d, 0 < d ∧ d ≤ δ ∧ d < Real.pi / 2 :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩
  set c₀ := Real.cos d
  set c₁ := Real.cos (d / 2)
  have hc₀ : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hd⟩
  have hc : c₀ < c₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
    (by linarith)
  set β : ℝ → ℝ := fun t => Real.smoothTransition ((Real.cos t - c₀) / (c₁ - c₀))
  have hβ0 : ∀ t, Real.cos t ≤ c₀ → β t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hsin : ∀ t, c₀ < Real.cos t → |Real.sin t| < Real.sin d := fun t ht => by
    rw [← abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)), ← sq_lt_sq]
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq d]
  refine ⟨fun t => β t * Real.arcsin (Real.sin t), d / 2, by linarith, ?_, ?_, fun t => ?_,
    fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : 0 < Real.cos t
    · have hb : ContDiff ℝ ∞ β :=
        Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)
      have hs : |Real.sin t| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        nlinarith [Real.sin_sq_add_cos_sq t]
      exact hb.contDiffAt.mul ((Real.contDiffAt_arcsin (abs_lt.1 hs).1.ne'
        (abs_lt.1 hs).2.ne).comp t Real.contDiff_sin.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((Real.continuous_cos.continuousAt.eventually (eventually_lt_nhds (b := c₀) (by linarith))
          ).mono fun s hs => ?_)
      simp [hβ0 s hs.le]
  · intro t
    simp [β, Real.cos_add_two_pi]
  · simp only
    by_cases ht : Real.cos t ≤ c₀
    · simp [hβ0 t ht, hδ.le]
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) hdδ
    · rw [← Real.arcsin_sin (x := -d) (by linarith) (by linarith), Real.sin_neg]
      exact Real.arcsin_le_arcsin (abs_lt.1 (hsin t (not_le.1 ht))).1.le
    · rw [← Real.arcsin_sin (x := d) (by linarith) (by linarith)]
      exact Real.arcsin_le_arcsin (abs_lt.1 (hsin t (not_le.1 ht))).2.le
  · simp only
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rw [Real.arcsin_sin (by linarith) (by linarith), show β t = 1 from ?_, one_mul]
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_)
    rw [← Real.cos_abs t]
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
      (show d / 2 ≤ Real.pi by linarith) ht.le]

/-- The repeat of a germ which fixes the line and has injective differential along it is, on a
thin tube, an immersion that is injective up to the periods. -/
theorem exists_radius_germRepeat {U : Set (ℝ × ℂ)} (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    {δ : ℝ} (hline : ∀ t : ℝ, |t| ≤ δ → (t, (0 : ℂ)) ∈ U)
    (hfix : ∀ t : ℝ, (t, (0 : ℂ)) ∈ U → q (t, 0) = (t, 0))
    (hinj : ∀ t : ℝ, |t| ≤ δ → Injective (fderiv ℝ q (t, 0)))
    (hσ : ContDiff ℝ ∞ σ) (hσp : Periodic σ (2 * Real.pi)) (hσb : ∀ t, |σ t| ≤ δ) :
    ∃ ε > 0,
      (∀ t w, ‖w‖ < ε → ContDiffAt ℝ ∞ (germRepeat σ q) (t, w) ∧
        Injective (fderiv ℝ (germRepeat σ q) (t, w))) ∧
      ∀ t w t' w', ‖w‖ < ε → ‖w'‖ < ε → ∀ k : ℤ,
        (germRepeat σ q (t, w)).1 = (germRepeat σ q (t', w')).1 + k * (2 * Real.pi) →
        (germRepeat σ q (t, w)).2 = (germRepeat σ q (t', w')).2 →
        w = w' ∧ t = t' + k * (2 * Real.pi) := by
  set Ψ := germRepeat σ q with hΨdef
  set V : Set (ℝ × ℂ) := {x | (σ x.1, x.2) ∈ U}
  have hσ₁ : ContDiff ℝ ∞ fun x : ℝ × ℂ => (σ x.1, x.2) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hV : IsOpen V := hU.preimage hσ₁.continuous
  have hcore : ∀ t, ((t, (0 : ℂ)) : ℝ × ℂ) ∈ V := fun t => hline _ (hσb t)
  have hsm : ∀ x ∈ V, ContDiffAt ℝ ∞ Ψ x := fun x hx => by
    have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => q (σ x.1, x.2)) x :=
      (hq.contDiffAt (hU.mem_nhds hx)).comp x hσ₁.contDiffAt
    exact ((contDiffAt_fst.add h.fst).sub (hσ.comp contDiff_fst).contDiffAt).prodMk h.snd
  have hΨ0 : ∀ t, Ψ (t, 0) = (t, 0) := fun t => by
    simp [hΨdef, germRepeat, hfix _ (hcore t)]
  -- along the core the differential is injective
  have hinj0 : ∀ t, Injective (fderiv ℝ Ψ (t, 0)) := by
    intro t
    set D := fderiv ℝ q (σ t, (0 : ℂ))
    have hD : HasFDerivAt q D (σ t, 0) :=
      ((hq.contDiffAt (hU.mem_nhds (hcore t))).differentiableAt (by simp)).hasFDerivAt
    have hD1 : ∀ u : ℝ, D (u, 0) = (u, 0) := fun u => by
      have h1 : HasDerivAt (fun s : ℝ => q (s, 0)) (D (1, 0)) (σ t) :=
        hD.comp_hasDerivAt (σ t) ((hasDerivAt_id' (σ t)).prodMk (hasDerivAt_const _ _))
      have h2 : HasDerivAt (fun s : ℝ => q (s, 0)) ((1 : ℝ), (0 : ℂ)) (σ t) :=
        ((hasDerivAt_id' (σ t)).prodMk (hasDerivAt_const _ _)).congr_of_eventuallyEq <|
          eventually_of_mem ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds
            (hcore t)) fun s hs => hfix s hs
      rw [show ((u, 0) : ℝ × ℂ) = u • (1, 0) by simp, map_smul, h1.unique h2]
    have hσd : HasFDerivAt (fun x : ℝ × ℂ => σ x.1)
        (deriv σ t • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      HasDerivAt.comp_hasFDerivAt (t, (0 : ℂ)) ((hσ.differentiable (by simp)) t).hasDerivAt
        hasFDerivAt_fst
    have hqd := hD.comp (t, (0 : ℂ))
      (hσd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℂ)))))
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℂ)))).add hqd.fst).sub hσd |>.prodMk
      hqd.snd
    rw [show fderiv ℝ Ψ (t, 0) = _ from hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨u, z⟩ := v
    set s := deriv σ t * u
    have e : D (s, z) = (s + (D (0, z)).1, (D (0, z)).2) := by
      rw [show ((s, z) : ℝ × ℂ) = (s, 0) + (0, z) by simp, map_add, hD1]
      ext <;> simp
    simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul,
      Prod.mk_eq_zero] at hv
    rw [show ((deriv σ t * u, z) : ℝ × ℂ) = (s, z) from rfl, e] at hv
    obtain ⟨h1, h2⟩ := hv
    have hz : ((u + (D (0, z)).1, (D (0, z)).2) : ℝ × ℂ) = 0 := Prod.ext (by
      simp only [Prod.fst_zero]; linarith) h2
    have : D (u, z) = 0 := by
      rw [show ((u, z) : ℝ × ℂ) = (u, 0) + (0, z) by simp, map_add, hD1, ← hz]
      ext <;> simp
    exact (hinj (σ t) (hσb t)) (this.trans (map_zero D).symm)
  -- a neighbourhood of the core
  set Vd : Set (ℝ × ℂ) := V ∩ {x | Injective (fderiv ℝ Ψ x)}
  have hVd : IsOpen Vd := ContinuousOn.isOpen_inter_preimage
    (fun x hx => ((hsm x hx).continuousAt_fderiv (by simp)).continuousWithinAt) hV
    ContinuousLinearMap.isOpen_injective
  set S : Set (ℝ × ℂ) := Icc (-4 * Real.pi) (4 * Real.pi) ×ˢ {0}
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hSV : ∀ x ∈ S, x ∈ Vd := by
    rintro ⟨t, w⟩ ⟨-, hw⟩
    obtain rfl : w = 0 := hw
    exact ⟨hcore t, hinj0 t⟩
  obtain ⟨W, hW, hSW, hWinj⟩ : ∃ W : Set (ℝ × ℂ), IsOpen W ∧ S ⊆ W ∧ InjOn Ψ W := by
    refine Set.InjOn.exists_isOpen_superset ?_ hSc
      (fun x hx => (hsm x (hSV x hx).1).continuousAt) fun x hx => ?_
    · rintro ⟨t, w⟩ ⟨-, hw⟩ ⟨t', w'⟩ ⟨-, hw'⟩ h
      obtain rfl : w = 0 := hw
      obtain rfl : w' = 0 := hw'
      rwa [hΨ0, hΨ0] at h
    · have hlin : Bijective (fderiv ℝ Ψ x) := ⟨(hSV x hx).2,
        (LinearMap.injective_iff_surjective (f := (fderiv ℝ Ψ x).toLinearMap)).1 (hSV x hx).2⟩
      set e := (LinearEquiv.ofBijective (fderiv ℝ Ψ x).toLinearMap hlin).toContinuousLinearEquiv
      have hd : HasFDerivAt Ψ (e : ℝ × ℂ →L[ℝ] ℝ × ℂ) x :=
        ((hsm x (hSV x hx).1).differentiableAt (by simp)).hasFDerivAt
      set h := (hsm x (hSV x hx).1).toOpenPartialHomeomorph Ψ hd (by simp)
      exact ⟨h.source, h.open_source.mem_nhds
        ((hsm x (hSV x hx).1).mem_toOpenPartialHomeomorph_source hd (by simp)), h.injOn⟩
  set W' : Set (ℝ × ℂ) := W ∩ Vd ∩ (V ∩ (fun x => (Ψ x).1 - x.1) ⁻¹' Ioo (-1 : ℝ) 1)
  have hW' : IsOpen W' := (hW.inter hVd).inter <| ContinuousOn.isOpen_inter_preimage
    (fun x hx => ((hsm x hx).continuousAt.fst.sub continuousAt_fst).continuousWithinAt) hV
    isOpen_Ioo
  obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := generalized_tube_lemma
    (s := Icc (-4 * Real.pi) (4 * Real.pi)) isCompact_Icc (t := ({0} : Set ℂ)) isCompact_singleton
    hW' fun x hx => by
      obtain ⟨t, w⟩ := x
      obtain ⟨ht, rfl⟩ : t ∈ Icc (-4 * Real.pi) (4 * Real.pi) ∧ w = 0 := hx
      exact ⟨⟨hSW ⟨ht, rfl⟩, hSV _ ⟨ht, rfl⟩⟩, hcore t, by simp [hΨ0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hsv rfl))
  have hπ := Real.pi_pos
  -- every parameter has a representative in the first period
  have hper : ∀ (t : ℝ) (w : ℂ) (k : ℤ), Ψ (t + k * (2 * Real.pi), w) =
      ((Ψ (t, w)).1 + k * (2 * Real.pi), (Ψ (t, w)).2) := germRepeat_add hσp
  have hmem : ∀ t (w : ℂ), t ∈ Icc (-4 * Real.pi) (4 * Real.pi) → ‖w‖ < ε → (t, w) ∈ W' :=
    fun t w ht hw => huv ⟨hsu ht, hball (mem_ball_zero_iff.2 hw)⟩
  have hrep : ∀ t : ℝ, ∃ (m : ℤ) (t₀ : ℝ), t₀ ∈ Ico 0 (2 * Real.pi) ∧
      t = t₀ + m * (2 * Real.pi) := fun t => by
    refine ⟨toIcoDiv Real.two_pi_pos 0 t, toIcoMod Real.two_pi_pos 0 t,
      by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, ?_⟩
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  refine ⟨ε, hε, fun t w hw => ?_, fun t w t' w' hw hw' k h1 h2 => ?_⟩
  · obtain ⟨m, t₀, ht₀, rfl⟩ := hrep t
    obtain ⟨⟨-, hxV, hxi⟩, -⟩ := hmem t₀ w ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hw
    have hxV' : ((t₀ + m * (2 * Real.pi), w) : ℝ × ℂ) ∈ V := by
      show (σ _, w) ∈ U
      rwa [(hσp.int_mul m) t₀]
    refine ⟨hsm _ hxV', ?_⟩
    set a : ℝ × ℂ := (m * (2 * Real.pi), 0)
    have e : (fun y => Ψ (y + a)) = fun y => Ψ y + a := by
      funext y
      have := hper y.1 y.2 m
      simpa [a, Prod.add_def] using this
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := Ψ) (x := (t₀, w)) a
    rw [e, fderiv_add_const] at h3
    rw [show ((t₀ + m * (2 * Real.pi), w) : ℝ × ℂ) = (t₀, w) + a by simp [a], ← h3]
    exact hxi
  · obtain ⟨m, t₀, ht₀, rfl⟩ := hrep t
    rw [hper] at h1 h2
    set s := t' + (k : ℝ) * (2 * Real.pi) - m * (2 * Real.pi) with hsdef
    have hs : s = t' + ((k - m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have e : Ψ (s, w') = Ψ (t₀, w) := by
      rw [hs, hper]
      exact Prod.ext (by push_cast; simp only at h1 ⊢; linarith) h2.symm
    obtain ⟨-, -, hlo, hhi⟩ := hmem t₀ w ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hw
    obtain ⟨j, s₀, hs₀, hj⟩ := hrep s
    obtain ⟨-, -, hlo', hhi'⟩ := hmem s₀ w' ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ hw'
    have he : (Ψ (t₀, w)).1 = (Ψ (s₀, w')).1 + j * (2 * Real.pi) := by
      rw [← e, hj, hper]
    have h3 := Real.pi_gt_three
    have hsI : s ∈ Icc (-4 * Real.pi) (4 * Real.pi) := by
      constructor <;> linarith [ht₀.1, ht₀.2]
    have := hWinj (hmem s w' hsI hw').1.1
      (hmem t₀ w ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hw).1.1 e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    simp only at e1 e2
    exact ⟨e2.symm, by linarith⟩

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Knot.Link

open _root_.Knot

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]

/-- **A tube with a prescribed germ.**  A map which is smooth near the origin of `ℝ × ℂ`,
preserves orientation there and follows a knot along the line agrees near the origin with a tube
of the knot which preserves orientation. -/
theorem exists_tube_eventuallyEq (K : Link (𝓡 3) M 1) (o : Manifold.Orientation (𝓡 3) M)
    {P : ℝ × ℂ → M} (hP : ∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P x)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P 0))
    (hPK : ∀ᶠ t in 𝓝 (0 : ℝ), P (t, 0) = K 0 t)
    (hPo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o P 0) :
    ∃ T : Tube K, T.PreservesOrientation o ∧ T 0 =ᶠ[𝓝 0] P := by
  obtain ⟨A, -⟩ := K.exists_tube_of_compactSpace o
  obtain ⟨g, -, hg, hAg, hgA⟩ := A.exists_localInverse 0
  have hP0 : P 0 = A 0 (0, 0) := by
    rw [A.core]
    exact hPK.self_of_nhds
  set q : ℝ × ℂ → ℝ × ℂ := g ∘ P
  have hPc : ContinuousAt P 0 := hP.self_of_nhds.continuousAt
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 hgA
  have hgev' : ∀ᶠ y in 𝓝 (P 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g y := by
    rw [hP0]
    have hgV : ∀ᶠ y in 𝓝 (A 0 (0, 0)), g y ∈ V := hg.continuousAt.eventually
      (by rw [hV (0, 0) h0V]; exact hVo.mem_nhds h0V)
    filter_upwards [hgV, hAg] with y hy hy'
    obtain ⟨g', hg'p, hg', hAg'⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((A.contMDiff_self 0) (g y)) (A.mfderiv_self_bijective 0 (g y))
    rw [hy'] at hg'p hg' hAg'
    refine hg'.congr_of_eventuallyEq ?_
    filter_upwards [hg'.continuousAt.eventually (by rw [hg'p]; exact hVo.mem_nhds hy),
      hAg'] with z hz hz'
    rw [← hV _ hz, hz']
  have hqA : ∀ᶠ x in 𝓝 0, A 0 (q x) = P x := by
    rw [← hP0] at hAg
    exact hPc.eventually hAg
  have hq : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x := by
    filter_upwards [hP, hPc.eventually hgev'] with x hx hgx
    exact contMDiffAt_iff_contDiffAt.1 (hgx.comp x hx)
  have hqline : ∀ᶠ t in 𝓝 (0 : ℝ), q (t, 0) = (t, 0) := by
    have hc : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
    filter_upwards [hPK, hc.eventually hgA] with t ht htg
    show g (P (t, 0)) = _
    rw [ht, ← A.core, htg]
  have hq0 : Injective (fderiv ℝ q 0) := by
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0) (q 0) :=
      (A.contMDiff_self 0).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) q 0 :=
      (contMDiffAt_iff_contDiffAt.2 hq.self_of_nhds).mdifferentiableAt (by simp)
    have h := mfderiv_comp (0 : ℝ × ℂ) hA hd
    rw [show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0 ∘ q) 0 = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P 0 from
      EventuallyEq.mfderiv_eq hqA, mfderiv_eq_fderiv] at h
    intro u v huv
    refine hbij.1 ?_
    rw [h]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0) (q 0)) huv
  obtain ⟨U₀, hU₀, hU₀o, h0U₀⟩ := _root_.eventually_nhds_iff.1 hq
  set U₁ : Set (ℝ × ℂ) := U₀ ∩ {x | Injective (fderiv ℝ q x)}
  have hU₁ : IsOpen U₁ := ContinuousOn.isOpen_inter_preimage
    (fun x hx => ((hU₀ x hx).continuousAt_fderiv (by simp)).continuousWithinAt) hU₀o
    ContinuousLinearMap.isOpen_injective
  obtain ⟨d, hd, hdball⟩ := Metric.mem_nhds_iff.1 (hU₁.mem_nhds ⟨h0U₀, hq0⟩)
  obtain ⟨d', hd', hdline⟩ := Metric.eventually_nhds_iff.1 hqline
  set U : Set (ℝ × ℂ) := ball 0 d ∩ {x | |x.1| < d'}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨δ, hδ, hδd, hδd'⟩ : ∃ δ, 0 < δ ∧ δ < d ∧ δ < d' :=
    ⟨min d d' / 2, by positivity, by linarith [min_le_left d d', lt_min hd hd'],
      by linarith [min_le_right d d', lt_min hd hd']⟩
  have hline : ∀ t : ℝ, |t| ≤ δ → ((t, (0 : ℂ)) : ℝ × ℂ) ∈ U := fun t ht =>
    ⟨mem_ball_zero_iff.2 (by simpa [Prod.norm_def] using lt_of_le_of_lt ht hδd),
      lt_of_le_of_lt ht hδd'⟩
  obtain ⟨σ, d₂, hd₂, hσ, hσp, hσb, hσid⟩ := Tube.exists_periodic_eq_id hδ
  obtain ⟨ε, hε, hreg, hinj⟩ := Tube.exists_radius_germRepeat hU
    (fun x hx => (hU₀ x (hdball hx.1).1).contDiffWithinAt) hline
    (fun t ht => hdline (by simpa [Real.dist_eq] using ht.2))
    (fun t ht => (hdball (hline t ht).1).2) hσ hσp hσb
  obtain ⟨ψ, η, hψ, hη, hψb, hηψ, -, hψid, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (c := ε / 2) (b := ε) (by linarith) (by linarith)
  set Φ : ℝ × ℂ → ℝ × ℂ := fun x => Tube.germRepeat σ q (x.1, ψ x.2) with hΦdef
  have hin : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1, ψ x.2) :=
    contDiff_fst.prodMk (hψ.comp contDiff_snd)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun x =>
    ContDiffAt.comp (g := Tube.germRepeat σ q) x (hreg x.1 (ψ x.2) (hψb _)).1 hin.contDiffAt
  have hΦi : ∀ x, Injective (fderiv ℝ Φ x) := fun x => by
    have h1 : fderiv ℝ Φ x = (fderiv ℝ (Tube.germRepeat σ q) (x.1, ψ x.2)).comp
        (fderiv ℝ (fun x : ℝ × ℂ => (x.1, ψ x.2)) x) :=
      fderiv_comp (g := Tube.germRepeat σ q) x
        ((hreg x.1 (ψ x.2) (hψb _)).1.differentiableAt (by simp))
        ((hin.differentiable (by simp)) x)
    have hout : DifferentiableAt ℝ (fun y : ℝ × ℂ => (y.1, η y.2)) (x.1, ψ x.2) :=
      differentiableAt_fst.prodMk (DifferentiableAt.comp (g := η) (x.1, ψ x.2)
        ((hη.contDiffAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 (hψb x.2)))).differentiableAt (by simp)) differentiableAt_snd)
    have h2 : fderiv ℝ ((fun y : ℝ × ℂ => (y.1, η y.2)) ∘ fun x : ℝ × ℂ => (x.1, ψ x.2)) x =
        (fderiv ℝ (fun y : ℝ × ℂ => (y.1, η y.2)) (x.1, ψ x.2)).comp
          (fderiv ℝ (fun x : ℝ × ℂ => (x.1, ψ x.2)) x) :=
      fderiv_comp x hout ((hin.differentiable (by simp)) x)
    rw [show ((fun y : ℝ × ℂ => (y.1, η y.2)) ∘ fun x : ℝ × ℂ => (x.1, ψ x.2)) = id from
      funext fun y => Prod.ext rfl (hηψ y.2), fderiv_id] at h2
    rw [h1]
    refine (hreg x.1 (ψ x.2) (hψb _)).2.comp fun u v huv => ?_
    have := congrArg (fderiv ℝ (fun y : ℝ × ℂ => (y.1, η y.2)) (x.1, ψ x.2)) huv
    exact (DFunLike.congr_fun h2 u).trans (this.trans (DFunLike.congr_fun h2 v).symm)
  have hψ0 : ψ 0 = 0 := hψid 0 (by simp; linarith)
  let T : Tube K :=
    { toFun := fun i => A i ∘ Φ
      contMDiff' := fun i => by
        have key : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (A i ∘ Φ) :=
          (A.contMDiff_self i).comp hΦ.contMDiff
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact key
      periodic' := fun i t w => by
        show A i (Φ _) = A i (Φ _)
        have h := Tube.germRepeat_add (q := q) hσp t (ψ w) 1
        simp only [Int.cast_one, one_mul] at h
        simp only [hΦdef, h]
        exact A.periodic i _ _
      mfderiv_injective' := fun i x => by
        have key : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A i ∘ Φ) x) := by
          rw [mfderiv_comp x ((A.contMDiff_self i).mdifferentiableAt (by simp))
            (hΦ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
          exact (A.mfderiv_self_injective i (Φ x)).comp (hΦi x)
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact key
      injective' := fun i j s t w w' h => by
        obtain ⟨hij, hw, k, hk⟩ := A.injective h
        have hk' : (Tube.germRepeat σ q (s, ψ w)).1 - (Tube.germRepeat σ q (t, ψ w')).1 =
            k * (2 * Real.pi) := hk
        obtain ⟨e1, e2⟩ := hinj s (ψ w) t (ψ w') (hψb _) (hψb _) k (by linarith) hw
        exact ⟨hij, (LeftInverse.injective hηψ) e1, k, by linarith⟩
      core' := fun i t => by
        show A i (Φ (t, 0)) = _
        rw [← A.core]
        simp [hΦdef, hψ0, Tube.germRepeat, hdline (y := σ t)
          (by simpa [Real.dist_eq] using lt_of_le_of_lt (hσb t) hδd')] }
  have hev : T 0 =ᶠ[𝓝 0] P := by
    have h1 : ∀ᶠ x : ℝ × ℂ in 𝓝 0, |x.1| < d₂ ∧ ‖x.2‖ ≤ ε / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℂ) (lt_min hd₂ (half_pos hε))] with x hx
      simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff] at hx
      exact ⟨hx.1.1, hx.2.2.le⟩
    filter_upwards [h1, hqA] with x hx hxA
    show A 0 (Φ x) = P x
    rw [← hxA]
    simp [hΦdef, Tube.germRepeat, hψid _ hx.2, hσid _ hx.1]
  refine ⟨T, fun i => ?_, hev⟩
  rw [Subsingleton.elim i 0]
  exact T.preserves_of_preservesAt 0 (hPo.congr_of_eventuallyEq hev.symm)

end FurtherProofs.DInvariant.Knot.Link
