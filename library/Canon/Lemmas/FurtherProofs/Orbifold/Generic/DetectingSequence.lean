/-
Countably many cylinder functions which detect all one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.ExactForms
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses

/-!
# A detecting sequence of cylinder functions

Let two one-forms over a trivial part of a closed orbifold be no covariant derivatives for an
irreducible connection.  Then the functions of the transports round thin tori have derivatives in
both directions, and the derivatives in the first one vanish at no point of the disc.  This also
holds for near connections and near forms.  So countably many cylinder functions are enough for all
connections and forms.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_seq_detecting`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (IsTorusSequence)

noncomputable section

namespace FurtherProofs.Orbifold

/-- An open property holds for the members of a sequence, at each point of a space with countable
basis, if it holds for some object at each point. -/
private theorem exists_seq_of_forall_dist_le {Z Y D : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [Nonempty D] (Ψ : Z → Y) {P : Z → D → Prop}
    (h : ∀ z, ∃ d, ∃ r > 0, ∀ w, dist (Ψ w) (Ψ z) ≤ r → P w d) :
    ∃ u : ℕ → D, ∀ z, ∃ n, P z (u n) := by
  choose d r hr hd using h
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun p : range Ψ =>
    Metric.closedBall_mem_nhds p (hr (rangeSplitting Ψ p))
  obtain ⟨u, hu⟩ := ((hs.image fun p => d (rangeSplitting Ψ p)).insert
    (Classical.arbitrary D)).exists_eq_range (insert_nonempty _ _)
  refine ⟨u, fun z => ?_⟩
  obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.1 (hsU.ge (mem_univ (⟨Ψ z, mem_range_self z⟩ : range Ψ)))
  obtain ⟨n, hn⟩ : d (rangeSplitting Ψ p) ∈ range u :=
    hu ▸ mem_insert_of_mem _ (mem_image_of_mem (fun p => d (rangeSplitting Ψ p)) hp)
  refine ⟨n, hn ▸ hd _ _ ?_⟩
  rw [apply_rangeSplitting Ψ p]
  exact hpz

section Tori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The variations of the transports along a curve depend continuously on the connection and on the
form. -/
private theorem norm_mul_curveVariation_sub_le {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    {A A' b b' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (hb : IsConnection b)
    (hb' : IsConnection b') {L r B : ℝ} (hL : 0 ≤ L)
    (hAr : ∀ τ ∈ Icc 0 L, ‖alongCurve e A c τ - alongCurve e A' c τ‖ ≤ r)
    (hbr : ∀ τ ∈ Icc 0 L, ‖alongCurve e b' c τ - alongCurve e b c τ‖ ≤ r)
    (hB : ∀ τ ∈ Icc 0 L, ‖alongCurve e b c τ‖ ≤ B)
    (hB' : ∀ τ ∈ Icc 0 L, ‖alongCurve e b' c τ‖ ≤ B) :
    ‖curveTransport e A' c L * curveVariation e A' b' c L -
      curveTransport e A c L * curveVariation e A b c L‖ ≤ r * (L * (3 * L * B + 1)) := by
  have hT (τ : ℝ) (hτ : τ ∈ Icc 0 L) :
      ‖curveTransport e A' c τ - curveTransport e A c τ‖ ≤ L * r := by
    have hr := (norm_nonneg _).trans (hAr τ hτ)
    refine (norm_curveTransport_sub_form_le e hc hA hA' hτ.1).trans ((Real.le_norm_self _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := r) fun s hs => ?_).trans ?_))
    · rw [uIoc_of_le hτ.1] at hs
      rw [norm_norm]
      exact hAr s ⟨hs.1.le, hs.2.trans hτ.2⟩
    · rw [sub_zero, abs_of_nonneg hτ.1, mul_comm]
      exact mul_le_mul_of_nonneg_right hτ.2 hr
  have hr : 0 ≤ r := (norm_nonneg _).trans (hAr 0 ⟨le_rfl, hL⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hL⟩)
  have hn := norm_curveTransport e hc hA
  have hn' := norm_curveTransport e hc hA'
  have h1 : ‖curveVariation e A' b' c L‖ ≤ L * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s hs => ?_).trans
      (by rw [sub_zero, abs_of_nonneg hL, mul_comm])
    rw [uIoc_of_le hL] at hs
    simpa only [norm_mul, norm_star, hn', one_mul, mul_one] using hB' s ⟨hs.1.le, hs.2⟩
  have h2 : ‖curveVariation e A' b' c L - curveVariation e A b c L‖ ≤
      L * (r * (2 * L * B + 1)) := by
    rw [curveVariation, curveVariation, ← intervalIntegral.integral_sub
      ((continuous_variationIntegrand e hc hA' hb').intervalIntegrable _ _)
      ((continuous_variationIntegrand e hc hA hb).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := r * (2 * L * B + 1))
      fun s hs => ?_).trans (by rw [sub_zero, abs_of_nonneg hL, mul_comm])
    rw [uIoc_of_le hL] at hs
    have hs' : s ∈ Icc 0 L := ⟨hs.1.le, hs.2⟩
    have h3 : star (curveTransport e A' c s) * alongCurve e b' c s * curveTransport e A' c s -
        star (curveTransport e A c s) * alongCurve e b c s * curveTransport e A c s =
      star (curveTransport e A' c s - curveTransport e A c s) * alongCurve e b' c s *
          curveTransport e A' c s +
        star (curveTransport e A c s) * (alongCurve e b' c s - alongCurve e b c s) *
          curveTransport e A' c s +
        star (curveTransport e A c s) * alongCurve e b c s *
          (curveTransport e A' c s - curveTransport e A c s) := by
      rw [star_sub]
      noncomm_ring
    rw [h3]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_star, hn, hn', one_mul, mul_one]
    have h4 := mul_le_mul (hT s hs') (hB' s hs') (norm_nonneg _) (by positivity)
    have h5 := mul_le_mul (hB s hs') (hT s hs') (norm_nonneg _) hB0
    linarith [hbr s hs']
  have h3 : curveTransport e A' c L * curveVariation e A' b' c L -
      curveTransport e A c L * curveVariation e A b c L =
    (curveTransport e A' c L - curveTransport e A c L) * curveVariation e A' b' c L +
      curveTransport e A c L * (curveVariation e A' b' c L - curveVariation e A b c L) := by
    noncomm_ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn, one_mul]
  have h4 := mul_le_mul (hT L ⟨hL, le_rfl⟩) h1 (norm_nonneg _) (by positivity)
  linarith

/-- The value of a difference on the velocity. -/
private theorem alongCurve_sub (A B : Form M) (c : ℝ → M) (τ : ℝ) :
    alongCurve e (A - B) c τ = alongCurve e A c τ - alongCurve e B c τ := by
  simp [alongCurve, smul_sub, Finset.sum_sub_distrib]

/-- Loops at one point whose transports change along two given forms. -/
private theorem exists_loopVariation_ne_zero [PreconnectedSpace M] (x₀ : M) {A v b : Form M}
    (hA : IsConnection A) (hirr : IsIrreducible e A) (hv : IsConnection v) (hb : IsConnection b)
    (hv0 : ∀ ξ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) → covDeriv e A ξ ≠ v)
    (hb0 : ∀ ξ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) → covDeriv e A ξ ≠ b) :
    ∃ (c : Fin 2 → ℝ → M) (R : (Fin 2 → ℍ[ℝ]) →L[ℝ] ℝ), (∀ j, IsFlatPath x₀ x₀ (c j)) ∧
      (∀ (g : ℍ[ℝ]) (u : Fin 2 → ℍ[ℝ]), ‖g‖ = 1 → R (fun j => g * u j * star g) = R u) ∧
        loopVariation e R c A v ≠ 0 ∧ loopVariation e R c A b ≠ 0 := by
  have key {w : Form M} (hw : IsConnection w)
      (hw0 : ∀ ξ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) → covDeriv e A ξ ≠ w) :
      ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e A c 1 * curveVariation e A w c 1).re ≠ 0 := by
    by_contra! h
    obtain ⟨ξ, hξ, hξ0, h1⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e hA hirr hw fun y c hc => by
      obtain ⟨c', hc', h1⟩ := InstantonKnot.exists_loop_re_eq e hc x₀
      have h2 := (hasDerivAt_re_curveTransport_line e hc.1 hA hw).unique
        ((hasDerivAt_re_curveTransport_line e hc'.1 hA hw).congr_of_eventuallyEq
          (.of_forall fun s => (h1 _ (hA.add (hw.smul s))).symm))
      rwa [h c' hc', neg_zero, neg_eq_zero] at h2
    exact hw0 ξ hξ hξ0 h1
  obtain ⟨c₁, hc₁, h1⟩ := key hv hv0
  obtain ⟨c₂, hc₂, h2⟩ := key hb hb0
  have h3 : ∃ x y : ℝ,
      x * (curveTransport e A c₁ 1 * curveVariation e A v c₁ 1).re +
          y * (curveTransport e A c₂ 1 * curveVariation e A v c₂ 1).re ≠ 0 ∧
        x * (curveTransport e A c₁ 1 * curveVariation e A b c₁ 1).re +
          y * (curveTransport e A c₂ 1 * curveVariation e A b c₂ 1).re ≠ 0 := by
    by_cases h3 : (curveTransport e A c₁ 1 * curveVariation e A b c₁ 1).re = 0
    · by_cases h4 : (curveTransport e A c₂ 1 * curveVariation e A v c₂ 1).re = 0
      · exact ⟨1, 1, by simpa [h4] using h1, by simpa [h3] using h2⟩
      · exact ⟨0, 1, by simpa using h4, by simpa using h2⟩
    · exact ⟨1, 0, by simpa using h1, by simpa using h3⟩
  obtain ⟨x, y, hxv, hxb⟩ := h3
  let P (j : Fin 2) : (Fin 2 → ℍ[ℝ]) →L[ℝ] ℝ :=
    (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj j)
  have hP (u) : (x • P 0 + y • P 1) u = x * (u 0).re + y * (u 1).re := by
    simp [P, Quaternion.inner_def]
  have hw (w : Form M) : loopVariation e (x • P 0 + y • P 1) ![c₁, c₂] A w =
      -(x * (curveTransport e A c₁ 1 * curveVariation e A w c₁ 1).re +
          y * (curveTransport e A c₂ 1 * curveVariation e A w c₂ 1).re) := by
    rw [loopVariation, ContinuousLinearMap.fderiv, hP]
    simp
    ring
  refine ⟨![c₁, c₂], x • P 0 + y • P 1, Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩, fun g u hg => ?_, ?_, ?_⟩
  · rw [hP, hP, InstantonKnot.re_conj_unit hg, InstantonKnot.re_conj_unit hg]
  · rwa [hw, neg_ne_zero]
  · rwa [hw, neg_ne_zero]

variable [T2Space M] [SigmaCompactSpace M] {l : ℕ} {x₀ : M} {c : Fin l → ℝ → M}

/-- **Thin tori detect two forms** and all near ones if the transports round the loops do so. -/
private theorem exists_forall_discVariation_ne_zero (hc : ∀ j, IsFlatPath x₀ x₀ (c j))
    (R : (Fin l → ℍ[ℝ]) →L[ℝ] ℝ)
    (hR : ∀ (g : ℍ[ℝ]) (u : Fin l → ℍ[ℝ]), ‖g‖ = 1 → R (fun j => g * u j * star g) = R u)
    {A v b : Form M} (hA : IsConnection A) (hv : IsConnection v) (hb : IsConnection b)
    (hv0 : loopVariation e R c A v ≠ 0) (hb0 : loopVariation e R c A b ≠ 0) :
    ∃ D : CylinderData M, ∃ r > 0, ∀ A' v' b', IsConnection A' → IsConnection v' →
      IsConnection b' → (∀ i x, ‖A' i x - A i x‖ ≤ r) → (∀ i x, ‖v' i x - v i x‖ ≤ r) →
        (∀ i x, ‖b' i x - b i x‖ ≤ r) → (∀ y, ‖y‖ ≤ 1 → discVariation e A' v' D y ≠ 0) ∧
          ∫ y, discVariation e A' b' D y * D.μ y ≠ 0 := by
  choose γ hγ hper hrest hγc using fun j => exists_periodic_eq_flatLoop e (hc j)
  obtain ⟨q, hq⟩ := InstantonKnot.exists_isTorusSequence e hγ hper
    ⟨1, one_pos, fun j j' τ hτ => by rw [hrest j τ hτ, hrest j' τ hτ]⟩
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := M)
  let D (n : ℕ) : CylinderData M := hq.data D₀ R.contDiff hR n
  have hD (A b : Form M) (n : ℕ) (y) : discVariation e A b (D n) y = R (discData e A b (q n) y).2 :=
    congrFun (congrArg _ R.fderiv) _
  obtain ⟨C, hC0, hC⟩ := hq.exists_norm_alongCurve_le
  -- the variations are uniformly near those along the loops
  have key {w : Form M} (hw : IsConnection w) (hw0 : loopVariation e R c A w ≠ 0) :
      ∃ r > 0, ∀ᶠ n in atTop, ∀ A' w', IsConnection A' → IsConnection w' →
        (∀ i x, ‖A' i x - A i x‖ ≤ r) → (∀ i x, ‖w' i x - w i x‖ ≤ r) → ∀ y, ‖y‖ ≤ 1 →
          |discVariation e A' w' (D n) y - loopVariation e R c A w| ≤
            |loopVariation e R c A w| / 2 := by
    set L := loopVariation e R c A w
    have hL : 0 < |L| / 4 := by positivity
    have hlim : R (fun j => -(curveTransport e A (γ j) (2 * Real.pi) *
        curveVariation e A w (γ j) (2 * Real.pi))) = L := by
      simp only [fun j => (hγc j A w hA hw).1, fun j => (hγc j A w hA hw).2]
      exact (congrFun (congrArg _ R.fderiv) _).symm
    have h1 := InstantonKnot.eventually_forall_mem_of_tendsto_seq
      (s := {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1}) (f := fun n y => R (discData e A w (q n) y).2)
      (c := L) (fun y hy => hlim ▸ (R.continuous.tendsto _).comp
        (hq.tendsto_discData hγ hA hw hy).snd_nhds) (Metric.closedBall_mem_nhds L hL)
    obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ n j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
        ‖alongCurve e w (fun r => q n j r y) τ‖ ≤ B :=
      let ⟨B, hB⟩ := hq.bound w hw
      ⟨|B|, abs_nonneg B, fun n j τ hτ y hy => (hB n j τ hτ y hy).trans (le_abs_self B)⟩
    set K := 2 * Real.pi * (3 * (2 * Real.pi) * (B + C) + 1)
    have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ‖R‖ * (C * r * K) ≤ |L| / 4 :=
      nhdsWithin_le_nhds ((eventually_le_nhds one_pos).and
        ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const hL))
    obtain ⟨r, hr0, hr1, hr⟩ := (eventually_mem_nhdsWithin.and hr).exists
    refine ⟨r, hr0, h1.mono fun n hn A' w' hA' hw' hAr hwr y hy => ?_⟩
    have h2 : |R (discData e A w (q n) y).2 - L| ≤ |L| / 4 := Metric.mem_closedBall.1 (hn y hy)
    have h3 (j : Fin l) := norm_mul_curveVariation_sub_le e (hq.contMDiff_line n j y) hA hA' hw hw'
      Real.two_pi_pos.le (r := C * r) (B := B + C)
      (fun τ hτ => by
        rw [← alongCurve_sub]
        exact hC n _ _ (fun i x => (norm_sub_rev _ _).trans_le (hAr i x)) j y hy τ hτ)
      (fun τ hτ => by
        rw [← alongCurve_sub]
        exact hC n _ _ hwr j y hy τ hτ)
      (fun τ hτ => (hB n j τ hτ y hy).trans (le_add_of_nonneg_right hC0))
      fun τ hτ => by
        have h3 := hC n (w' - w) _ hwr j y hy τ hτ
        rw [alongCurve_sub] at h3
        have h4 := mul_le_mul_of_nonneg_left hr1 hC0
        linarith [norm_le_norm_add_norm_sub' (alongCurve e w' (fun r => q n j r y) τ)
          (alongCurve e w (fun r => q n j r y) τ), hB n j τ hτ y hy]
    have h4 : ‖(discData e A' w' (q n) y).2 - (discData e A w (q n) y).2‖ ≤ C * r * K := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC0 hr0.le) (by positivity))).2
        fun j => le_trans (le_of_eq ?_) (h3 j)
      rw [Pi.sub_apply, discData, discData, neg_sub_neg, norm_sub_rev]
    have h5 := (R.le_opNorm_of_le h4).trans hr
    rw [map_sub, Real.norm_eq_abs] at h5
    rw [hD]
    linarith [abs_sub_le (R (discData e A' w' (q n) y).2) (R (discData e A w (q n) y).2) L]
  obtain ⟨r, hr, h1⟩ := key hv hv0
  obtain ⟨s, hs, h2⟩ := key hb hb0
  obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
  refine ⟨D n, min r s, lt_min hr hs, fun A' v' b' hA' hv' hb' hAr hvr hbr => ⟨fun y hy h0 => ?_,
    fun h0 => ?_⟩⟩
  · have h3 := h1 A' v' hA' hv' (fun i x => (hAr i x).trans (min_le_left _ _))
      (fun i x => (hvr i x).trans (min_le_left _ _)) y hy
    rw [h0, zero_sub, abs_neg] at h3
    linarith [abs_pos.2 hv0]
  · have h3 := h2 A' b' hA' hb' (fun i x => (hAr i x).trans (min_le_right _ _))
      fun i x => (hbr i x).trans (min_le_right _ _)
    set L := loopVariation e R c A b
    set f := discVariation e A' b' (D n)
    have h4 := (integrable_density (D n)).const_mul L
    have h5 : -L = ∫ y, (f y - L) * (D n).μ y := by
      have h5 : Integrable fun y => f y * (D n).μ y :=
        ((continuous_discVariation e (D n) hA' hb').mul
          (D n).contDiff_μ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => by
            rw [Pi.mul_apply, density_eq_zero (D n) fun h => hy (mem_closedBall_zero_iff.2 h),
              mul_zero])
      simp only [sub_mul]
      rw [integral_sub h5 h4, h0, integral_const_mul, (D n).integral_μ, mul_one, zero_sub]
    have h6 : ‖∫ y, (f y - L) * (D n).μ y‖ ≤ |L| / 2 := by
      refine (norm_integral_le_of_norm_le ((integrable_density (D n)).const_mul (|L| / 2))
        (ae_of_all _ fun y => ?_)).trans_eq ?_
      · by_cases hy : ‖y‖ ≤ 1
        · rw [norm_mul, Real.norm_of_nonneg ((D n).nonneg_μ y)]
          exact mul_le_mul_of_nonneg_right (h3 y hy) ((D n).nonneg_μ y)
        · simp [density_eq_zero (D n) hy]
      · rw [integral_const_mul, (D n).integral_μ, mul_one]
    rw [← h5, norm_neg, Real.norm_eq_abs] at h6
    linarith [abs_pos.2 hb0]

end Tori

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}

/-- **Countably many cylinder functions detect all one-forms** which are no covariant derivatives
for an irreducible connection, and their derivatives along a second such form vanish at no point of
the disc. -/
theorem QuaternionBundle.IsPart.exists_seq_detecting (h : F.IsPart e A₀) :
    ∃ D : ℕ → CylinderData U, ∀ a v b, F.IsConnection a → F.IsConnection v → F.IsConnection b →
      (∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0) →
      (∀ ξ, F.IsTest ξ → F.covForm a ξ ≠ v) → (∀ ξ, F.IsTest ξ → F.covForm a ξ ≠ b) →
        ∃ n, (∀ y, ‖y‖ ≤ 1 → discVariation e (A₀ + onPart U a) (onPart U v) (D n) y ≠ 0) ∧
          ∫ y, discVariation e (A₀ + onPart U a) (onPart U b) (D n) y * (D n).μ y ≠ 0 := by
  have := nonempty_cylinderData (M := U)
  have := h.preconnectedSpace
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x₀⟩⟩
  · refine ⟨fun _ => Classical.arbitrary _, fun a v b ha hv _ _ hv0 _ => ?_⟩
    obtain ⟨f, hf, hfv⟩ := h.exists_isTest_covForm_eq ha hv (ξ := 0) contMDiff_const (fun _ => rfl)
      (funext fun i => funext fun x => isEmptyElim x)
    exact absurd hfv (hv0 f hf)
  obtain ⟨Y, _, _, Φ, hΦ⟩ := F.forms.exists_dist_le_iff
  have hA {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) :
      InstantonFloer.Closed.IsConnection (A₀ + onPart U a) :=
    h.isConnection.add (h.isConnection_onPart ha)
  obtain ⟨D, hD⟩ := exists_seq_of_forall_dist_le (Z := {z : {f // F.forms.IsSmooth f} ×
      {f // F.forms.IsSmooth f} × {f // F.forms.IsSmooth f} // (F.IsConnection z.1.1 ∧
        F.IsConnection z.2.1.1 ∧ F.IsConnection z.2.2.1) ∧
      (∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm z.1.1 f = 0 → f = 0) ∧
        (∀ ξ, F.IsTest ξ → F.covForm z.1.1 ξ ≠ z.2.1.1) ∧
          ∀ ξ, F.IsTest ξ → F.covForm z.1.1 ξ ≠ z.2.2.1})
    (fun z => (Φ z.1.1, Φ z.1.2.1, Φ z.1.2.2)) (D := CylinderData U)
    (P := fun z D => (∀ y, ‖y‖ ≤ 1 →
      discVariation e (A₀ + onPart U z.1.1.1) (onPart U z.1.2.1.1) D y ≠ 0) ∧
        ∫ y, discVariation e (A₀ + onPart U z.1.1.1) (onPart U z.1.2.2.1) D y * D.μ y ≠ 0) <| by
    rintro ⟨⟨a, v, b⟩, ⟨ha, hv, hb⟩, hirr, hv0, hb0⟩
    obtain ⟨c, R, hc, hR, h1, h2⟩ := exists_loopVariation_ne_zero e x₀ (hA ha)
      (h.isIrreducible ha hirr) (h.isConnection_onPart hv) (h.isConnection_onPart hb)
      (fun ξ hξ h0 h1 => let ⟨f, hf, hfv⟩ := h.exists_isTest_covForm_eq ha hv hξ h0 h1
        hv0 f hf hfv)
      (fun ξ hξ h0 h1 => let ⟨f, hf, hfv⟩ := h.exists_isTest_covForm_eq ha hb hξ h0 h1
        hb0 f hf hfv)
    obtain ⟨D, r, hr, hD⟩ := exists_forall_discVariation_ne_zero e hc R hR (hA ha)
      (h.isConnection_onPart hv) (h.isConnection_onPart hb) h1 h2
    refine ⟨D, r, hr, fun ⟨⟨a', v', b'⟩, ⟨ha', hv', hb'⟩, _⟩ hz => ?_⟩
    have hle {f g : {f // F.forms.IsSmooth f}} (h : dist (Φ f) (Φ g) ≤ r) (i : Fin 3) (x : U) :
        ‖onPart U f.1 i x - onPart U g.1 i x‖ ≤ r :=
      (PiLp.norm_apply_le (f.1 x.1.1 - g.1 x.1.1) i).trans ((hΦ f g _ hr.le).1 h _)
    rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hz
    refine hD _ _ _ (hA ha') (h.isConnection_onPart hv') (h.isConnection_onPart hb')
      (fun i x => ?_) (hle hz.2.1) (hle hz.2.2)
    exact (congrArg norm (add_sub_add_left_eq_sub _ _ _)).trans_le (hle hz.1 i x)
  exact ⟨D, fun a v b ha hv hb hirr hv0 hb0 =>
    hD ⟨(⟨a, ha.1⟩, ⟨v, hv.1⟩, ⟨b, hb.1⟩), ⟨ha, hv, hb⟩, hirr, hv0, hb0⟩⟩

end FurtherProofs.Orbifold
