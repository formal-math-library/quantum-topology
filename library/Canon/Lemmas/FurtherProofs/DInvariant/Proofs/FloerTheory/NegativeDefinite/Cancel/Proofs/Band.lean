import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Crossing

/-!
# Cancelling inside a band

When no orbit from a critical point of the band other than the lower one of a crossing ends at
the upper one, the value at the upper one is lowered to just above that at the lower one, the
field kept; the two are then alone in a slab and are cancelled there.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_field_revalued`: values prescribed
  in a band for a given field.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsCrossing.exists_cancel_band`: the
  cancellation. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p q : M}
  {χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {Rp Rq ρ r a c T η : ℝ}
  {δ : EuclideanSpace ℝ (Fin 3) → ℝ} {O : Set M} {b d : ℝ}

/-- Values increasing along the connecting orbits of a pseudo-gradient are, squeezed by an
increasing affine map, the values at the critical points of a band of a function with the same
pseudo-gradient, equal to the old one outside and affine in it near those points. -/
theorem exists_field_revalued (hband : HandleCalculus.IsHeightBand 4 f O b d)
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X) (v : M → ℝ)
    (hv : ∀ x a z, Canon.IsCriticalPoint (𝓡 4) f a → Canon.IsCriticalPoint (𝓡 4) f z → a ≠ z →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 z) → v a < v z) :
    ∃ (g : M → ℝ) (C B : ℝ), IsMorseFunction (𝓡 4) g ∧ IsPseudoGradient g X ∧
      HandleCalculus.IsHeightBand 4 g O b d ∧ (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧
      (∀ z, Canon.IsCriticalPoint (𝓡 4) g z ↔ Canon.IsCriticalPoint (𝓡 4) f z) ∧ 0 < B ∧
      ∀ z ∈ O, Canon.IsCriticalPoint (𝓡 4) f z → g z = C + B * v z ∧
        ∃ A B' : ℝ, 0 < B' ∧ g =ᶠ[𝓝 z] fun x => A + B' * f x := by
  classical
  have hbd := hband.lt
  have hfs := hf.1
  obtain ⟨g₀, hg₀, hg₀X, hg₀iff, ε, hε, hg₀p⟩ :=
    HandleCalculus.exists_prescribed_criticalValues hf hX hφ v hv
  -- the levels
  obtain ⟨η, hη, hη4, hηC⟩ : ∃ η > 0, 4 * η < d - b ∧
      ∀ z ∈ {z | Canon.IsCriticalPoint (𝓡 4) f z} ∩ O, f z ∈ Ioo (b + 2 * η) (d - 2 * η) := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 4 * η < d - b :=
      nhdsWithin_le_nhds <| (continuous_const.mul continuous_id).continuousAt.eventually_lt
        continuousAt_const (by simpa using hbd)
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ {z | Canon.IsCriticalPoint (𝓡 4) f z} ∩ O,
        f z ∈ Ioo (b + 2 * η) (d - 2 * η) := by
      refine (hf.finite_setOf_isCriticalPoint.subset inter_subset_left).eventually_all.2
        fun z hz => ?_
      obtain ⟨h3, h4⟩ := hband.mem_Ioo z hz.2
      exact nhdsWithin_le_nhds <| ((continuous_const.add (continuous_const.mul
        continuous_id)).continuousAt.eventually_lt continuousAt_const (by simpa using h3)).and
        (continuousAt_const.eventually_lt (continuous_const.sub (continuous_const.mul
          continuous_id)).continuousAt (by simpa using h4))
    obtain ⟨η, ⟨h3, h4⟩, hη⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨η, hη, h3, h4⟩
  obtain ⟨R, hR, hRg⟩ : ∃ R > 0, ∀ x, |g₀ x| ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range hg₀.1.continuous).isBounded.subset_closedBall 0
    refine ⟨max R 1, lt_max_of_lt_right one_pos, fun x => ?_⟩
    have := hR ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  set B := ((d - b) / 2 - 2 * η) / R with hBdef
  have hB : 0 < B := div_pos (by linarith) hR
  have hBR : B * R = (d - b) / 2 - 2 * η := div_mul_cancel₀ _ hR.ne'
  set u : M → ℝ := fun x => (b + d) / 2 + B * g₀ x with hudef
  have hu : ∀ x, u x ∈ Icc (b + 2 * η) (d - 2 * η) := fun x => by
    have h1 := abs_le.1 (hRg x)
    constructor <;> simp only [hudef] <;>
      nlinarith [mul_le_mul_of_nonneg_left h1.1 hB.le, mul_le_mul_of_nonneg_left h1.2 hB.le]
  have hus : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_const.add (contMDiff_const.mul hg₀.1)
  -- the blend
  set σ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (b + η / 2)) / (η / 2))
  set τ : ℝ → ℝ := fun s => Real.smoothTransition ((d - η / 2 - s) / (η / 2))
  set w : ℝ → ℝ := fun s => σ s * τ s
  have hws : ContDiff ℝ ∞ w := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hσ1 : ∀ s, b + η ≤ s → σ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hτ1 : ∀ s, s ≤ d - η → τ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hw0 : ∀ s, s ≤ b + η / 2 ∨ d - η / 2 ≤ s → w s = 0 := fun s hs => by
    rcases hs with hs | hs
    · simp only [w, σ]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · simp only [w, τ]
      rw [Real.smoothTransition.zero_of_nonpos (x := (d - η / 2 - s) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  -- the steps of the blend push the right way
  have hsign : ∀ s, ∀ y ∈ Icc (b + 2 * η) (d - 2 * η), 0 ≤ deriv w s * (y - s) := fun s y hy => by
    rcases lt_or_ge s (b + 2 * η) with h1 | h1
    · have he : w =ᶠ[𝓝 s] σ := by
        filter_upwards [eventually_lt_nhds (show s < d - η by linarith)] with r hr
        simp [w, hτ1 r hr.le]
      have hm : Monotone σ := fun r r' hr => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
      rw [he.deriv_eq]
      exact mul_nonneg hm.deriv_nonneg (by linarith [hy.1])
    rcases le_or_gt s (d - 2 * η) with h2 | h2
    · have he : w =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_gt_nhds (show b + η < s by linarith),
          eventually_lt_nhds (show s < d - η by linarith)] with r hr hr'
        simp [w, hσ1 r hr.le, hτ1 r hr'.le]
      rw [he.deriv_eq, deriv_const, zero_mul]
    · have he : w =ᶠ[𝓝 s] τ := by
        filter_upwards [eventually_gt_nhds (show b + η < s by linarith)] with r hr
        simp [w, hσ1 r hr.le]
      have hm : Antitone τ := fun r r' hr => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
      rw [he.deriv_eq]
      exact mul_nonneg_of_nonpos_of_nonpos hm.deriv_nonpos (by linarith [hy.2])
  set F : M → ℝ := fun x => f x + w (f x) * (u x - f x)
  have hFs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F :=
    hfs.add ((hws.contMDiff.comp hfs).mul (hus.sub hfs))
  set g : M → ℝ := fun x => if x ∈ O then F x else f x
  set K := closure O ∩ f ⁻¹' Icc (b + η / 2) (d - η / 2)
  have hKO : K ⊆ O := fun x hx =>
    hband.mem_of_mem_closure hx.1 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hgout : ∀ x ∉ K, g =ᶠ[𝓝 x] f := fun x hx =>
    eventuallyEq_of_mem ((isClosed_closure.inter
      (isClosed_Icc.preimage hfs.continuous)).isOpen_compl.mem_nhds hx) fun y hy => by
      by_cases hyO : y ∈ O
      · show g y = f y
        have hy' : f y ∉ Icc (b + η / 2) (d - η / 2) := fun h => hy ⟨subset_closure hyO, h⟩
        simp only [g, if_pos hyO, F]
        rw [hw0 _ ((not_and_or.1 hy').imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le),
          zero_mul, add_zero]
      · exact if_neg hyO
  have hgin : ∀ {x}, x ∈ O → g =ᶠ[𝓝 x] F := fun hx =>
    eventuallyEq_of_mem (hband.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hx : x ∈ O
    · exact hFs.contMDiffAt.congr_of_eventuallyEq (hgin hx)
    · exact hfs.contMDiffAt.congr_of_eventuallyEq (hgout x fun h => hx (hKO h))
  have hpos : ∀ x, ¬Canon.IsCriticalPoint (𝓡 4) f x →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F x (X x) := fun x hx => by
    have hd : ∀ {h : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h →
        HasDerivAt (fun t => h (φ t x)) (differential (𝓡 4) 𝓘(ℝ, ℝ) h x (X x)) 0 := fun hh => by
      have := hφ.hasDerivAt_comp (hh.mdifferentiable (by simp)) x 0
      simpa only [hφ.map_zero] using this
    have hwd : HasDerivAt w (deriv w (f x)) (f (φ 0 x)) := by
      rw [hφ.map_zero]
      exact ((hws.differentiable (by simp)) _).hasDerivAt
    have e := hφ.differential_eq_of_hasDerivAt hFs (x := x)
      ((hd hfs).add ((hwd.comp (0 : ℝ) (hd hfs)).mul
        (((hd hg₀.1).const_mul B |>.const_add ((b + d) / 2)).sub (hd hfs))))
    rw [e]
    simp only [Function.comp_apply, Pi.sub_apply, hφ.map_zero]
    have h1 := hX.pos x hx
    have h2 := hg₀X.pos x ((hg₀iff x).not.2 hx)
    have h3 := mul_nonneg h1.le (hsign (f x) (u x) (hu x))
    obtain ⟨h4, h5⟩ := hw01 (f x)
    simp only [hudef] at h3
    set A := differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x)
    set A' := differential (𝓡 4) 𝓘(ℝ, ℝ) g₀ x (X x)
    have h6 : 0 < (1 - w (f x)) * A + w (f x) * (B * A') := by
      rcases eq_or_lt_of_le h5 with h | h
      · rw [h]; linarith [mul_pos hB h2]
      · linarith [mul_pos (sub_pos.2 h) h1, mul_nonneg h4 (mul_pos hB h2).le]
    nlinarith [h3, h6]
  -- at the critical points of the band the blend is the squeezed function
  have hgerm : ∀ {z}, Canon.IsCriticalPoint (𝓡 4) f z → z ∈ O → g =ᶠ[𝓝 z] u := fun {z} hz hzO => by
    obtain ⟨h1, h2⟩ := hηC z ⟨hz, hzO⟩
    filter_upwards [hgin hzO,
      hfs.continuous.continuousAt.eventually (eventually_gt_nhds (show b + η < f z by linarith)),
      hfs.continuous.continuousAt.eventually (eventually_lt_nhds (show f z < d - η by linarith))]
      with y h hy hy'
    rw [h]
    simp [F, w, hσ1 _ hy.le, hτ1 _ hy'.le]
  have hiff : ∀ z, Canon.IsCriticalPoint (𝓡 4) g z → Canon.IsCriticalPoint (𝓡 4) f z :=
    fun z hz => by
    by_contra hzf
    by_cases hzO : z ∈ O
    · rw [isCriticalPoint_iff_of_eventuallyEq (hgin hzO)] at hz
      have h0 : differential (𝓡 4) 𝓘(ℝ, ℝ) F z (X z) = 0 := by
        show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) F z (X z) = 0
        rw [hz.2]; rfl
      exact lt_irrefl _ (h0 ▸ hpos z hzf)
    · exact hzf ((isCriticalPoint_iff_of_eventuallyEq (hgout z fun h => hzO (hKO h))).1 hz)
  have hnd : ∀ z, Canon.IsCriticalPoint (𝓡 4) f z →
      IsNondegenerateCriticalPoint (𝓡 4) g z := fun z hz => by
    by_cases hzO : z ∈ O
    · exact HandleCalculus.isNondegenerateCriticalPoint_const_add_mul hB.ne'
        (hg₀.2 z ((hg₀iff z).2 hz)) (hgerm hz hzO)
    · exact (hf.2 z hz).congr_of_eventuallyEq (hgout z fun h => hzO (hKO h))
  have hgM : IsMorseFunction (𝓡 4) g := ⟨hgs, fun z hz => hnd z (hiff z hz)⟩
  refine ⟨g, (b + d) / 2, B, hgM,
    ⟨hX.contMDiff_field, fun z hz => hX.eq_zero z (hiff z hz), fun x hx => ?_⟩,
    hband.congr hgM hKO hgout (fun x hxO hx => ?_), fun z hz => hgout z fun h => hz (hKO h),
    fun z => ⟨hiff z, fun hz => (hnd z hz).2.2.1⟩, hB, fun z hzO hz => ?_⟩
  · have hxf : ¬Canon.IsCriticalPoint (𝓡 4) f x := fun h => hx (hnd x h).2.2.1
    by_cases hxO : x ∈ O
    · rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) g x = differential (𝓡 4) 𝓘(ℝ, ℝ) F x from
        (hgin hxO).mfderiv_eq]
      exact hpos x hxf
    · rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) g x = differential (𝓡 4) 𝓘(ℝ, ℝ) f x from
        (hgout x fun h => hxO (hKO h)).mfderiv_eq]
      exact hX.pos x hxf
  · rw [(hgerm (hiff x hx) hxO).eq_of_nhds]
    exact ⟨by linarith [(hu x).1], by linarith [(hu x).2]⟩
  · refine ⟨by rw [(hgerm hz hzO).eq_of_nhds, hudef]; simp only [(hg₀p z hz).1],
      (b + d) / 2 + B * (v z - ε * f z), B * ε, mul_pos hB hε, ?_⟩
    filter_upwards [hgerm hz hzO, (hg₀p z hz).2] with y hy hy'
    rw [hy, hudef]
    simp only [hy']
    ring

/-- **Cancellation inside a band.**  A crossing whose upper point receives orbits from no other
critical point of the band is cancelled, the other critical points of the band kept with values
that change affinely. -/
theorem IsCrossing.exists_cancel_band (h : IsCrossing f X φ p q χp χq Rp Rq ρ r a c T δ η)
    (hf : IsMorseFunction (𝓡 4) f) (hband : HandleCalculus.IsHeightBand 4 f O b d)
    (hinj : InjOn f ({z | Canon.IsCriticalPoint (𝓡 4) f z} ∩ O)) (hp : p ∈ O) (hq : q ∈ O)
    (hinto : ∀ x z, z ∈ O → Canon.IsCriticalPoint (𝓡 4) f z → z ≠ q →
      Tendsto (fun t => φ t x) atBot (𝓝 z) → Tendsto (fun t => φ t x) atTop (𝓝 q) → z = p)
    (huniq : ∀ x, Tendsto (fun t => φ t x) atBot (𝓝 p) →
      Tendsto (fun t => φ t x) atTop (𝓝 q) → ∃ t, x = φ t (χp.symm (lowerSection ρ 0))) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧ HandleCalculus.IsHeightBand 4 g O b d ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧ InjOn g ({z | Canon.IsCriticalPoint (𝓡 4) g z} ∩ O) ∧
      ∀ z ∈ O, (Canon.IsCriticalPoint (𝓡 4) g z ↔
        Canon.IsCriticalPoint (𝓡 4) f z ∧ z ≠ p ∧ z ≠ q) ∧
        (Canon.IsCriticalPoint (𝓡 4) g z →
          ∃ A B : ℝ, 0 < B ∧ g =ᶠ[𝓝 z] fun x => A + B * f x) := by
  classical
  have hfs := hf.1
  have hfin := hf.finite_setOf_isCriticalPoint
  have hpf : Canon.IsCriticalPoint (𝓡 4) f p :=
    h.pseudo.eq_zero_iff.1 ((h.lower.eq_zero_iff h.lower.mem_source).2 rfl)
  have hqf : Canon.IsCriticalPoint (𝓡 4) f q :=
    h.pseudo.eq_zero_iff.1 ((h.upper.eq_zero_iff h.upper.mem_source).2 rfl)
  obtain ⟨-, hval⟩ := h.connecting
  have hpq : f p < f q := (hval 0).1.trans (hval 0).2
  -- a new value just above the lower one
  obtain ⟨μ, ⟨hμq, hμ⟩, hμp⟩ : ∃ μ, (μ < f q ∧
      ∀ z ∈ {z | Canon.IsCriticalPoint (𝓡 4) f z}, f p < f z → μ < f z) ∧ f p < μ := by
    refine (Eventually.and (f := 𝓝[>] (f p)) (Eventually.and
      (nhdsWithin_le_nhds (eventually_lt_nhds hpq)) (hfin.eventually_all.2 fun z _ => ?_))
      self_mem_nhdsWithin).exists
    by_cases hz : f p < f z
    · exact Eventually.filter_mono nhdsWithin_le_nhds ((eventually_lt_nhds hz).mono fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => absurd h hz
  set v : M → ℝ := fun z => if z = q then μ else f z with hvdef
  have hv : ∀ x a z, Canon.IsCriticalPoint (𝓡 4) f a → Canon.IsCriticalPoint (𝓡 4) f z → a ≠ z →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 z) → v a < v z := by
    intro x a z ha hz haz h1 h2
    have hxc : ¬Canon.IsCriticalPoint (𝓡 4) f x := fun hxc => haz <| by
      simp only [h.pseudo.flow_eq_self h.isFlowOf hxc, tendsto_const_nhds_iff] at h1 h2
      exact h1.symm.trans h2
    have hmono := h.pseudo.monotone_height h.isFlowOf hfs x
    have hsm := h.pseudo.strictMono_height h.isFlowOf hfs hxc
    have hla : ∀ s, f a < f (φ s x) := fun s =>
      (hmono.le_of_tendsto ((hfs.continuous.tendsto _).comp h1) (s - 1)).trans_lt
        (hsm (by linarith))
    have hlz : ∀ s, f (φ s x) < f z := fun s =>
      (hsm (show s < s + 1 by linarith)).trans_le
        (hmono.ge_of_tendsto ((hfs.continuous.tendsto _).comp h2) (s + 1))
    have haz' : f a < f z := (hla 0).trans (hlz 0)
    rcases eq_or_ne a q with rfl | haq
    · simp only [hvdef, if_pos rfl, if_neg (Ne.symm haz)]
      exact hμq.trans haz'
    rcases eq_or_ne z q with rfl | hzq
    · simp only [hvdef, if_pos rfl, if_neg haz]
      by_cases haO : a ∈ O
      · obtain rfl := hinto x a haO ha haq h1 h2
        exact hμp
      · have hab : f a ≤ b := by
          by_contra hab
          obtain ⟨s, hs⟩ := (h2.eventually (hband.isOpen.eventually_mem hq)).exists
          have hsub := hband.subset_of_isPreconnected (isPreconnected_range
            (h.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const) :
              Continuous fun t => φ t x)) (by
              rintro _ ⟨t, rfl⟩
              exact ⟨(not_le.1 hab).trans (hla t), (hlz t).trans (hband.mem_Ioo _ hq).2⟩)
            ⟨_, ⟨s, rfl⟩, hs⟩
          exact haO (hband.mem_of_isCriticalPoint
            (mem_closure_of_tendsto h1 (Eventually.of_forall fun t => hsub ⟨t, rfl⟩)) ha)
        linarith [(hband.mem_Ioo p hp).1]
    · simpa only [hvdef, if_neg haq, if_neg hzq] using haz'
  obtain ⟨f₁, C, B, hf₁, hX₁, hband₁, hout₁, hiff₁, hB, hval₁⟩ :=
    exists_field_revalued hband hf h.pseudo h.isFlowOf v hv
  have hne : p ≠ q := fun e => hpq.ne (congrArg f e)
  have hvp : v p = f p := if_neg hne
  have hvq : v q = μ := if_pos rfl
  have hlt : f₁ p < f₁ q := by
    rw [(hval₁ p hp hpf).1, (hval₁ q hq hqf).1, hvp, hvq]
    linarith [mul_lt_mul_of_pos_left hμp hB]
  -- a slab about the two values
  have hfin₁ := hf₁.finite_setOf_isCriticalPoint
  obtain ⟨l, ⟨hbl, hl⟩, hlp⟩ : ∃ l, (b < l ∧ ∀ z ∈ {z | Canon.IsCriticalPoint (𝓡 4) f₁ z},
      f₁ z ≠ l ∧ (f₁ z < f₁ p → f₁ z < l)) ∧ l < f₁ p := by
    refine (Eventually.and (f := 𝓝[<] (f₁ p)) (Eventually.and
      (nhdsWithin_le_nhds (eventually_gt_nhds (hband₁.mem_Ioo p hp).1))
      (hfin₁.eventually_all.2 fun z _ => ?_)) self_mem_nhdsWithin).exists
    rcases lt_or_ge (f₁ z) (f₁ p) with hz | hz
    · exact Eventually.filter_mono nhdsWithin_le_nhds
        ((eventually_gt_nhds hz).mono fun _ h => ⟨h.ne, fun _ => h⟩)
    · exact eventually_mem_nhdsWithin.mono fun _ h =>
        ⟨(lt_of_lt_of_le h hz).ne', fun h' => absurd h' (not_lt.2 hz)⟩
  obtain ⟨u, ⟨hud, hu⟩, hqu⟩ : ∃ u, (u < d ∧ ∀ z ∈ {z | Canon.IsCriticalPoint (𝓡 4) f₁ z},
      f₁ z ≠ u ∧ (f₁ q < f₁ z → u < f₁ z)) ∧ f₁ q < u := by
    refine (Eventually.and (f := 𝓝[>] (f₁ q)) (Eventually.and
      (nhdsWithin_le_nhds (eventually_lt_nhds (hband₁.mem_Ioo q hq).2))
      (hfin₁.eventually_all.2 fun z _ => ?_)) self_mem_nhdsWithin).exists
    rcases lt_or_ge (f₁ q) (f₁ z) with hz | hz
    · exact Eventually.filter_mono nhdsWithin_le_nhds
        ((eventually_lt_nhds hz).mono fun _ h => ⟨h.ne', fun _ => h⟩)
    · exact eventually_mem_nhdsWithin.mono fun _ h =>
        ⟨(lt_of_le_of_lt hz h).ne, fun h' => absurd h' (not_lt.2 hz)⟩
  set O' := O ∩ f₁ ⁻¹' Ioo l u
  have hp' : p ∈ O' := ⟨hp, hlp, hlt.trans hqu⟩
  have hq' : q ∈ O' := ⟨hq, hlp.trans hlt, hqu⟩
  have honly : ∀ z ∈ O', Canon.IsCriticalPoint (𝓡 4) f₁ z → z = p ∨ z = q := by
    rintro z ⟨hzO, hzl, hzu⟩ hz
    have h1 : f₁ p ≤ f₁ z := not_lt.1 fun h' => hzl.not_gt ((hl z hz).2 h')
    have h2 : f₁ z ≤ f₁ q := not_lt.1 fun h' => hzu.not_gt ((hu z hz).2 h')
    have hzf := (hiff₁ z).1 hz
    refine or_iff_not_imp_right.2 fun hzq => hinj ⟨hzf, hzO⟩ ⟨hpf, hp⟩ ?_
    rw [(hval₁ z hzO hzf).1, (hval₁ p hp hpf).1, hvp] at h1
    rw [(hval₁ z hzO hzf).1, (hval₁ q hq hqf).1, hvq] at h2
    have e : v z = f z := if_neg hzq
    rw [e] at h1 h2
    have h1' : f p ≤ f z := le_of_mul_le_mul_left (by linarith) hB
    have h2' : f z ≤ μ := le_of_mul_le_mul_left (by linarith) hB
    exact le_antisymm (not_lt.1 fun h' => (hμ z hzf h').not_ge h2') h1'
  have h₁ : IsCrossing f₁ X φ p q χp χq Rp Rq ρ r a c T δ η :=
    { h with pseudo := hX₁, contMDiff_height := hf₁.1 }
  obtain ⟨g, K, hgs, -, hKO, hgeq, hnone⟩ := h₁.exists_cancel hf₁
    (hband.isOpen.inter (isOpen_Ioo.preimage hf₁.1.continuous)) (b := l) (d := u)
    (fun x hx => hx.2)
    (fun x hx hv' => ⟨hband₁.mem_of_mem_closure (closure_mono inter_subset_left hx)
      ⟨hbl.trans hv'.1, hv'.2.trans hud⟩, hv'⟩)
    (fun x hx hc => by
      rcases hx with hx | hx
      exacts [(hl x hc).1 hx, (hu x hc).1 hx])
    hp' hq' honly huniq
  have hKO' : K ⊆ O := hKO.trans inter_subset_left
  have hcrit : ∀ z, Canon.IsCriticalPoint (𝓡 4) g z → z ∉ K ∧
      Canon.IsCriticalPoint (𝓡 4) f₁ z := fun z hz => by
    have hzK : z ∉ K := fun hzK => hnone z (hKO hzK) hz
    exact ⟨hzK, (isCriticalPoint_iff_of_eventuallyEq (hgeq z hzK)).1 hz⟩
  have hgM : IsMorseFunction (𝓡 4) g := ⟨hgs, fun z hz =>
    (hf₁.2 z (hcrit z hz).2).congr_of_eventuallyEq (hgeq z (hcrit z hz).1)⟩
  have hgv : ∀ {z}, z ∈ O → Canon.IsCriticalPoint (𝓡 4) g z →
      Canon.IsCriticalPoint (𝓡 4) f z ∧ z ≠ p ∧ z ≠ q ∧ g z = C + B * f z := fun {z} hzO hz => by
    obtain ⟨hzK, hz₁⟩ := hcrit z hz
    have hzp : z ≠ p := fun e => hnone z (e ▸ hp') hz
    have hzq : z ≠ q := fun e => hnone z (e ▸ hq') hz
    refine ⟨(hiff₁ z).1 hz₁, hzp, hzq, ?_⟩
    rw [(hgeq z hzK).eq_of_nhds, (hval₁ z hzO ((hiff₁ z).1 hz₁)).1,
      show v z = f z from if_neg hzq]
  refine ⟨g, hgM, hband₁.congr hgM hKO' hgeq (fun z hzO hz => ?_),
    fun z hz => (hgeq z fun hzK => hz (hKO' hzK)).trans (hout₁ z hz), ?_,
    fun z hzO => ⟨⟨fun hz => ?_, ?_⟩, fun hz => ?_⟩⟩
  · rw [(hgeq z (hcrit z hz).1).eq_of_nhds]
    exact hband₁.mem_Ioo z hzO
  · rintro z ⟨hz, hzO⟩ z' ⟨hz', hzO'⟩ e
    obtain ⟨hzf, -, -, ez⟩ := hgv hzO hz
    obtain ⟨hzf', -, -, ez'⟩ := hgv hzO' hz'
    rw [ez, ez', add_right_inj, mul_right_inj' hB.ne'] at e
    exact hinj ⟨hzf, hzO⟩ ⟨hzf', hzO'⟩ e
  · obtain ⟨hzf, hzp, hzq, -⟩ := hgv hzO hz
    exact ⟨hzf, hzp, hzq⟩
  · rintro ⟨hzf, hzp, hzq⟩
    have hz₁ := (hiff₁ z).2 hzf
    have hzK : z ∉ K := fun hzK => by
      rcases honly z (hKO hzK) hz₁ with e | e
      exacts [hzp e, hzq e]
    exact (isCriticalPoint_iff_of_eventuallyEq (hgeq z hzK)).2 hz₁
  · obtain ⟨hzK, hz₁⟩ := hcrit z hz
    obtain ⟨A, B', hB', he⟩ := (hval₁ z hzO ((hiff₁ z).1 hz₁)).2
    exact ⟨A, B', hB', (hgeq z hzK).trans he⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
