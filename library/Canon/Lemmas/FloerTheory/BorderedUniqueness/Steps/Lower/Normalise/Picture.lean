/-
The plane model of a slide off a closed set.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ArcPlane
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.CurveSlides
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc

/-!
# The plane model of a slide

A slide of a circle over a circle is read in the round pants of its chart, a slide of an arc over a
circle in the bent model annulus.  Both charts are turned positive by complex conjugation, which
keeps the three level curves and the region between them.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_disc_of_preconnected`: a positive chart.
* `FloerTheory.BorderedUniqueness.Lower.exists_slidePlane`: the model of a slide.
-/

open Set Function Metric Complex FloerAnalysis
open FloerTheory.BorderedUniqueness.Glue (IsSlideOff)
open FloerTheory.BorderedMoves (slideAnnulus slideProfile)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **A positive chart.**  Near a connected set a chart with injective derivatives is a disc,
possibly after complex conjugation. -/
theorem exists_disc_of_preconnected {Q : ℂ → X} {V T : Set ℂ} (hV : IsOpen V) (hQi : InjOn Q V)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V)
    (hQd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z)) (hT : IsPreconnected T)
    (hTV : T ⊆ V) :
    ∃ σ : ℂ → ℂ, (σ = id ∨ σ = conj) ∧
      ∃ O, BP.IsDisc (Q ∘ σ) O ∧ σ '' T ⊆ O ∧ O ⊆ σ ⁻¹' V := by
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det
  have hne : ∀ z ∈ V, D z ≠ 0 := fun z hz h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hQd z hz (hv.trans (map_zero _).symm))
  set Vp : Set ℂ := {z ∈ V | 0 < D z}
  set Vm : Set ℂ := {z ∈ V | D z < 0}
  have hopen : IsOpen Vp ∧ IsOpen Vm := by
    refine ⟨isOpen_iff_mem_nhds.2 fun z hz => ?_, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [HS.eventually_det_sign hV hQ hQd hz.1, hV.mem_nhds hz.1] with w hw hwV
      exact ⟨hwV, hw.2 hz.2⟩
    · filter_upwards [HS.eventually_det_sign hV hQ hQd hz.1, hV.mem_nhds hz.1] with w hw hwV
      exact ⟨hwV, (hne w hwV).lt_or_gt.resolve_right fun h => not_lt.2 (hw.1 h).le hz.2⟩
  rcases hT.subset_or_subset hopen.1 hopen.2
      (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2.le hz'.2)
      (fun z hz => (hne z (hTV hz)).lt_or_gt.symm.imp (fun h => ⟨hTV hz, h⟩) fun h => ⟨hTV hz, h⟩)
    with hp | hm
  · exact ⟨id, Or.inl rfl, Vp, ⟨hopen.1, hQ.mono fun z hz => hz.1, hQi.mono fun z hz => hz.1,
      fun z hz => hz.2⟩, by rwa [image_id], fun z hz => hz.1⟩
  · have hlin : (conj : ℂ → ℂ) = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
    refine ⟨conj, Or.inr rfl, conj ⁻¹' Vm, ⟨hopen.2.preimage Complex.continuous_conj, ?_, ?_, ?_⟩,
      ?_, fun z hz => hz.1⟩
    · refine hQ.comp ?_ fun z hz => hz.1
      rw [hlin]
      exact (ContinuousLinearMap.contMDiff _).contMDiffOn
    · exact hQi.comp (fun a _ b _ h => RingHom.injective _ h) fun z hz => hz.1
    · intro z hz
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q (conj z) :=
        (hQ.contMDiffAt (hV.mem_nhds hz.1)).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conj : ℂ → ℂ) z := by
        rw [hlin]; exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
      rw [mfderiv_comp z hm1 hm2, mfderiv_eq_fderiv, hlin, ContinuousLinearMap.fderiv]
      have key : ∀ f : ℂ →ₗ[ℝ] ℂ, LinearMap.det f < 0 →
          0 < LinearMap.det (f ∘ₗ Complex.conjAe.toLinearMap) := fun f hf => by
        rw [LinearMap.det_comp, det_conjAe]
        linarith
      exact key _ hz.2
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, Complex.conj_conj]
      exact hm hz

/-- The three circles of round pants are the level curves of a slide plane. -/
theorem isSlidePlane_pants (p : HS.PantsShape) {O : Set ℂ} (hO : IsOpen O) (hp : p.pants ⊆ O) :
    IsSlidePlane (fun x => -((x - p.oldLeft) * (x - p.oldRight)))
      (fun x => -((x - p.outLeft) * (x - p.outRight))) ((p.keptLeft + p.keptRight) / 2)
      ((p.keptRight - p.keptLeft) / 2) p.oldRight O p.pants := by
  obtain ⟨L, a, b, c, d, R, h1, h2, h3, h4, h5⟩ := p
  have hd : ∀ (x y X : ℝ), deriv (fun X => -((X - x) * (X - y))) X = -((X - x) + (X - y)) := by
    intro x y X
    refine ((((hasDerivAt_id' X).sub_const x).mul ((hasDerivAt_id' X).sub_const y)).neg.congr_deriv
      ?_).deriv
    ring
  refine ⟨((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).neg,
    ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).neg,
    by show 0 < (d - c) / 2; linarith, by show b < (c + d) / 2 - (d - c) / 2; linarith, by simp, ?_,
    fun X (hX : b < X) => ?_, fun X hX => ?_, fun X hX => ?_, fun X (hX : X < b) hf => ?_,
    fun X (hX : X < b) t ht he => ?_, fun X (hX : (c + d) / 2 < X) e hee t ht he => ?_, hO, ?_, hp,
    fun z hl ho hr => ?_⟩
  · simp only [hd]
    linarith
  · nlinarith [mul_pos (show 0 < X - a by linarith) (sub_pos.2 hX)]
  · obtain ⟨hX1, hX2⟩ := hX
    dsimp only at hX1 hX2
    nlinarith [mul_pos (show 0 < X - L by linarith) (show 0 < R - X by linarith)]
  · obtain ⟨hX1, hX2⟩ := hX
    dsimp only at hX1 hX2 ⊢
    nlinarith [mul_pos (show 0 < c - L by linarith) (show 0 < R - X by linarith),
      mul_nonneg (show 0 ≤ X - c by linarith) (show 0 ≤ R - d by linarith)]
  · have ha : a ≤ X := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ a - L by linarith) (show 0 ≤ R - X by linarith),
      mul_nonneg (show 0 ≤ X - a by linarith) (show 0 ≤ R - b by linarith)]
  · dsimp only at he
    simp only [hd]
    have hq : 0 ≤ (1 - t) * ((b - L) * (R - b)) :=
      mul_nonneg (by linarith [ht.2]) (mul_nonneg (by linarith) (by linarith))
    have hid : ((1 - t) * -((X - L) + (X - R)) + t * -((X - a) + (X - b))) * (b - X) =
        (1 - t) * ((b - L) * (R - b)) + (b - X) ^ 2 := by linear_combination -he
    nlinarith [pow_pos (sub_pos.2 hX) 2]
  · dsimp only at he ⊢
    simp only [hd]
    set m := (c + d) / 2 with hm
    set r := (d - c) / 2
    have hq : 0 ≤ (1 - t) * ((m - L) * (R - m)) + t * (r ^ 2 + e) :=
      add_nonneg (mul_nonneg (by linarith [ht.2]) (mul_nonneg (by linarith) (by linarith)))
        (mul_nonneg ht.1 (by positivity))
    have hid : ((1 - t) * -((X - L) + (X - R)) - t * (2 * (X - m))) * (m - X) =
        (1 - t) * ((m - L) * (R - m)) + t * (r ^ 2 + e) + (m - X) ^ 2 := by linear_combination -he
    nlinarith [pow_pos (sub_pos.2 hX) 2]
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc : ∀ x y, Continuous (HS.roundForm x y) := fun x y => by unfold HS.roundForm; fun_prop
      exact (isClosed_le (hc _ _) continuous_const).inter
        ((isClosed_le continuous_const (hc _ _)).inter (isClosed_le continuous_const (hc _ _)))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ))
        (r := |L| + |R| + (R - L))).subset fun z hz => ?_
      obtain ⟨hz, -, -⟩ := hz
      rw [HS.roundForm_eq] at hz
      dsimp only at hz
      have hre : |z.re| ≤ |L| + |R| := abs_le.2
        ⟨by nlinarith [neg_abs_le L, abs_nonneg R], by nlinarith [le_abs_self R, abs_nonneg L]⟩
      have him : |z.im| ≤ R - L := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (2 * z.re - L - R), sq_nonneg (R - L)]) (by linarith)
      rw [mem_closedBall_zero_iff]
      linarith [Complex.norm_le_abs_re_add_abs_im z]
  · refine Or.inl ⟨?_, ?_, ?_⟩ <;> rw [HS.roundForm_eq] <;> dsimp only at hl ho hr ⊢ <;>
      nlinarith

/-- **The plane model of a slide.**  A slide off a closed set of a circle or of an arc over a
circle is read in a disc off that set and off the other curves. -/
theorem exists_slidePlane {avoid : Set X} (havoid : IsClosed avoid) {n m : ℕ} {ι : Type*} [Finite ι]
    [DecidableEq ι]
    {a : Fin n → Circle → X} {a' : Fin m → Circle → X} {l l' : ι → Circle → X}
    (ha : ∀ i, Continuous (a i)) (hl : ∀ i, Continuous (l i))
    (h : IsSlideOff avoid a l a' l') :
    ∃ (s : Fin n ⊕ ι) (j : Fin n) (R' : Set X) (f q : ℝ → ℝ) (c r r₁ : ℝ) (O C : Set ℂ)
      (χ : ℂ → X), s ≠ .inl j ∧ IsSlidePlane f q c r r₁ O C ∧ BP.IsDisc χ O ∧
      Disjoint (χ '' O) avoid ∧ sphere (c : ℂ) r ⊆ O ∧ χ '' sphere (c : ℂ) r = range (a j) ∧
      (∀ k, k ≠ s → k ≠ .inl j → Disjoint (χ '' O) (range (Sum.elim a l k))) ∧
      (∀ z ∈ O, χ z ∈ range (Sum.elim a l s) ↔ z.im ^ 2 = f z.re) ∧
      (∀ z ∈ O, χ z ∈ R' ↔ z.im ^ 2 = q z.re) ∧
      range (Sum.elim a l s) \ χ '' O = R' \ χ '' O ∧
      (∀ i, range (l' i) = if Sum.inr i = s then R' else range (l i)) ∧
      (range (range ∘ a') = range fun i => if Sum.inl i = s then R' else range (a i)) := by
  classical
  rcases h with ⟨hll, σ, i, j, hij, hk, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ |
    ⟨haa, i, j, U, g, hll, hU, hsub, hinj, hg, hd, hgj, hav, hli, haj, hend, hout⟩
  · obtain ⟨p, ψ, O₀, hψ, hpO, himg, hC, hB, hA⟩ :=
      HS.exists_pantsDisc hU hsub hinj hP hd hbd
    rw [← himg, disjoint_union_right] at hav
    set K : Set X := (avoid ∪ ⋃ i, range (l i)) ∪
      ⋃ k ∈ {k : Fin n | k ≠ i ∧ k ≠ j}, range (a k)
    have hK : IsClosed K := (havoid.union (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hl k)).isClosed)).union ((toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (ha k)).isClosed)
    have hpK : p.pants ⊆ ψ ⁻¹' Kᶜ := fun z hz => by
      have hm := mem_image_of_mem ψ hz
      rintro ((h' | h') | h')
      · exact disjoint_left.1 hav.1 hm h'
      · exact disjoint_left.1 hav.2 hm h'
      · obtain ⟨k, hk', hz'⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (hdis k hk'.1 hk'.2) (himg ▸ hm) hz'
    set O : Set ℂ := O₀ ∩ ψ ⁻¹' Kᶜ
    have hO : IsOpen O :=
      hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hK.isOpen_compl
    have hOp : p.pants ⊆ O := subset_inter hpO hpK
    have hround : ∀ {x y : ℝ} (z : ℂ),
        z ∈ HS.roundCircle x y ↔ z.im ^ 2 = -((z.re - x) * (z.re - y)) := fun z => by
      show HS.roundForm _ _ z = 0 ↔ _
      rw [HS.roundForm_eq]
      constructor <;> intro h' <;> linarith
    have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt
    have := p.kept_lt; have := p.keptRight_lt
    have hbd' : ∀ {x y : ℝ} {z : ℂ}, x ≤ y → z ∈ HS.roundCircle x y → ∀ u v : ℝ,
        ((x - u) * (x - v) ≤ 0 → (y - u) * (y - v) ≤ 0 → HS.roundForm u v z ≤ 0) ∧
          (0 ≤ (x - u) * (x - v) → 0 ≤ (y - u) * (y - v) → 0 ≤ HS.roundForm u v z) := by
      intro x y z hxy hz u v
      obtain ⟨h1, h2⟩ := HS.roundForm_mem_uIcc (p := u) (q := v) hxy hz
      simp only [HS.roundForm_eq, ofReal_re, ofReal_im, zero_pow two_ne_zero, add_zero] at h1 h2 ⊢
      exact ⟨fun hx hy => h2.trans (max_le hx hy), fun hx hy => (le_min hx hy).trans h1⟩
    have hsubP : ∀ {z : ℂ}, (z ∈ HS.roundCircle p.outLeft p.outRight ∨
        z ∈ HS.roundCircle p.oldLeft p.oldRight ∨ z ∈ HS.roundCircle p.keptLeft p.keptRight) →
          z ∈ p.pants := fun {z} hz => by
      rcases hz with e | e | e <;> refine ⟨(hbd' (by linarith) e _ _).1 ?_ ?_,
        (hbd' (by linarith) e _ _).2 ?_ ?_, (hbd' (by linarith) e _ _).2 ?_ ?_⟩ <;> nlinarith
    have hmem : ∀ {x y : ℝ} {R : Set X}, HS.roundCircle x y ⊆ p.pants →
        ψ '' HS.roundCircle x y = R → ∀ z ∈ O, ψ z ∈ R ↔ z.im ^ 2 = -((z.re - x) * (z.re - y)) := by
      intro x y R hxy e z hz
      rw [← e, ← hround, hψ.injOn.mem_image_iff (hxy.trans hpO) hz.1]
    have hsph : sphere ((((p.keptLeft + p.keptRight) / 2 : ℝ)) : ℂ)
        ((p.keptRight - p.keptLeft) / 2) = HS.roundCircle p.keptLeft p.keptRight :=
      ext fun z => (HS.roundForm_eq_zero_iff p.kept_lt.le z).symm
    have hOK : Disjoint (ψ '' O) K := disjoint_left.2 (forall_mem_image.2 fun z hz => hz.2)
    have hcov : ∀ {x y : ℝ}, HS.roundCircle x y ⊆ p.pants →
        (ψ '' HS.roundCircle x y) \ ψ '' O = ∅ :=
      fun hxy => sdiff_eq_empty.2 (image_mono (hxy.trans hOp))
    refine ⟨.inl j, i, range (a' (σ j)), _, _, _, _, _, O, p.pants, ψ,
      fun e => hij (Sum.inl_injective e).symm, isSlidePlane_pants p hO hOp,
      hψ.mono hO inter_subset_left, hOK.mono_right fun x hx => Or.inl (Or.inl hx),
      hsph ▸ fun z hz => hOp (hsubP (.inr (.inr hz))), hsph ▸ hA, ?_,
      hmem (fun z hz => hsubP (.inr (.inl hz))) hB, hmem (fun z hz => hsubP (.inl hz)) hC, ?_,
      fun k => by simpa using hll k, ?_⟩
    · rintro (k | k) hk₁ hk₂
      · exact hOK.mono_right fun x hx => Or.inr (mem_biUnion
          (show k ∈ {k : Fin n | k ≠ i ∧ k ≠ j} from ⟨by simpa using hk₂, by simpa using hk₁⟩) hx)
      · exact hOK.mono_right fun x hx => Or.inl (Or.inr (mem_iUnion_of_mem k hx))
    · rw [show range (Sum.elim a l (.inl j)) = _ from hB.symm, ← hC,
        hcov fun z hz => hsubP (.inr (.inl hz)), hcov fun z hz => hsubP (.inl hz)]
    · rw [← σ.surjective.range_comp (range ∘ a')]
      refine congrArg range (funext fun k => ?_)
      rcases eq_or_ne k j with rfl | hkj
      · simp
      · simp [hkj, hk k hkj]
  · obtain ⟨b, hold, hnew⟩ : ∃ b : Bool,
        (range (l i) ∩ g '' slideAnnulus =
          g '' (slideAnnulus ∩ {z | z.im = if b then slideProfile z.re else 2})) ∧
        range (l' i) ∩ g '' slideAnnulus =
          g '' (slideAnnulus ∩ {z | z.im = if b then 2 else slideProfile z.re}) := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, by simpa using h1, by simpa using h2⟩
      · exact ⟨true, by simpa using h2, by simpa using h1⟩
    obtain ⟨q, C, hCdom, hCsph, hCann, hCmid, hpts, hcirc, hCconj, hplane⟩ := exists_arcPlane b
    set A : Set ℂ := slideAnnulus
    have hA : IsCompact A := Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage continuous_norm)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset fun z hz =>
        mem_closedBall_zero_iff.2 hz.2)
    have hnewc : IsClosed (g '' (A ∩ {z | z.im = if b then 2 else slideProfile z.re})) := by
      refine ((hA.inter_right ?_).image_of_continuousOn
        (hg.continuousOn.mono (inter_subset_left.trans hsub))).isClosed
      have := contDiff_slideProfile.continuous
      exact isClosed_eq Complex.continuous_im (by cases b <;> simp <;> fun_prop)
    set N₀ : Set X := range (l i) ∪ g '' (A ∩ {z | z.im = if b then 2 else slideProfile z.re})
    have hN₀ : IsClosed N₀ := (isCompact_range (hl i)).isClosed.union hnewc
    have hN₀' : range (l' i) ⊆ N₀ := fun x hx => by
      by_cases hxA : x ∈ g '' A
      · exact Or.inr (hnew.subset ⟨hx, hxA⟩)
      · exact Or.inl (hout.subset ⟨hx, hxA⟩).1
    set K : Set X := (avoid ∪ ⋃ k ∈ {k : ι | k ≠ i}, range (l k)) ∪
      ⋃ k ∈ {k : Fin n | k ≠ j}, range (a k)
    have hK : IsClosed K := (havoid.union ((toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (hl k)).isClosed)).union ((toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (ha k)).isClosed)
    set N : Set ℂ := (U ∩ g ⁻¹' Kᶜ) ∩ ball 0 4 ∩ ((closedBall 0 1)ᶜ ∪ (U ∩ g ⁻¹' N₀ᶜ))
    have hNopen : IsOpen N :=
      ((hg.continuousOn.isOpen_inter_preimage hU hK.isOpen_compl).inter isOpen_ball).inter
        (isClosed_closedBall.isOpen_compl.union
          (hg.continuousOn.isOpen_inter_preimage hU hN₀.isOpen_compl))
    -- on the unit circle neither arc passes
    have hfar : ∀ {w : ℂ}, ‖w‖ ≤ 1 →
        w.im ≠ (if b then slideProfile w.re else 2) ∧
          w.im ≠ if b then 2 else slideProfile w.re := by
      intro w hw
      have h1 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
      have h2 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
      have h3 : slideProfile w.re = -3 := by
        rw [← add_zero (slideProfile w.re), ← bentHeight_sq, bentHeight_of_le (by nlinarith)]
        ring
      cases b <;> simp [h3] <;> constructor <;> intro e <;> linarith
    have hNgood : ∀ {w : ℂ}, w ∈ A → ‖w‖ < 4 → w ∈ N := fun {w} hw hw4 => by
      refine ⟨⟨⟨hsub hw, ?_⟩, mem_ball_zero_iff.2 hw4⟩, ?_⟩
      · have hm := mem_image_of_mem g hw
        rintro ((h' | h') | h')
        · exact disjoint_left.1 hav hm h'
        · obtain ⟨k, hk', hz'⟩ := mem_iUnion₂.1 h'
          exact disjoint_left.1 (hli k hk') hm hz'
        · obtain ⟨k, hk', hz'⟩ := mem_iUnion₂.1 h'
          exact disjoint_left.1 (haj k hk') hm hz'
      · by_cases h1 : ‖w‖ ≤ 1
        · refine Or.inr ⟨hsub hw, ?_⟩
          rintro (h' | ⟨v, hv, e⟩)
          · obtain ⟨v, hv, e⟩ := hold.subset ⟨h', mem_image_of_mem g hw⟩
            exact (hfar h1).1 (hinj (hsub hv.1) (hsub hw) e ▸ hv.2)
          · exact (hfar h1).2 (hinj (hsub hv.1) (hsub hw) e ▸ hv.2)
        · exact Or.inl (by simpa using h1)
    set Φ : ℂ → ℂ := arcCoord b
    set V : Set ℂ := bentDomain ∩ Φ ⁻¹' U
    have hΦc := (contDiffOn_arcCoord b).continuousOn
    have hV : IsOpen V := hΦc.isOpen_inter_preimage isOpen_bentDomain hU
    have hΦs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ V :=
      (contDiffOn_arcCoord b).contMDiffOn.mono inter_subset_left
    have hQi : InjOn (g ∘ Φ) V := fun z hz w hw e => by
      rw [← planeCoord_arcCoord b hz.1, ← planeCoord_arcCoord b hw.1]
      exact congrArg (planeCoord b) (hinj hz.2 hw.2 e)
    have hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g ∘ Φ) V := hg.comp hΦs fun z hz => hz.2
    have hQd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ Φ) z) := fun z hz => by
      have hΦd : DifferentiableAt ℝ Φ z := ((contDiffOn_arcCoord b).contDiffAt
        (isOpen_bentDomain.mem_nhds hz.1)).differentiableAt (by simp)
      have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (Φ z) :=
        (hg.contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
      rw [mfderiv_comp z hgd hΦd.mdifferentiableAt]
      refine (hd _ hz.2).comp ?_
      rw [mfderiv_eq_fderiv]
      have heq : (planeCoord b ∘ Φ) =ᶠ[nhds z] id := by
        filter_upwards [isOpen_bentDomain.mem_nhds hz.1] with w hw using planeCoord_arcCoord b hw
      have hpd : DifferentiableAt ℝ (planeCoord b) (Φ z) :=
        (contDiff_planeCoord b).differentiable (by simp) _
      have hcomp := (fderiv_comp z hpd hΦd).symm.trans (heq.fderiv_eq.trans fderiv_id)
      exact LeftInverse.injective (g := fderiv ℝ (planeCoord b) (Φ z)) fun v =>
        DFunLike.congr_fun hcomp v
    set T : Set ℂ := planeCoord b '' A
    have hTV : T ⊆ V := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := arcCoord_planeCoord b (height_gt b hw.2)
      exact ⟨h1, (congrArg (· ∈ U) h2).mpr (hsub hw)⟩
    have hAc : IsPreconnected A := by
      rw [show A = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Icc (1 : ℝ) 4 ×ˢ univ) from ?_]
      · exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)
      · refine Subset.antisymm (fun w hw => ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩,
          Complex.norm_mul_exp_arg_mul_I w⟩) ?_
        rintro _ ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩
        show ‖(x : ℂ) * Complex.exp (θ * Complex.I)‖ ∈ Icc (1 : ℝ) 4
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hx.1])]
        exact hx
    obtain ⟨σ, hσ, O₁, hdisc, hTO, hO₁V⟩ := exists_disc_of_preconnected hV hQi hQ hQd
      (hAc.image _ (contDiff_planeCoord b).continuous.continuousOn) hTV
    have hσc : Continuous σ := by
      rcases hσ with rfl | rfl
      exacts [continuous_id, Complex.continuous_conj]
    have hσσ : ∀ z, σ (σ z) = z := by
      rcases hσ with rfl | rfl <;> simp
    have hσre : ∀ z, (σ z).re = z.re ∧ (σ z).im ^ 2 = z.im ^ 2 := by
      rcases hσ with rfl | rfl <;> simp
    have hσC : ∀ {z}, z ∈ C → σ z ∈ C := fun {z} hz => by
      rcases hσ with rfl | rfl
      exacts [hz, hCconj z hz]
    set O : Set ℂ := O₁ ∩ σ ⁻¹' (bentDomain ∩ Φ ⁻¹' N)
    have hO : IsOpen O := hdisc.isOpen.inter
      ((hΦc.isOpen_inter_preimage isOpen_bentDomain hNopen).preimage hσc)
    have hCA : ∀ {z}, z ∈ C → Φ z ∈ A := fun {z} hz => ⟨(hCann z hz).1, (hCann z hz).2.le⟩
    have hCO : C ⊆ O := fun z hz => by
      have hz' := hσC hz
      have hT : σ z ∈ T := ⟨Φ (σ z), hCA hz', planeCoord_arcCoord b (hCdom hz')⟩
      exact ⟨hTO ⟨σ z, hT, hσσ z⟩, hCdom hz', hNgood (hCA hz') (hCann _ hz').2⟩
    set χ : ℂ → X := (g ∘ Φ) ∘ σ
    have hmem : ∀ {R : Set X} {cv : ℂ → ℝ}, R ⊆ N₀ → R ∩ g '' A = g '' (A ∩ {w | w.im = cv w}) →
        (∀ w : ℂ, ‖w‖ ≤ 1 → w.im ≠ cv w) → ∀ z ∈ O, (χ z ∈ R ↔ (Φ (σ z)).im = cv (Φ (σ z))) := by
      rintro R cv hRN hR hnear z ⟨-, -, ⟨⟨hwU, -⟩, hw4⟩, hw⟩
      set w := Φ (σ z)
      have hwA : 1 < ‖w‖ → w ∈ A := fun h1 => ⟨h1.le, (mem_ball_zero_iff.1 hw4).le⟩
      constructor
      · intro hx
        have h1 : 1 < ‖w‖ := by
          rcases hw with h' | h'
          · simpa using h'
          · exact absurd (hRN hx) h'.2
        obtain ⟨v, hv, e⟩ := hR.subset ⟨hx, mem_image_of_mem g (hwA h1)⟩
        exact hinj (hsub hv.1) hwU e ▸ hv.2
      · intro he
        exact (hR.superset (mem_image_of_mem g
          ⟨hwA (not_le.1 fun h1 => hnear w h1 he), he⟩)).1
    have hOK : Disjoint (χ '' O) K :=
      disjoint_left.2 (forall_mem_image.2 fun z hz => hz.2.2.1.1.2)
    have hsph : σ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
      rcases hσ with rfl | rfl
      · exact image_id _
      · refine Subset.antisymm (image_subset_iff.2 fun z hz => by simpa using hz) fun z hz =>
          ⟨conj z, by simpa using hz, Complex.conj_conj z⟩
    refine ⟨.inr i, j, range (l' i), arcLeft (arcShift b), q, 0, 1, arcRoot (arcShift b), O, C, χ,
      Sum.inr_ne_inl, hplane O hO hCO, hdisc.mono hO inter_subset_left,
      hOK.mono_right fun x hx => Or.inl (Or.inl hx), ?_, ?_, ?_, fun z hz => ?_, fun z hz => ?_,
      ?_, fun k => ?_, ?_⟩
    · rw [ofReal_zero]; exact hCsph.trans hCO
    · rw [ofReal_zero, image_comp, hsph, image_comp, hcirc, hgj]
    · rintro (k | k) hk₁ hk₂
      · exact hOK.mono_right fun x hx =>
          Or.inr (mem_biUnion (show k ∈ {k : Fin n | k ≠ j} by simpa using hk₂) hx)
      · exact hOK.mono_right fun x hx => Or.inl (Or.inr
          (mem_biUnion (show k ∈ {k : ι | k ≠ i} by simpa using hk₁) hx))
    · rw [← (hσre z).1, ← (hσre z).2, (hpts _ hz.2.1).1]
      exact hmem subset_union_left hold (fun w hw => (hfar hw).1) z hz
    · rw [← (hσre z).1, ← (hσre z).2, (hpts _ hz.2.1).2]
      exact hmem hN₀' hnew (fun w hw => (hfar hw).2) z hz
    · -- outside the middle the two arcs coincide
      have hmid : ∀ {w : ℂ}, w ∈ A → g w ∉ χ '' O →
          (w.im = (if b then slideProfile w.re else 2) ∨
            w.im = if b then 2 else slideProfile w.re) → slideProfile w.re = 2 := by
        intro w hw hwO hwe
        by_cases hre : w.re ^ 2 ≤ 9
        · refine absurd ⟨σ (planeCoord b w), hCO (hσC (hCmid w hw hre hwe)), ?_⟩ hwO
          show g (Φ (σ (σ (planeCoord b w)))) = g w
          rw [hσσ, show Φ (planeCoord b w) = w from
            (arcCoord_planeCoord b (height_gt b hw.2)).2]
        · rw [← add_zero (slideProfile w.re), ← bentHeight_sq,
            bentHeight_of_ge (le_of_not_ge hre)]
          ring
      refine Subset.antisymm ?_ ?_
      · rintro x ⟨hx, hxO⟩
        refine ⟨?_, hxO⟩
        by_cases hxA : x ∈ g '' A
        · obtain ⟨w, ⟨hw, hwe⟩, rfl⟩ := hold.subset ⟨hx, hxA⟩
          have h2 := hmid hw hxO (Or.inl hwe)
          exact (hnew.superset (mem_image_of_mem g ⟨hw, by simpa [h2] using hwe⟩)).1
        · exact (hout.superset ⟨hx, hxA⟩).1
      · rintro x ⟨hx, hxO⟩
        refine ⟨?_, hxO⟩
        by_cases hxA : x ∈ g '' A
        · obtain ⟨w, ⟨hw, hwe⟩, rfl⟩ := hnew.subset ⟨hx, hxA⟩
          have h2 := hmid hw hxO (Or.inr hwe)
          exact (hold.superset (mem_image_of_mem g ⟨hw, by simpa [h2] using hwe⟩)).1
        · exact (hout.subset ⟨hx, hxA⟩).1
    · rcases eq_or_ne k i with rfl | hki
      · simp
      · simpa [hki] using hll k hki
    · simpa [Function.comp_def] using haa

end FloerTheory.BorderedUniqueness.Lower

end
