/-
The longitude of a zero surgery moved next to the two basepoints.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitEndGap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.BandCoordinate
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeRegions
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.MovedFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleDuals

/-!
# The longitude next to the basepoints

A circle of a surface that crosses the meridian once is turned along the meridian until it crosses
it next to the two basepoints.  Then it is moved through them.

## Main results

* `FurtherNotions.KnotFloer.exists_turned_circle`: the isotopy.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open FloerAnalysis.Surgery (IsShift bandShift)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The points beside the core of a band** cross it: in the coordinates of the band their height
has a derivative that is not zero. -/
theorem exists_coordinate_besideCurve {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcore : ∀ s, G (s, 0) = c (Circle.exp s))
    (s : ℝ) : ∃ (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), v.2 ≠ 0 ∧ HasDerivAt q v 0 ∧ q 0 = (s, 0) ∧
      besideCurve c (Circle.exp s) =ᶠ[𝓝 0] G ∘ q := by
  have := SmoothEmbedding.isManifold_real S
  have hloc := hG.isLocalDiffeomorphAt (s, 0) (by simp)
  have hGx : G (s, 0) = c (Circle.exp s) := hcore s
  set x := c (Circle.exp s) with hx
  set V := velocity c (Circle.exp s) with hV
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j h => absurd (Subsingleton.elim i j) h
  have hV0 : V ≠ 0 := hfam.velocity_ne_zero 0 _
  -- the side points in the chart
  have hline : HasDerivAt (fun r : ℝ => chartAt ℂ x x + r * (Complex.I * V)) (Complex.I * V) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (Complex.I * V)).const_add
      (chartAt ℂ x x)
  have hline0 : chartAt ℂ x x + ((0 : ℝ) : ℂ) * (Complex.I * V) = chartAt ℂ x x := by simp
  have hσ0 : besideCurve c (Circle.exp s) 0 = x := by
    rw [besideCurve, ← hx, hline0]
    exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have htgt : chartAt ℂ x x + ((0 : ℝ) : ℂ) * (Complex.I * V) ∈ (chartAt ℂ x).target := by
    rw [hline0]
    exact mem_chart_target ℂ x
  have hσ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (besideCurve c (Circle.exp s)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x).symm
        (chartAt ℂ x x + ((0 : ℝ) : ℂ) * (Complex.I * V)) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ x).open_target.mem_nhds htgt)
    exact h1.comp (0 : ℝ) (f := fun r : ℝ => chartAt ℂ x x + (r : ℂ) * (Complex.I * V))
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.contMDiffAt
  have hsrc : besideCurve c (Circle.exp s) 0 ∈ hloc.localInverse.source := by
    rw [hσ0, ← hGx]
    exact hloc.localInverse_mem_source
  set q : ℝ → ℝ × ℝ := fun r => hloc.localInverse (besideCurve c (Circle.exp s) r) with hq
  have hd : HasDerivAt q (deriv q 0) 0 :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp 0 hσ)).differentiableAt
        (by simp)).hasDerivAt
  have hq0 : q 0 = (s, 0) := by
    simp only [hq, hσ0, ← hGx]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : besideCurve c (Circle.exp s) =ᶠ[𝓝 0] G ∘ q := by
    filter_upwards [hσ.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with r hr
    exact (hloc.localInverse_right_inv hr).symm
  refine ⟨q, deriv q 0, fun h0 => ?_, hd, hq0, hnear⟩
  -- the two derivatives
  have h1 : HasDerivAt (fun r => chartAt ℂ x (besideCurve c (Circle.exp s) r)) (Complex.I * V) 0 :=
    hline.congr_of_eventuallyEq <| by
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        ((chartAt ℂ x).open_target.mem_nhds htgt)] with r hr
      exact (chartAt ℂ x).right_inv hr
  have h2 : HasDerivAt (fun r => chartAt ℂ x (besideCurve c (Circle.exp s) r))
      (bandDeriv G (s, 0) (deriv q 0)) 0 := by
    have := hG.hasFDerivAt_bandDeriv (s, 0)
    rw [hGx] at this
    exact (this.comp_hasDerivAt_of_eq 0 hd hq0.symm).congr_of_eventuallyEq
      (hnear.mono fun r hr => congrArg (chartAt ℂ x) hr)
  have h3 : V = bandDeriv G (s, 0) (1, 0) :=
    hG.velocity_eq (hfam.contMDiff 0) ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
      (Eventually.of_forall fun r => (hcore r).symm)
  have h4 : deriv q 0 = (deriv q 0).1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h0])
  have h5 := h1.unique h2
  rw [h4, map_smul, ← h3, Complex.real_smul] at h5
  have h6 := mul_right_cancel₀ hV0 h5
  simpa using congrArg Complex.im h6

/-- **Turning a band** along its core, which moves the core by the angle `τ` and rests off the
band. -/
theorem exists_coreTurn {G : ℝ × ℝ → S} (hG : IsBand G) (τ : ℝ) :
    ∃ (R : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (χ : ℝ → ℝ), Manifold.IsSmoothlyIsotopicRefl R ∧
      Continuous χ ∧ χ 0 = τ ∧ (∀ p : ℝ × ℝ, |p.2| < 1 → R (G p) = G (p.1 + χ p.2, p.2)) ∧
      ∀ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → R x = x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let σ : ℝ → ℝ → ℝ := fun u r => u * (τ * χ r)
  have hσ : ContDiff ℝ ∞ (uncurry σ) :=
    contDiff_fst.mul (contDiff_const.mul (χ.contDiff.comp contDiff_snd))
  have hshift : ∀ u, IsShift (1 / 2) (σ u) := fun u =>
    ⟨by norm_num, contDiff_const.mul (contDiff_const.mul χ.contDiff), fun r hr => ⟨0, by
      simp only [σ, χ.zero_of_le_dist (x := r) (by simpa [Real.dist_eq, χ] using hr), mul_zero,
        Int.cast_zero, zero_mul]⟩⟩
  refine ⟨hG.shiftDiffeomorph (hshift 1), σ 1,
    .of_family (Ψ := fun u => hG.shiftDiffeomorph (hshift u))
      (hG.contMDiff_bandShift_prod hσ hshift) (fun x => ?_) fun _ => rfl,
    (hshift 1).contDiff.continuous, ?_, fun p hp => hG.bandShift_apply _ hp,
    fun x hx => Surgery.bandShift_of_notMem _ hx⟩
  · show bandShift G (σ 0) x = x
    by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
    · exact Surgery.bandShift_of_notMem _ hx
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hG.bandShift_apply _ hp]
      simp only [σ, zero_mul, add_zero]
  · simp only [σ, one_mul, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [χ])),
      mul_one]

/-- **A circle moved through two basepoints.**  It crosses the circle `b i` once and misses the
other circles of the family.  The basepoints lie in the regions on the two sides of `b i` at a point
off the set `A`.  Then an isotopy of the surface takes the circle to one through the basepoints,
which cut it into an arc that misses `A` and one that misses the family. -/
theorem exists_turned_circle [CompactSpace S] {d : ℕ} {A : Set S} (hA : IsClosed A)
    {b : Fin d → Circle → S} (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    (hbd : Pairwise fun k l => Disjoint (range (b k)) (range (b l))) {δ : Circle → S}
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) {i : Fin d} {s t m : Circle}
    (hst : b i s = δ t) (honce : range (b i) ∩ range δ = {b i s})
    (hoff : ∀ k, k ≠ i → Disjoint (range (b k)) (range δ)) (hcross : crossingSign (b i) δ s t ≠ 0)
    (hm : b i m ∉ A) {w z : S} (hwz : w ≠ z) {ε : ℝ} (hε : ε ≠ 0)
    (hside : ∀ᶠ r : ℝ in 𝓝[>] 0,
      besideCurve (b i) m (ε * r) ∈ connectedComponentIn (A ∪ circleSet b)ᶜ w ∧
        besideCurve (b i) m (-(ε * r)) ∈ connectedComponentIn (A ∪ circleSet b)ᶜ z) :
    ∃ (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (x y : ℝ), Manifold.IsSmoothlyIsotopicRefl φ ∧ x < y ∧
      y < x + 2 * π ∧ (∀ θ ∈ Icc x y, φ (δ (Circle.exp θ)) ∉ A) ∧
        (∀ θ ∈ Icc y (x + 2 * π), φ (δ (Circle.exp θ)) ∉ circleSet b) ∧
          (φ (δ (Circle.exp x)) = z ∧ φ (δ (Circle.exp y)) = w ∨
            φ (δ (Circle.exp x)) = w ∧ φ (δ (Circle.exp y)) = z) := by
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective s
  obtain ⟨m₀, rfl⟩ := Circle.exp_surjective m
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective t
  obtain ⟨G, hG, hG0, -, hGb⟩ := FurtherProofs.ContactClass.exists_isBand_of_circles hb hbd
    isClosed_empty fun k => disjoint_empty _
  obtain ⟨R, χ, hR, hχ, hχ0, hRG, hRoff⟩ := exists_coreTurn (hG i) (m₀ - s₀)
  set O := (A ∪ circleSet b)ᶜ with hO
  have hGi : ∀ p : ℝ × ℝ, |p.2| < 1 → (G i p ∈ circleSet b ↔ p.2 = 0) := fun p hp => by
    simp only [circleSet, mem_iUnion, hGb i _ p hp, exists_eq_left']
  have hRb : ∀ x, R x ∈ circleSet b → x ∈ circleSet b := fun x hx => by
    by_cases hx' : ∀ p : ℝ × ℝ, |p.2| < 1 → G i p ≠ x
    · rwa [hRoff x hx'] at hx
    · push Not at hx'
      obtain ⟨p, hp, rfl⟩ := hx'
      rw [hRG p hp] at hx
      exact (hGi p hp).2 ((hGi (p.1 + χ p.2, p.2) hp).1 hx)
  -- a box about the mark, and its two halves
  have hbox : ∀ᶠ p in 𝓝 ((m₀, 0) : ℝ × ℝ), G i p ∉ A ∧ |p.2| < 1 :=
    ((hG i).contMDiff.continuous.continuousAt.eventually
      (hA.isOpen_compl.mem_nhds (by rw [hG0]; exact hm))).and
        ((continuous_snd.abs.tendsto' _ 0 (by simp)).eventually_lt_const one_pos)
  obtain ⟨η, hη0, hη⟩ := Metric.eventually_nhds_iff_ball.1 hbox
  set B := Metric.ball ((m₀, 0) : ℝ × ℝ) η with hB
  have hhalf : ∀ {e : ℝ} {p p' : ℝ × ℝ} {y : S}, p ∈ B → 0 < e * p.2 → p' ∈ B → 0 < e * p'.2 →
      G i p ∈ connectedComponentIn O y → G i p' ∈ connectedComponentIn O y :=
      fun {e p p' y} hp hp0 hp' hp0' h => by
    have hc : Convex ℝ (B ∩ {q : ℝ × ℝ | 0 < e * q.2}) := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun q : ℝ × ℝ => e * q.2)
        ⟨fun q q' => by simp [mul_add], fun k q => by simp [mul_left_comm]⟩ 0)
    have hsub : G i '' (B ∩ {q : ℝ × ℝ | 0 < e * q.2}) ⊆ O := by
      rintro _ ⟨q, ⟨hq, hq0 : 0 < e * q.2⟩, rfl⟩ (h' | h')
      · exact (hη q hq).1 h'
      · rw [(hGi q (hη q hq).2).1 h', mul_zero] at hq0
        exact lt_irrefl _ hq0
    rw [connectedComponentIn_eq h]
    exact (hc.isPreconnected.image _ (hG i).contMDiff.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨p, ⟨hp, hp0⟩, rfl⟩ hsub ⟨p', ⟨hp', hp0'⟩, rfl⟩
  -- the regions of the two halves
  obtain ⟨q, v, hv, hq, hq0, hqG⟩ := exists_coordinate_besideCurve (hG i) (hb i) (hG0 i) m₀
  have hmul : HasDerivAt (fun r : ℝ => ε * r) ε 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
  have hqε : HasDerivAt (fun r : ℝ => v.2 * ε * (q (ε * r)).2) (v.2 * ε * (v.2 * ε)) 0 := by
    have h1 : HasDerivAt (fun r => (q r).2) v.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    exact (h1.comp_of_eq 0 hmul (by simp)).const_mul _
  have hve : v.2 * ε ≠ 0 := mul_ne_zero hv hε
  have hcont : Tendsto (fun r : ℝ => ε * r) (𝓝 0) (𝓝 0) := by simpa using hmul.continuousAt.tendsto
  have hqB : ∀ᶠ r : ℝ in 𝓝 0, q r ∈ B ∧ besideCurve (b i) (Circle.exp m₀) r = G i (q r) :=
    (hq.continuousAt.eventually (hq0 ▸ Metric.ball_mem_nhds _ hη0)).and hqG
  have hneg : Tendsto (fun r : ℝ => -(ε * r)) (𝓝 0) (𝓝 0) := by simpa using hcont.neg
  obtain ⟨r, ⟨⟨hr₁, hr₂⟩, hr₃⟩, hr₄, hr₅⟩ := ((hside.and (FarFloer.Signs.eventually_straddle hqε
    (mul_self_pos.2 hve))).and (((hcont.eventually hqB).and (hneg.eventually hqB)).filter_mono
      nhdsWithin_le_nhds)).exists
  rw [hr₄.2] at hr₁
  rw [hr₅.2] at hr₂
  have e0 : v.2 * ε * (q (ε * 0)).2 = 0 := by rw [mul_zero, hq0, mul_zero]
  rw [e0, mul_neg] at hr₃
  have hreg₁ : ∀ p ∈ B, 0 < v.2 * ε * p.2 → G i p ∈ connectedComponentIn O w := fun p hp hp0 =>
    hhalf hr₄.1 hr₃.2 hp hp0 hr₁
  have hreg₂ : ∀ p ∈ B, v.2 * ε * p.2 < 0 → G i p ∈ connectedComponentIn O z := fun p hp hp0 =>
    hhalf (e := -(v.2 * ε)) hr₅.1 (by rw [neg_mul]; exact neg_pos.2 hr₃.1) hp
      (by rw [neg_mul]; exact neg_pos.2 hp0) hr₂
  -- the crossing
  obtain ⟨k, u, -, hk, hk0, hkG, hku⟩ := FloerTheory.AbsoluteGrading.exists_coordinate (hG i) hδ
    (p := (s₀, 0)) (by simp) (hst ▸ (hG0 i s₀).symm)
  have hu : u.2 ≠ 0 := fun h0 => hcross (by
    have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hb hbd
    have h3 : velocity (b i) (Circle.exp s₀) = bandDeriv (G i) (s₀, 0) (1, 0) :=
      (hG i).velocity_eq (hfam.contMDiff i)
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
        (Eventually.of_forall fun r => (hG0 i r).symm)
    have h4 : u = u.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h0])
    rw [h4, map_smul, ← h3, Complex.real_smul] at hku
    rw [crossingSign, hku, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_im, sign_zero]
    rfl)
  -- the turned circle near the mark
  set Q : ℝ → ℝ × ℝ := fun r => ((k r).1 + χ (k r).2, (k r).2) with hQ
  have hQ0 : Q 0 = (m₀, 0) := by simp [hQ, hk0, hχ0]
  have hQc : ContinuousAt Q 0 := by
    have h1 := hk.continuousAt
    exact (h1.fst.add (hχ.continuousAt.comp h1.snd)).prodMk h1.snd
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), Q r ∈ B ∧ R (δ (Circle.exp (t₀ + r))) = G i (Q r) := by
    have hB0 : B ∈ 𝓝 (Q 0) := by
      rw [hQ0]
      exact Metric.ball_mem_nhds _ hη0
    filter_upwards [hQc.eventually hB0, hkG] with r h1 h2
    refine ⟨h1, ?_⟩
    rw [Circle.exp_add, show δ (Circle.exp t₀ * Circle.exp r) = G i (k r) from h2]
    exact hRG (k r) (hη _ h1).2
  have huk : HasDerivAt (fun r => u.2 * (k r).2) (u.2 * u.2) 0 :=
    HasDerivAt.const_mul _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hk)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨r₀, ⟨hr₀, hr₀'⟩, hr₀0, hr₀1⟩ := ((FarFloer.Signs.eventually_straddle huk
    (mul_self_pos.2 hu)).and (Ioo_mem_nhdsGT (lt_min hρ0 Real.pi_pos))).exists
  rw [hk0, mul_zero] at hr₀ hr₀'
  have hQr : ∀ r, |r| ≤ r₀ → Q r ∈ B ∧ R (δ (Circle.exp (t₀ + r))) = G i (Q r) := fun r hr =>
    hρ (by rw [Real.dist_eq, sub_zero]; exact hr.trans_lt (hr₀1.trans_le (min_le_left _ _)))
  have hπ : r₀ < π := hr₀1.trans_le (min_le_right _ _)
  have hOo : IsOpen O := (hA.union (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hb l).contMDiff.continuous).isClosed)).isOpen_compl
  have hmem : ∀ {x y : S}, x ∈ connectedComponentIn O y → y ∈ O := fun {x y} h => by
    by_contra hy
    rw [connectedComponentIn_eq_empty hy] at h
    exact h
  have fin : ∀ {w' z' : S}, w' ≠ z' → G i (Q r₀) ∈ connectedComponentIn O w' →
      G i (Q (-r₀)) ∈ connectedComponentIn O z' →
      ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl φ ∧
        (∀ θ ∈ Icc (t₀ - r₀) (t₀ + r₀), φ (δ (Circle.exp θ)) ∉ A) ∧
        (∀ θ ∈ Icc (t₀ + r₀) (t₀ - r₀ + 2 * π), φ (δ (Circle.exp θ)) ∉ circleSet b) ∧
        φ (δ (Circle.exp (t₀ - r₀))) = z' ∧ φ (δ (Circle.exp (t₀ + r₀))) = w' :=
      fun {w' z'} hne hw hz => by
    have h₁ := (hQr r₀ (abs_of_pos hr₀0).le).2
    have h₂ := (hQr (-r₀) (by rw [abs_neg, abs_of_pos hr₀0])).2
    rw [← sub_eq_add_neg] at h₂
    obtain ⟨ψ, hψw, hψz, hψ, -, hψi⟩ := Surgery.exists_diffeomorph_pair hOo (w := G i (Q r₀))
      (z := G i (Q (-r₀))) (fun h => by
        have h' : (k r₀).2 = (k (-r₀)).2 := ((hG i).injective _ _
          (hη _ (hQr r₀ (abs_of_pos hr₀0).le).1).2
          (hη _ (hQr (-r₀) (by rw [abs_neg, abs_of_pos hr₀0])).1).2 h).1
        rw [h'] at hr₀'
        exact hr₀.not_gt hr₀') hne (hmem hw) (hmem hz) hw hz
    have hψT : ∀ {T : Set S}, T ⊆ Oᶜ → ∀ p, ψ p ∈ T → p ∈ T := fun {T} hT p hp => by
      rwa [ψ.injective (hψ (ψ p) (hT hp))] at hp
    rw [← h₁] at hψw
    rw [← h₂] at hψz
    refine ⟨R.trans ψ, hR.trans hψi, fun θ hθ h => ?_, fun θ hθ h => ?_, hψz, hψw⟩
    · have h₃ := hQr (θ - t₀) (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rw [add_sub_cancel] at h₃
      exact (hη _ h₃.1).1 (h₃.2 ▸ hψT (fun x hx hx' => hx' (Or.inl hx)) _ h)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hRb _ (hψT (fun x hx hx' => hx' (Or.inr hx)) _ h))
      rcases eq_or_ne l i with rfl | hli
      · have h₃ : δ (Circle.exp θ) ∈ range (b l) ∩ range δ := ⟨hl, mem_range_self _⟩
        rw [honce, mem_singleton_iff, hst] at h₃
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hδ.isEmbedding.injective h₃)
        have h₄ : (0 : ℝ) < n := by nlinarith [hθ.1, Real.pi_pos]
        have h₅ : (n : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
        exact (Int.cast_pos.1 h₄).not_ge (Int.lt_add_one_iff.1 (by exact_mod_cast h₅))
      · exact disjoint_left.1 (hoff l hli) hl (mem_range_self _)
  have hsgn : ∀ {e x : ℝ}, 0 < e * u.2 → 0 < u.2 * x → 0 < e * x := fun {e x} h₁ h₂ => by
    have h₃ := mul_pos h₁ h₂
    rw [show e * u.2 * (u.2 * x) = e * x * (u.2 * u.2) by ring] at h₃
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hu)).1 h₃
  have hB₁ := (hQr r₀ (abs_of_pos hr₀0).le).1
  have hB₂ := (hQr (-r₀) (by rw [abs_neg, abs_of_pos hr₀0])).1
  have hr₀n : 0 < u.2 * -(k (-r₀)).2 := by linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hve hu) with h | h
  · have h' : 0 < -(v.2 * ε) * u.2 := by linarith
    obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := fin hwz.symm
      (hreg₂ _ hB₁ (by have := hsgn h' hr₀'; show v.2 * ε * (k r₀).2 < 0; linarith))
      (hreg₁ _ hB₂ (by have := hsgn h' hr₀n; show 0 < v.2 * ε * (k (-r₀)).2; linarith))
    exact ⟨φ, _, _, h₁, by linarith, by linarith, h₂, h₃, Or.inr ⟨h₄, h₅⟩⟩
  · obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := fin hwz (hreg₁ _ hB₁ (hsgn h hr₀'))
      (hreg₂ _ hB₂ (by have := hsgn h hr₀n; show v.2 * ε * (k (-r₀)).2 < 0; linarith))
    exact ⟨φ, _, _, h₁, by linarith, by linarith, h₂, h₃, Or.inl ⟨h₄, h₅⟩⟩

end FurtherNotions.KnotFloer

end
