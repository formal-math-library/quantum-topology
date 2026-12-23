/-
The bands of an oriented smoothing and their picture.
-/
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands
import Canon.Lemmas.Homfly.SpaceValue.Normals
import Canon.Lemmas.Homfly.SpaceValue.Value

/-!
# The picture of an oriented smoothing

At a crossing of bands in standard position in the standard cube the bands of the oriented
smoothing can be chosen to show, with their normal field, the arcs of the smoothing with the
normals of the vertical field, and to agree with the crossing bands outside the cube.

## Main results

* `Homfly.SpaceValue.exists_smoothing`: the bands.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein Knot
open Knot.BallCurve (vec)
open KauffmanSphere (zeroArcs)
open scoped ContDiff Manifold Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace SpaceValue

open Writhe (unitNormal unitNormal_smul smoothArcs smoothArcs_apply normalField verticalField)

/-- A sign that is constant near every point is constant. -/
theorem forall_or_forall {P Q : ℝ → Prop} (hP : IsOpen {s | P s}) (hQ : IsOpen {s | Q s})
    (h : ∀ s, P s ∨ Q s) (hPQ : ∀ s, P s → ¬Q s) : (∀ s, P s) ∨ ∀ s, Q s := by
  have hc : {s | P s}ᶜ = {s | Q s} := by
    ext s
    exact ⟨(h s).resolve_left, fun hq hp => hPQ s hp hq⟩
  rcases isClopen_iff.1 (⟨⟨hc ▸ hQ⟩, hP⟩ : IsClopen {s | P s}) with e | e
  · exact Or.inr fun s => (h s).resolve_left fun hp => (e ▸ hp : s ∈ (∅ : Set ℝ))
  · exact Or.inl fun s => show s ∈ {s | P s} from e ▸ mem_univ s

/-- Where the hill vanishes it has no slope. -/
theorem deriv_hill_of_eq_zero {x : ℝ} (h : hill x = 0) : deriv hill x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => h ▸ hill_nonneg y)

/-- Where the rounded absolute value is the absolute value it has its slope. -/
theorem deriv_smoothAbs_of_eq_abs {u : ℝ} (h : smoothAbs u = |u|) :
    (0 < u → deriv smoothAbs u = 1) ∧ (u < 0 → deriv smoothAbs u = -1) := by
  have hd : HasDerivAt smoothAbs (deriv smoothAbs u) u :=
    ((contDiff_smoothAbs.differentiable (by simp)) u).hasDerivAt
  constructor <;> intro hu
  · have hm : IsLocalMin (fun y => smoothAbs y - y) u := Eventually.of_forall fun y => by
      show smoothAbs u - u ≤ smoothAbs y - y
      rw [h, abs_of_pos hu]
      linarith [le_abs_self y, abs_le_smoothAbs y]
    linarith [hm.hasDerivAt_eq_zero (hd.sub (hasDerivAt_id' u))]
  · have hm : IsLocalMin (fun y => smoothAbs y + y) u := Eventually.of_forall fun y => by
      show smoothAbs u + u ≤ smoothAbs y + y
      rw [h, abs_of_neg hu]
      linarith [neg_abs_le y, abs_le_smoothAbs y]
    linarith [hm.hasDerivAt_eq_zero (hd.add (hasDerivAt_id' u))]

/-- The strands of the smoothing lie on the arcs of the smoothing. -/
theorem smoothArcs_mem_zeroArcs (r : Fin 2) (x : ℝ) : smoothArcs r x ∈ zeroArcs := by
  fin_cases r <;> refine ⟨by simp [smoothArcs_apply], ?_⟩ <;>
    simp [smoothArcs_apply] <;> ring_nf <;>
    first
      | rw [abs_of_pos (smoothAbs_pos x)]
      | rw [abs_neg, abs_of_pos (smoothAbs_pos x)]

/-- The velocity of a strand of the smoothing has coordinate sum one. -/
theorem deriv_smoothArcs_add (r : Fin 2) (x : ℝ) :
    deriv (smoothArcs r) x 2 = 0 ∧ deriv (smoothArcs r) x 0 + deriv (smoothArcs r) x 1 = 1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, smoothArcs r = smoothingArc σ := by
    fin_cases r <;> exact ⟨_, rfl⟩
  rw [hσ, (Writhe.hasDerivAt_smoothingArc σ x).deriv]
  simp
  ring

/-- A curve in the arcs of the smoothing runs along one of the strands. -/
theorem exists_deriv_eq_of_mem_zeroArcs {γ : ℝ → R3} {v : R3} {s : ℝ} (hd : HasDerivAt γ v s)
    (h : ∀ᶠ u in 𝓝 s, γ u ∈ zeroArcs) :
    ∃ r x, γ s = smoothArcs r x ∧ v = (v 0 + v 1) • deriv (smoothArcs r) x := by
  obtain ⟨h2, habs⟩ : γ s ∈ zeroArcs := h.self_of_nhds
  have hne : γ s 1 - γ s 0 ≠ 0 := fun e => by
    rw [e, abs_zero] at habs
    linarith [smoothAbs_pos (γ s 0 + γ s 1)]
  obtain ⟨r, hr⟩ : ∃ r : Fin 2, ∀ p ∈ zeroArcs, 0 < (p 1 - p 0) * (γ s 1 - γ s 0) →
      p = smoothArcs r (p 0 + p 1) := by
    rcases hne.lt_or_gt with hn | hn
    · refine ⟨1, fun p hp hpos => ?_⟩
      obtain ⟨hp2, hpa⟩ := hp
      rw [abs_of_neg (neg_of_mul_pos_left hpos hn.le)] at hpa
      ext k
      fin_cases k <;> simp [smoothArcs_apply, ← hpa, hp2]
    · refine ⟨0, fun p hp hpos => ?_⟩
      obtain ⟨hp2, hpa⟩ := hp
      rw [abs_of_pos (pos_of_mul_pos_left hpos hn.le)] at hpa
      ext k
      fin_cases k <;> simp [smoothArcs_apply, ← hpa, hp2] <;> ring
  have hk : ∀ k : Fin 3, HasDerivAt (fun u => γ u k) (v k) s := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hd
  have hsgn : ∀ᶠ u in 𝓝 s, 0 < (γ u 1 - γ u 0) * (γ s 1 - γ s 0) :=
    continuousAt_const.eventually_lt
      (((hk 1).continuousAt.sub (hk 0).continuousAt).mul continuousAt_const) (mul_self_pos.2 hne)
  have hev : γ =ᶠ[𝓝 s] fun u => smoothArcs r (γ u 0 + γ u 1) := by
    filter_upwards [h, hsgn] with u hu hu' using hr _ hu hu'
  refine ⟨r, _, hev.eq_of_nhds, ?_⟩
  exact hd.unique ((((Writhe.isPicture_smoothArcs.contDiff r).differentiable (by simp)
    _).hasDerivAt.scomp s ((hk 0).add (hk 1))).congr_of_eventuallyEq hev)

/-- The vertical coordinate of the cross product of horizontal vectors. -/
def turn (T w : R3) : ℝ :=
  T 0 * w 1 - T 1 * w 0

/-- The unit normal of two horizontal vectors in positive order is vertical. -/
theorem unitNormal_of_turn_pos {T w : R3} (hT : T 2 = 0) (hw : w 2 = 0) (h : 0 < turn T w) :
    unitNormal T w = vertical := by
  have e : cross T w = turn T w • vertical := by
    ext k
    fin_cases k <;> simp [cross, turn, vertical, hT, hw]
  have hv : ‖vertical‖ = 1 := by simp [vertical, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [unitNormal, e, norm_smul, Real.norm_of_nonneg h.le, hv, mul_one, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]

/-- Independent horizontal vectors have an order. -/
theorem turn_ne_zero {T w : R3} (h : LinearIndependent ℝ ![T, w]) (hT : T 2 = 0) (hw : w 2 = 0) :
    turn T w ≠ 0 := fun h0 => Writhe.cross_ne_zero_of_indep h (by
  ext k
  fin_cases k <;> simp [cross, hT, hw]
  exact h0)

/-- A periodic curve does not have a coordinate sum which only grows. -/
theorem not_forall_pos_deriv {γ : ℝ → R3} (hγ : Differentiable ℝ γ) (hp : Periodic γ 1) {σ : ℝ}
    (h : ∀ u, 0 < σ * (deriv γ u 0 + deriv γ u 1)) : False := by
  have hd : ∀ u, HasDerivAt (fun u => σ * (γ u 0 + γ u 1))
      (σ * (deriv γ u 0 + deriv γ u 1)) u := fun u =>
    (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      (hγ u).hasDerivAt).add ((EuclideanSpace.proj (1 : Fin 3) :
        R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (hγ u).hasDerivAt)).const_mul σ
  have hmono := strictMono_of_deriv_pos fun u => by rw [(hd u).deriv]; exact h u
  have := hmono (zero_lt_one (α := ℝ))
  simp only [← hp 0, zero_add] at this
  exact lt_irrefl _ this

variable {n : ℕ} {b : Fin n → ℝ × ℝ → R3} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- At a point on the arcs of the smoothing a crossing band runs along a strand of the smoothing,
horizontally and with its first edge to one side. -/
theorem core_smoothing_point (hb : IsBandFamily 𝓘(ℝ, R3) b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = overStrip (x, s))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = underStrip (y, s))
    (hP : bandSet b ∩ standardBall = crossingTangle ∩ standardBall) {i : Fin n} {u : ℝ}
    (hu : core b i u ∈ standardBall) (hz : core b i u ∈ zeroArcs) :
    ∃ r x, ∃ p > (0 : ℝ), core b i u = smoothArcs r x ∧
      deriv (core b i) u = p • deriv (smoothArcs r) x ∧ side b i u 2 = 0 ∧
      0 < turn (deriv (core b i) u) (side b i u) := by
  obtain ⟨r, x, hx, p, hp, e, hd, hs⟩ := core_crossing_point hb hc₁ hc₂ (σ := 1)
    (fun x hx s hs => by rw [hover x hx s hs]; ext k; fin_cases k <;> simp [overStrip])
    (fun x hx s hs => by rw [hunder x hx s hs]; ext k; fin_cases k <;> simp [underStrip])
    (exists_strip_of_mem hb hover hunder hP (by simp) hu)
  obtain ⟨hz2, hz01⟩ : core b i u ∈ zeroArcs := hz
  rw [e] at hz2 hz01
  have h0 : hill x = 0 := by
    fin_cases r <;> simpa [heightArcs] using hz2
  have hA : smoothAbs x = |x| := by
    fin_cases r <;> simp [heightArcs] at hz01 <;> linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, hill_zero] at h0; exact one_ne_zero h0
  have hh := deriv_hill_of_eq_zero h0
  obtain ⟨r', hr', hr''⟩ : ∃ r', heightArcs 1 r x = smoothArcs r' x ∧
      deriv (heightArcs 1 r) x = deriv (smoothArcs r') x := by
    have hsm : ∀ r' : Fin 2, ∃ σ, smoothArcs r' = smoothingArc σ ∧
        (r' = 0 → σ = 1) ∧ (r' = 1 → σ = -1) := fun r' => by
      fin_cases r' <;> exact ⟨_, rfl, by simp, by simp⟩
    rcases hx0.lt_or_gt with hneg | hpos
    · have hd' := (deriv_smoothAbs_of_eq_abs hA).2 hneg
      rw [abs_of_neg hneg] at hA
      fin_cases r
      · refine ⟨0, ?_, ?_⟩
        · ext k
          fin_cases k <;> simp [heightArcs, smoothArcs_apply, hA, h0]
        · obtain ⟨σ, hσ, hσ0, -⟩ := hsm 0
          simp only [Fin.zero_eta, hσ, hσ0 rfl, (Writhe.hasDerivAt_smoothingArc 1 x).deriv,
            (hasDerivAt_heightArcs 1 x).1.deriv, hh, hd']
          ext k
          fin_cases k <;> simp
      · refine ⟨1, ?_, ?_⟩
        · ext k
          fin_cases k <;> simp [heightArcs, smoothArcs_apply, hA, h0]
        · obtain ⟨σ, hσ, -, hσ1⟩ := hsm 1
          simp only [Fin.mk_one, hσ, hσ1 rfl, (Writhe.hasDerivAt_smoothingArc (-1) x).deriv,
            (hasDerivAt_heightArcs 1 x).2.deriv, hh, hd']
          ext k
          fin_cases k <;> simp
    · have hd' := (deriv_smoothAbs_of_eq_abs hA).1 hpos
      rw [abs_of_pos hpos] at hA
      fin_cases r
      · refine ⟨1, ?_, ?_⟩
        · ext k
          fin_cases k <;> simp [heightArcs, smoothArcs_apply, hA, h0]
        · obtain ⟨σ, hσ, -, hσ1⟩ := hsm 1
          simp only [Fin.zero_eta, hσ, hσ1 rfl, (Writhe.hasDerivAt_smoothingArc (-1) x).deriv,
            (hasDerivAt_heightArcs 1 x).1.deriv, hh, hd']
          ext k
          fin_cases k <;> simp
      · refine ⟨0, ?_, ?_⟩
        · ext k
          fin_cases k <;> simp [heightArcs, smoothArcs_apply, hA, h0]
        · obtain ⟨σ, hσ, hσ0, -⟩ := hsm 0
          simp only [Fin.mk_one, hσ, hσ0 rfl, (Writhe.hasDerivAt_smoothingArc 1 x).deriv,
            (hasDerivAt_heightArcs 1 x).2.deriv, hh, hd']
          ext k
          fin_cases k <;> simp
  refine ⟨r', x, p, hp, e.trans hr', hr'' ▸ hd, ?_, ?_⟩
  · rw [hs]
    fin_cases r <;> simp [crossSide]
  · rw [hd, hs]
    fin_cases r <;>
      simp [turn, crossSide, (hasDerivAt_heightArcs 1 x).1.deriv,
        (hasDerivAt_heightArcs 1 x).2.deriv, hp]
    linarith

/-- The velocity and the derivative across of a band that is an old band run at another speed. -/
theorem data_of_eventuallyEq {m : ℕ} {c : Fin m → ℝ × ℝ → R3} (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hc : IsBandFamily 𝓘(ℝ, R3) c) {i : Fin m} {j : Fin n} {s a w e : ℝ}
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), c i q = b j (a + w * q.1, e * q.2)) :
    core c i s = core b j (a + w * s) ∧
      deriv (core c i) s = w • deriv (core b j) (a + w * s) ∧
      side c i s = e • side b j (a + w * s) := by
  have h1 : core c i =ᶠ[𝓝 s] fun u => core b j (a + w * u) := by
    filter_upwards [((Continuous.prodMk_left (0 : ℝ)).tendsto s).eventually h] with u hu
    simpa [core] using hu
  have h2 : (fun t => c i (s, t)) =ᶠ[𝓝 0] fun t => b j (a + w * s, e * t) := by
    filter_upwards [((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually h] with t ht
    exact ht
  refine ⟨h1.eq_of_nhds, ?_, ?_⟩
  · rw [h1.deriv_eq]
    have := ((((isFramed_band hb).contDiff j).differentiable (by simp)) _).hasDerivAt.scomp s
      (((hasDerivAt_id' s).const_mul w).const_add a)
    simpa [Function.comp_def] using this.deriv
  · have hs := hasDerivAt_side hb j (a + w * s)
    have := (show HasDerivAt (fun t => b j (a + w * s, t)) (side b j (a + w * s)) (e * 0) by
      rwa [mul_zero]).scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul e)
    rw [mul_one] at this
    exact (hasDerivAt_side hc i s).unique (this.congr_of_eventuallyEq h2)

/-- **The bands of the oriented smoothing with their picture.** -/
theorem exists_smoothing (hb : IsBandFamily 𝓘(ℝ, R3) b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = overStrip (x, s))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = underStrip (y, s))
    (hP : bandSet b ∩ standardBall = crossingTangle ∩ standardBall) :
    ∃ (m : ℕ) (bc : Fin m → ℝ × ℝ → R3), IsBandFamily 𝓘(ℝ, R3) bc ∧
      bandSet bc \ standardBall = bandSet b \ standardBall ∧
      bandSet bc ∩ standardBall = zeroSmoothing ∩ standardBall ∧
      RunsAlong standardBall bc b ∧ (∀ j, ∃ s, core bc j s ∉ standardBall) ∧
      Writhe.Shows smoothArcs (normalField smoothArcs verticalField) (core bc) (normal bc) ∧
      Writhe.Agree (core b) (normal b) (core bc) (normal bc) ∧
      Writhe.Agree (core bc) (normal bc) (core b) (normal b) := by
  obtain ⟨m, bc, hc, hset, hcore, -, hrun, hloc⟩ :=
    exists_bands_of_oriented_smoothing_strips hb (isOrientedBall_id) hc₁ hc₂
      (fun x hx s hs => hover x hx s hs) (fun x hx s hs => hunder x hx s hs)
      (by simpa only [image_id] using hP)
  simp only [id_eq, image_id'] at hset hcore hrun hloc
  have hf := isFramed_band hc
  have hfb := isFramed_band hb
  set O : Set R3 := {p | ∀ k, |p k| < 3} with hO
  have hOo : IsOpen O := by
    simp only [hO, ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  have hOball : O ⊆ standardBall := fun p hp k => (hp k).le
  have hboxO : KauffmanSphere.crossBox ⊆ O := fun p hp k => (hp k).trans_lt (by norm_num)
  have hzero : ∀ i s, core bc i s ∈ standardBall → core bc i s ∈ zeroArcs := fun i s h => by
    rcases (hcore _).1 ⟨i, s, rfl⟩ with ⟨-, h'⟩ | h'
    · exact absurd h h'
    · exact h'.1
  let Old : ℝ → Fin m → ℝ → Prop := fun τ i s => ∃ (i₀ : Fin n) (a w e : ℝ), 0 < w ∧ τ * e = 1 ∧
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bc i q = b i₀ (a + w * q.1, e * q.2)
  let T : Fin m → ℝ → R3 := fun i s => deriv (core bc i) s
  -- old bands in the cube
  have hold : ∀ τ i s, Old τ i s → core bc i s ∈ standardBall →
      ∃ r x, core bc i s = smoothArcs r x ∧ T i s = (T i s 0 + T i s 1) • deriv (smoothArcs r) x ∧
        side bc i s 2 = 0 ∧ 0 < T i s 0 + T i s 1 ∧ 0 < τ * turn (T i s) (side bc i s) := by
    rintro τ i s ⟨i₀, a, w, e, hw, hτe, hev⟩ hin
    obtain ⟨hcs, hd, hs⟩ := data_of_eventuallyEq hb hc hev
    obtain ⟨r, x, p, hp, e1, e2, e3, e4⟩ := core_smoothing_point hb hc₁ hc₂ hover hunder hP
      (hcs ▸ hin) (hcs ▸ hzero i s hin)
    have hT : T i s = (w * p) • deriv (smoothArcs r) x := by
      show deriv (core bc i) s = _
      rw [hd, e2, smul_smul]
    have hg : T i s 0 + T i s 1 = w * p := by
      rw [hT]
      simp [← mul_add, (deriv_smoothArcs_add r x).2]
    refine ⟨r, x, hcs.trans e1, by rw [hg]; exact hT, by rw [hs]; simp [e3],
      by rw [hg]; positivity, ?_⟩
    show 0 < τ * turn (deriv (core bc i) s) (side bc i s)
    rw [hd, hs, show turn (w • deriv (core b i₀) (a + w * s)) (e • side b i₀ (a + w * s)) =
      w * e * turn (deriv (core b i₀) (a + w * s)) (side b i₀ (a + w * s)) by
        simp [turn]; ring, show ∀ z : ℝ, τ * (w * e * z) = (τ * e) * (w * z) from fun z => by ring,
      hτe, one_mul]
    positivity
  -- every other piece is horizontal and runs along a strand
  have hnew : ∀ i s, (∀ τ : ℝ, |τ| = 1 → ¬Old τ i s) → core bc i s ∈ O ∧
      ∃ r x, core bc i s = smoothArcs r x ∧ T i s = (T i s 0 + T i s 1) • deriv (smoothArcs r) x ∧
        T i s 2 = 0 ∧ side bc i s 2 = 0 ∧ T i s 0 + T i s 1 ≠ 0 := by
    intro i s hno
    rcases hloc i s with ⟨i₀, a, w, e, hw, he, hev⟩ | ⟨hbox, hplane⟩
    · exact absurd ⟨i₀, a, w, e, hw, by rw [← abs_mul_abs_self e, he, one_mul], hev⟩ (hno e he)
    have hmem : core bc i s ∈ O := hboxO hbox
    have hdc : HasDerivAt (core bc i) (T i s) s :=
      ((hf.contDiff i).differentiable (by simp) s).hasDerivAt
    have hev : ∀ᶠ u in 𝓝 s, core bc i u ∈ zeroArcs :=
      ((hf.contDiff i).continuous.continuousAt.eventually (hOo.mem_nhds hmem)).mono
        fun u hu => hzero i u (hOball hu)
    obtain ⟨r, x, e1, e2⟩ := exists_deriv_eq_of_mem_zeroArcs hdc hev
    have hz : ∀ {γ : ℝ → R3} {v : R3} {u : ℝ}, HasDerivAt γ v u →
        (∀ᶠ t in 𝓝 u, γ t 2 = 0) → v 2 = 0 := fun hd h =>
      ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hd).unique
        ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq h)
    refine ⟨hmem, r, x, e1, e2, hz hdc (hev.mono fun u hu => hu.1),
      hz (hasDerivAt_side hc i s) ?_, fun h0 => hf.deriv_ne i s ?_⟩
    · filter_upwards [((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually hplane] with t ht
      exact ht
    · show T i s = 0
      rw [e2, h0, zero_smul]
  have hopenOld : ∀ τ i, IsOpen {s | Old τ i s} := fun τ i => by
    refine isOpen_iff_eventually.2 ?_
    rintro s ⟨i₀, a, w, e, hw, hτe, hev⟩
    filter_upwards [((Continuous.prodMk_left (0 : ℝ)).tendsto s).eventually
      (eventually_eventually_nhds.2 hev)] with u hu
    exact ⟨i₀, a, w, e, hw, hτe, hu⟩
  have hTc : ∀ i, Continuous (T i) := fun i => (hf.contDiff i).continuous_deriv (by simp)
  have hk : ∀ k : Fin 3, Continuous fun p : R3 => p k := fun k =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  have hgc : ∀ i, Continuous fun s => T i s 0 + T i s 1 := fun i =>
    ((hk 0).comp (hTc i)).add ((hk 1).comp (hTc i))
  have hhc : ∀ i, Continuous fun s => turn (T i s) (side bc i s) := fun i =>
    (((hk 0).comp (hTc i)).mul ((hk 1).comp (hf.contDiff_field i).continuous)).sub
      (((hk 1).comp (hTc i)).mul ((hk 0).comp (hf.contDiff_field i).continuous))
  have hOc : ∀ i, IsOpen {s | core bc i s ∈ O} := fun i =>
    hOo.preimage (hf.contDiff i).continuous
  -- in the cube the strands are run forwards
  have hpos : ∀ i s, core bc i s ∈ standardBall → 0 < T i s 0 + T i s 1 := by
    intro i
    rcases forall_or_forall
      (P := fun s => Old 1 i s ∨ Old (-1) i s ∨ (core bc i s ∈ O ∧ 0 < T i s 0 + T i s 1))
      (Q := fun s => core bc i s ∈ O ∧ T i s 0 + T i s 1 < 0)
      (by simp only [ofPred_or, ofPred_and]
          exact (hopenOld 1 i).union ((hopenOld (-1) i).union
            ((hOc i).inter (isOpen_lt continuous_const (hgc i)))))
      (by simp only [ofPred_and]; exact (hOc i).inter (isOpen_lt (hgc i) continuous_const))
      (fun s => by
        by_cases h : Old 1 i s ∨ Old (-1) i s
        · exact h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inl (Or.inr (Or.inl h))
        obtain ⟨hO', _, _, -, -, -, -, hg⟩ := hnew i s fun τ hτ hh => h (by
          rcases (abs_eq zero_le_one).1 hτ with rfl | rfl
          exacts [Or.inl hh, Or.inr hh])
        rcases hg.lt_or_gt with hg | hg
        exacts [Or.inr ⟨hO', hg⟩, Or.inl (Or.inr (Or.inr ⟨hO', hg⟩))])
      (fun s hP' hQ' => by
        have hin := hOball hQ'.1
        rcases hP' with h | h | h
        · obtain ⟨-, -, -, -, -, hg, -⟩ := hold 1 i s h hin; linarith [hQ'.2]
        · obtain ⟨-, -, -, -, -, hg, -⟩ := hold _ i s h hin; linarith [hQ'.2]
        · linarith [h.2, hQ'.2]) with h | h
    · intro s hin
      rcases h s with h' | h' | h'
      · exact (hold 1 i s h' hin).choose_spec.choose_spec.2.2.2.1
      · exact (hold _ i s h' hin).choose_spec.choose_spec.2.2.2.1
      · exact h'.2
    · exact (not_forall_pos_deriv ((hf.contDiff i).differentiable (by simp)) (hf.periodic i)
        (σ := -1) fun u => by linarith [(h u).2]).elim
  -- one exchange of edges serves along a whole band
  have hside : ∀ i, ∃ τ : ℝ, |τ| = 1 ∧
      ∀ s, Old τ i s ∨ (core bc i s ∈ O ∧ 0 < τ * turn (T i s) (side bc i s)) := by
    intro i
    have hopen : ∀ τ : ℝ,
        IsOpen {s | Old τ i s ∨ (core bc i s ∈ O ∧ 0 < τ * turn (T i s) (side bc i s))} :=
            fun τ => by
      simp only [ofPred_or, ofPred_and]
      exact (hopenOld τ i).union
        ((hOc i).inter (isOpen_lt continuous_const (continuous_const.mul (hhc i))))
    refine (forall_or_forall (hopen 1) (hopen (-1)) (fun s => ?_) fun s hp hq => ?_).elim
      (fun h => ⟨1, abs_one, h⟩) fun h => ⟨-1, by simp, h⟩
    · by_cases h : Old 1 i s ∨ Old (-1) i s
      · exact h.imp Or.inl Or.inl
      obtain ⟨hO', _, _, -, -, hT2, hS2, -⟩ := hnew i s fun τ hτ hh => h (by
        rcases (abs_eq zero_le_one).1 hτ with rfl | rfl
        exacts [Or.inl hh, Or.inr hh])
      rcases (turn_ne_zero (hf.indep i s) hT2 hS2).lt_or_gt with ht | ht
      exacts [Or.inr (Or.inr ⟨hO', by linarith⟩), Or.inl (Or.inr ⟨hO', by linarith⟩)]
    · rcases hp with hp | ⟨hin, hp⟩ <;> rcases hq with hq | ⟨hin', hq⟩
      · obtain ⟨j, a, w, e, -, he, hev⟩ := hp
        obtain ⟨j', a', w', e', -, he', hev'⟩ := hq
        obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1
          (((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually (hev.and hev'))
        set t := min (δ / 2) 1
        have ht0 : 0 < t := lt_min (half_pos hδ) one_pos
        obtain ⟨h1, h2⟩ := hδball (y := t) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
          linarith [min_le_left (δ / 2) 1])
        have hab : ∀ {x y : ℝ}, x * y = 1 → |x| = 1 → |y * t| ≤ 1 := fun hxy hx => by
          have := congrArg abs hxy
          rw [abs_mul, hx, one_mul, abs_one] at this
          rw [abs_mul, this, one_mul, abs_of_pos ht0]
          exact min_le_right _ _
        have := ((isBandFamily_iff_fderiv.1 hb).2.2.2 j j' _ _ _ _ (hab he abs_one)
          (hab he' (by simp)) (h1.symm.trans h2)).2.1
        have e1 : e = e' := mul_right_cancel₀ ht0.ne' this
        subst e1
        linarith
      · obtain ⟨-, -, -, -, -, -, h⟩ := hold 1 i s hp (hOball hin'); linarith
      · obtain ⟨-, -, -, -, -, -, h⟩ := hold _ i s hq (hOball hin); linarith
      · linarith
  choose τ hτ hsideτ using hside
  set b' : Fin m → ℝ × ℝ → R3 := fun i p => bc i (1 * p.1, τ i * p.2) with hb'
  have hfam : IsBandFamily 𝓘(ℝ, R3) b' := isBandFamily_flip hc (fun _ => abs_one) hτ
  have hτ0 : ∀ i, τ i * τ i = 1 := fun i => by rw [← abs_mul_abs_self (τ i), hτ i, one_mul]
  have hc' : ∀ i, core b' i = core bc i := fun i => by funext s; simp [hb', core]
  have hs' : ∀ i s, side b' i s = τ i • side bc i s := fun i s => by
    have := (show HasDerivAt (fun t => bc i (s, t)) (side bc i s) (τ i * 0) by
      rw [mul_zero]; exact hasDerivAt_side hc i s).scomp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_mul (τ i))
    rw [mul_one] at this
    refine (hasDerivAt_side hfam i s).unique ?_
    simpa [hb', Function.comp_def] using this
  have hset' : bandSet b' = bandSet bc := by
    ext p
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, 1 * s, τ i * t, by rwa [abs_mul, hτ, one_mul], rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, τ i * t, by rwa [abs_mul, hτ, one_mul],
        by simp [hb', ← mul_assoc, hτ0]⟩
  -- the normal field
  have hin : ∀ i s, core bc i s ∈ standardBall → ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3,
      core b' i s = smoothArcs r x ∧
      (∃ p > (0 : ℝ), deriv (core b' i) s = p • deriv (smoothArcs r) x) ∧
      normal b' i s = normalField smoothArcs verticalField r x := by
    intro i s hs
    have hex : ∃ r x, core bc i s = smoothArcs r x ∧
        T i s = (T i s 0 + T i s 1) • deriv (smoothArcs r) x ∧ side bc i s 2 = 0 ∧
        0 < τ i * turn (T i s) (side bc i s) := by
      by_cases hO' : Old (τ i) i s
      · obtain ⟨r, x, h1, h2, h3, -, h5⟩ := hold _ i s hO' hs
        exact ⟨r, x, h1, h2, h3, h5⟩
      obtain ⟨hinO, hh⟩ := (hsideτ i s).resolve_left hO'
      obtain ⟨-, r, x, h1, h2, -, h4, -⟩ := hnew i s fun σ hσ hh' => by
        obtain ⟨-, -, -, -, -, -, h⟩ := hold σ i s hh' hs
        refine hO' ?_
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
          rcases (abs_eq zero_le_one).1 (hτ i) with e | e <;> rw [e] at hh ⊢ <;>
          first | exact hh' | linarith
      exact ⟨r, x, h1, h2, h4, hh⟩
    obtain ⟨r, x, h1, h2, h3, h4⟩ := hex
    have hx : x ∈ Icc (-3 : ℝ) 3 := (Writhe.smoothArcs_mem_iff r x).1 (h1 ▸ hs)
    refine ⟨r, x, hx, by rw [hc', h1], ⟨_, hpos i s hs, by rw [hc']; exact h2⟩, ?_⟩
    show unitNormal (deriv (core b' i) s) (unitNormal (deriv (core b' i) s) (side b' i s)) = _
    have hT : deriv (core b' i) s = T i s := by rw [hc']
    rw [hT, hs', unitNormal_of_turn_pos (T := T i s) (w := τ i • side bc i s) ?_ ?_ ?_, h2]
    · simpa [normalField, verticalField] using
        unitNormal_smul (deriv (smoothArcs r) x) vertical (hpos i s hs) one_pos 0
    · rw [h2]; simp [(deriv_smoothArcs_add r x).1]
    · simp [h3]
    · convert h4 using 1
      simp [turn]; ring
  have hout : ∀ i s, core bc i s ∉ standardBall → ∃ (i₀ : Fin n) (u : ℝ),
      core b' i s = core b i₀ u ∧ (∃ p > (0 : ℝ), deriv (core b' i) s = p • deriv (core b i₀) u) ∧
      normal b' i s = normal b i₀ u := by
    intro i s hs
    rcases hsideτ i s with ⟨i₀, a, w, e, hw, hτe, hev⟩ | ⟨h, -⟩
    · obtain ⟨h1, h2, h3⟩ := data_of_eventuallyEq hb hc hev
      refine ⟨i₀, a + w * s, by rw [hc', h1], ⟨w, hw, by rw [hc', h2]⟩, ?_⟩
      show unitNormal (deriv (core b' i) s) (unitNormal (deriv (core b' i) s) (side b' i s)) = _
      rw [hs', hc', h2, h3, smul_smul, hτe, unitNormal_unitNormal_smul _ _ hw one_pos]
      rfl
    · exact absurd (hOball h) hs
  refine ⟨m, b', hfam, ?_, ?_, ?_, fun j => ?_, ⟨fun j u hu => ?_, fun r x hx => ?_⟩,
    fun j u hu => ?_, fun j u hu => ?_⟩
  · rw [hset', hset, union_sdiff_distrib, Set.sdiff_sdiff, union_self,
      sdiff_eq_empty.2 inter_subset_right, union_empty]
  · rw [hset', hset, union_inter_distrib_right, sdiff_inter_self, empty_union, inter_assoc,
      inter_self]
  · intro i s hs
    have h0 : ∀ u, b' i (u, 0) = bc i (u, 0) := fun u => by simp [hb']
    obtain ⟨j, ε, ρ, hε, hρ, he⟩ := hrun i s (by rwa [h0] at hs)
    exact ⟨j, ε, ρ, hε, hρ, fun u hu => (he u hu).trans (h0 u).symm⟩
  · by_contra hall
    push Not at hall
    refine not_forall_pos_deriv ((hf.contDiff j).differentiable (by simp)) (hf.periodic j)
      (σ := 1) fun u => ?_
    rw [one_mul]
    exact hpos j u (by simpa [hc'] using hall u)
  · obtain ⟨r, x, hx, e, -⟩ := hin j u (by rwa [hc'] at hu)
    exact ⟨r, x, hx, e⟩
  · have hsb : smoothArcs r x ∈ standardBall := (Writhe.smoothArcs_mem_iff r x).2 hx
    obtain ⟨j, u, hju⟩ := (hcore _).2 (Or.inr ⟨smoothArcs_mem_zeroArcs r x, hsb⟩)
    obtain ⟨r', x', hx', e, hd, hN⟩ := hin j u (by rw [core, hju]; exact hsb)
    rw [hc'] at e
    obtain ⟨rfl, rfl⟩ := Writhe.isPicture_smoothArcs.inj r r' x hx x' hx' (hju.symm.trans e)
    exact ⟨j, u, by rw [hc']; exact hju, hd, hN⟩
  · obtain ⟨j', u', hju⟩ := (hcore (core b j u)).2 (Or.inl ⟨⟨j, u, rfl⟩, hu⟩)
    obtain ⟨i₀, u₀, e, ⟨p, hp, hd⟩, hN⟩ := hout j' u' (by rw [core, hju]; exact hu)
    have hju' : core b' j' u' = core b j u := by rw [hc']; exact hju
    obtain ⟨-, hd', hN', -⟩ := (isFramed_normal hb).eq_of_eq (hju'.symm.trans e)
    refine ⟨j', u', hju'.symm, ⟨p⁻¹, inv_pos.2 hp, ?_⟩, by rw [hN', hN]⟩
    rw [hd', hd, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  · exact hout j u (by rwa [hc'] at hu)

end SpaceValue

end Homfly
