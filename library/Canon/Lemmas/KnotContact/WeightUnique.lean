/-
The weight of a disc does not depend on the frame or on the angles chosen.
-/
import Canon.Lemmas.KnotContact.FramedWeight
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Uniqueness of weights

Two frames over a disc differ by a map of the half plane to the circle with a limit at infinity,
so their angle has the same limit at both ends of the real line.  Two systems of angles along the
boundary therefore differ, after this correction, by locally constant multiples of `2π`, and these
drop out when the boundary is closed up.

## Main statements

* `KnotContact.hasArcClasses_eq`: a disc has at most one tuple of arc classes.
* `KnotContact.hasFramedWeight_eq`: a disc has at most one weight.
-/

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

/-! ### Orthonormal pairs -/

theorem inner_cross_swap (p a b : Space) : ⟪cross p a, b⟫ = -⟪a, cross p b⟫ := by
  simp only [cross, crossProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Fin.sum_univ_three]
  ring

theorem inner_cross_cross (p a b : Space) :
    ⟪cross p a, cross p b⟫ = ⟪p, p⟫ * ⟪a, b⟫ - ⟪p, b⟫ * ⟪a, p⟫ := by
  simp only [cross, crossProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Fin.sum_univ_three]
  ring

theorem inner_self_cross (p b : Space) : ⟪p, cross p b⟫ = 0 ∧ ⟪b, cross p b⟫ = 0 := by
  constructor <;> simp only [cross, crossProduct, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial] <;> simp [Fin.sum_univ_three] <;> ring

theorem inner_cross_sq (p a b : Space) :
    ⟪a, cross p b⟫ ^ 2 + ⟪a, b⟫ ^ 2 * ⟪p, p⟫ =
      ⟪a, a⟫ * (⟪p, p⟫ * ⟪b, b⟫ - ⟪p, b⟫ ^ 2) -
        ⟪a, p⟫ * (⟪a, p⟫ * ⟪b, b⟫ - ⟪p, b⟫ * ⟪a, b⟫) + ⟪a, b⟫ * ⟪a, p⟫ * ⟪p, b⟫ := by
  simp only [cross, crossProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Fin.sum_univ_three]
  ring

/-- The number on the circle that carries the vector `e` orthogonal to `p` to `e'`. -/
def frameRatio (p e e' : Space) : ℂ :=
  ⟪e', e⟫ + ⟪e', cross p e⟫ * Complex.I

/-- `p`, `e` are orthogonal unit vectors. -/
def IsUnitPair (p e : Space) : Prop :=
  ‖p‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪e, p⟫ = 0

theorem IsUnitPair.inner_self {p e : Space} (h : IsUnitPair p e) :
    ⟪p, p⟫ = 1 ∧ ⟪e, e⟫ = 1 ∧ ⟪p, e⟫ = 0 := by
  refine ⟨?_, ?_, by rw [real_inner_comm]; exact h.2.2⟩ <;>
    rw [real_inner_self_eq_norm_sq] <;> simp [h.1, h.2.1]

theorem norm_frameRatio {p e e' : Space} (h : IsUnitPair p e) (h' : IsUnitPair p e') :
    ‖frameRatio p e e'‖ = 1 := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  have key := inner_cross_sq p e' e
  rw [pp, ee, pe, h'.inner_self.2.1, h'.2.2] at key
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simp [frameRatio]
  linarith [key]

/-- Angles of one vector in two frames differ by the angle between the frames. -/
theorem exp_angle_eq {p e e' : Space} {l l' : ℝ} (h : IsUnitPair p e) (h' : IsUnitPair p e')
    (he : Real.cos l • e + Real.sin l • cross p e = Real.cos l' • e' + Real.sin l' • cross p e') :
    Complex.exp (l * Complex.I) = Complex.exp (l' * Complex.I) * frameRatio p e e' := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  have h1 := congrArg (fun v => ⟪v, e⟫) he
  have h2 := congrArg (fun v => ⟪v, cross p e⟫) he
  simp only [inner_add_left, real_inner_smul_left, inner_cross_cross] at h1 h2
  simp only [inner_cross_swap p, (inner_self_cross p e).2, pp, ee, pe, h'.2.2, mul_zero, mul_one,
    one_mul, neg_zero, add_zero, zero_add, sub_zero, mul_neg] at h1 h2
  apply Complex.ext <;>
    simp [frameRatio, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> linarith

theorem norm_tangent {p e : Space} (h : IsUnitPair p e) (l : ℝ) :
    ‖Real.cos l • e + Real.sin l • cross p e‖ = 1 := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_cross_cross, pp, ee, pe, real_inner_comm e (cross p e), (inner_self_cross p e).2]
  nlinarith [Real.sin_sq_add_cos_sq l]

/-! ### Integer valued functions -/

theorem eq_of_isPreconnected_of_integer {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hc : ContinuousOn f S) (hi : ∀ s ∈ S, ∃ n : ℤ, f s = n)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  choose n hn using hi
  have hcont : Continuous fun s : S => n s s.2 :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      ((continuousOn_iff_continuous_domRestrict.1 hc).congr fun s => hn s s.2)
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  rw [hn a ha, hn b hb, PreconnectedSpace.constant this hcont (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)]

/-- An integer valued function continuous off finitely many points gains between the ends of the
line what it gains at these points. -/
theorem total_eq_jumps : ∀ {k : ℕ} {x : Fin k → ℝ}, StrictMono x → ∀ {G : ℝ → ℝ}
    {top bot : ℝ} {left right : Fin k → ℝ},
    (∀ s, (∀ i, s ≠ x i) → ContinuousAt G s ∧ ∃ n : ℤ, G s = n) →
    Tendsto G atTop (𝓝 top) → Tendsto G atBot (𝓝 bot) →
    (∀ i, Tendsto G (𝓝[<] x i) (𝓝 (left i)) ∧ Tendsto G (𝓝[>] x i) (𝓝 (right i))) →
    top - bot = ∑ i, (right i - left i) := by
  intro k
  induction k with
  | zero =>
    intro x _ G top bot left right hG ht hb _
    have hconst : ∀ s, G s = G 0 := fun s => eq_of_isPreconnected_of_integer isPreconnected_univ
      (fun t _ => (hG t fun i => i.elim0).1.continuousWithinAt)
      (fun t _ => (hG t fun i => i.elim0).2) (mem_univ s) (mem_univ 0)
    have e : G = fun _ => G 0 := funext hconst
    rw [e] at ht hb
    rw [tendsto_nhds_unique ht tendsto_const_nhds, tendsto_nhds_unique hb tendsto_const_nhds]
    simp
  | succ k ih =>
    intro x hx G top bot left right hG ht hb hlr
    set a := x (Fin.last k) with ha
    set d := right (Fin.last k) - left (Fin.last k) with hd
    have hlt : ∀ i : Fin k, x i.castSucc < a := fun i => hx (Fin.castSucc_lt_last i)
    have hint : ∀ {F : Filter ℝ} [F.NeBot] {l : ℝ}, Tendsto G F (𝓝 l) →
        (∀ᶠ s in F, ∀ i, s ≠ x i) → ∃ n : ℤ, l = n := fun hF he => by
      obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hF
        (he.mono fun s hs => by obtain ⟨n, hn⟩ := (hG s hs).2; exact ⟨n, hn.symm⟩)
      exact ⟨n, hn.symm⟩
    have hright : ∀ᶠ s in 𝓝[>] a, ∀ i, s ≠ x i := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : a < s) i
      exact ((hx.monotone (Fin.le_last i)).trans_lt hs).ne'
    have hleft : ∀ᶠ s in 𝓝[<] a, ∀ i, s ≠ x i := by
      refine eventually_all.2 fun i => ?_
      rcases (Fin.le_last i).lt_or_eq with h | rfl
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hx h))] with s hs
        exact hs.ne'
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact hs.ne
    obtain ⟨nl, hnl⟩ := hint (hlr (Fin.last k)).1 hleft
    obtain ⟨nr, hnr⟩ := hint (hlr (Fin.last k)).2 hright
    set F : ℝ → ℝ := fun s =>
      if s < a then G s else if s = a then left (Fin.last k) else G s - d with hF
    have hbelow : ∀ s, s < a → F =ᶠ[𝓝 s] G := fun s hs => by
      filter_upwards [Iio_mem_nhds hs] with t (ht' : t < a)
      simp [F, ht']
    have habove : ∀ s, a < s → F =ᶠ[𝓝 s] fun t => G t - d := fun s hs => by
      filter_upwards [Ioi_mem_nhds hs] with t (ht' : a < t)
      simp [F, ht'.not_gt, ht'.ne']
    have key := ih (x := fun i => x i.castSucc) (fun i j h => hx (Fin.castSucc_lt_castSucc_iff.2 h))
      (G := F) (top := top - d) (bot := bot) (left := fun i => left i.castSucc)
      (right := fun i => right i.castSucc) ?_ ?_ ?_ ?_
    · rw [Fin.sum_univ_castSucc, ← key]
      ring
    · intro s hs
      rcases lt_trichotomy s a with h | h | h
      · have := hG s fun i => by
          induction i using Fin.lastCases with
          | last => exact h.ne
          | cast i => exact hs i
        exact ⟨this.1.congr (hbelow s h).symm, by simpa [F, h] using this.2⟩
      · subst h
        refine ⟨continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩, nl, by simp [F, hnl]⟩
        · have : Tendsto F (𝓝[<] a) (𝓝 (left (Fin.last k))) :=
            (hlr (Fin.last k)).1.congr' (by
              filter_upwards [self_mem_nhdsWithin] with t (ht' : t < a)
              simp [F, ht'])
          simpa [ContinuousWithinAt, F] using this
        · have : Tendsto F (𝓝[>] a) (𝓝 (right (Fin.last k) - d)) :=
            ((hlr (Fin.last k)).2.sub_const d).congr' (by
              filter_upwards [self_mem_nhdsWithin] with t (ht' : a < t)
              simp [F, ht'.not_gt, ht'.ne'])
          simpa [ContinuousWithinAt, F, d] using this
      · have := hG s fun i => ((hx.monotone (Fin.le_last i)).trans_lt h).ne'
        obtain ⟨n, hn⟩ := this.2
        refine ⟨(this.1.sub continuousAt_const).congr (habove s h).symm, n - (nr - nl), ?_⟩
        simp [F, h.not_gt, h.ne', d, hn, hnl, hnr]
    · refine (ht.sub_const d).congr' ?_
      filter_upwards [eventually_gt_atTop a] with t (ht' : a < t)
      simp [F, ht'.not_gt, ht'.ne']
    · refine hb.congr' ?_
      filter_upwards [eventually_lt_atBot a] with t (ht' : t < a)
      simp [F, ht']
    · intro i
      have hn := (hbelow _ (hlt i)).symm
      exact ⟨(hlr i.castSucc).1.congr' (hn.filter_mono nhdsWithin_le_nhds),
        (hlr i.castSucc).2.congr' (hn.filter_mono nhdsWithin_le_nhds)⟩

/-! ### The angle between two frames -/

theorem exists_log_near {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    Complex.log z ∈ endStrip ∧ Complex.exp (Complex.log z) = z ∧
      (Complex.log z).re = Real.log ‖z‖ :=
  ⟨by simp [endStrip, Complex.log_im, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi],
    Complex.exp_log h0, Complex.log_re z⟩

/-- Along an end the direction of the covector tends to that of the chord. -/
theorem tendsto_direction {K : SpaceKnot} {u : ℂ → Phase} {x σ : ℝ} {c : ReebChord K}
    (h : IsAsymptoticTo u x σ c) {F : Filter ℂ}
    (hF : ∀ R : ℝ, ∀ᶠ z : ℂ in F, 0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ σ * Real.log ‖z - x‖) :
    Tendsto (fun z => direction (u z)) F (𝓝 c.start.2) := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  have hc : ‖c.start.2‖ = 1 := by
    obtain ⟨_, -, hn, -⟩ := c.start_mem
    exact hn
  set ρ : ℂ → ℝ := fun z => Real.exp (c.length / Real.pi * (Complex.log (z - x)).re)
  have hlim : Tendsto (fun z => (ρ z)⁻¹ • (u z).2) F (𝓝 (a • c.start.2)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun z =>
      norm_nonneg _) (g := fun z : ℂ => C * Real.exp (-δ * (σ * Real.log ‖z - x‖))) ?_ ?_)
    · filter_upwards [hF R] with z ⟨h1, h2, h3⟩
      obtain ⟨hm, he, hre⟩ := exists_log_near h1 (sub_ne_zero.2 h2)
      have := hC _ hm (by rw [hre]; exact h3)
      rw [norm_iteratedFDerivWithin_zero, Prod.norm_def, he, add_sub_cancel, hre] at this
      simp only [ρ, hre]
      exact (le_max_right _ _).trans this
    · have ht : Tendsto (fun z : ℂ => σ * Real.log ‖z - x‖) F atTop :=
        tendsto_atTop.2 fun R => (hF R).mono fun z hz => hz.2.2
      simpa using ((Real.tendsto_exp_atBot.comp
        (ht.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  have hne : a • c.start.2 ≠ 0 :=
    smul_ne_zero ha.ne' (norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero))
  have := (hlim.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul hlim
  rw [show ‖a • c.start.2‖⁻¹ • a • c.start.2 = c.start.2 by
    rw [norm_smul, hc, mul_one, Real.norm_of_nonneg ha.le, smul_smul, inv_mul_cancel₀ ha.ne',
      one_smul]] at this
  refine this.congr fun z => ?_
  have hρ : 0 < (ρ z)⁻¹ := inv_pos.2 (Real.exp_pos _)
  simp [direction, norm_smul, Real.norm_of_nonneg hρ.le, smul_smul, mul_assoc]
  congr 1
  have := (Real.exp_pos (c.length / Real.pi * (Complex.log (z - x)).re)).ne'
  simp only [ρ]
  field_simp

/-- The end of the half plane at infinity. -/
def farEnd : Filter ℂ :=
  cocompact ℂ ⊓ 𝓟 upperHalf

theorem eventually_far (R : ℝ) : ∀ᶠ z in farEnd, z ∈ upperHalf ∧ R < ‖z‖ := by
  refine eventually_inf_principal.2 ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with z h hz
  exact ⟨hz, h⟩

theorem tendsto_ofReal_farEnd :
    Tendsto ((↑) : ℝ → ℂ) atTop farEnd ∧ Tendsto ((↑) : ℝ → ℂ) atBot farEnd := by
  have h : Tendsto ((↑) : ℝ → ℂ) (cocompact ℝ) farEnd :=
    tendsto_inf.2 ⟨Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact,
      tendsto_principal.2 (Eventually.of_forall fun s => by simp [upperHalf])⟩
  rw [cocompact_eq_atBot_atTop] at h
  exact ⟨h.mono_left le_sup_right, h.mono_left le_sup_left⟩

theorem farEnd_neBot : farEnd.NeBot :=
  tendsto_ofReal_farEnd.1.neBot

/-- A map of the half plane to the circle with a limit at infinity has a continuous angle with a
limit at infinity. -/
theorem exists_angle {w : ℂ → ℂ} (hw : ContinuousOn w upperHalf) (hne : ∀ z ∈ upperHalf, w z ≠ 0)
    {w₀ : ℂ} (hlim : Tendsto w farEnd (𝓝 w₀)) (h₀ : w₀ ≠ 0) :
    ∃ (L : ℂ → ℂ) (L₀ : ℂ), Continuous L ∧ Tendsto L farEnd (𝓝 L₀) ∧
      ∀ z ∈ upperHalf, Complex.exp (L z) = w z := by
  set fold : ℂ → ℂ := fun z => (z.re : ℂ) + (max z.im 0 : ℝ) * Complex.I
  have hfold : ∀ z, fold z ∈ upperHalf := fun z => by simp [fold, upperHalf]
  have hc : Continuous fun z => w (fold z) :=
    hw.comp_continuous (by fun_prop) hfold
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun z => w (fold z), hc⟩ (a₀ := (0 : ℂ)) (Complex.exp_log (hne _ (hfold 0)))
    (fun z => hne _ (hfold z))
  have hL' : ∀ z ∈ upperHalf, Complex.exp (L z) = w z := fun z hz => by
    have e : fold z = z := by
      apply Complex.ext <;> simp [fold, max_eq_left (show 0 ≤ z.im from hz)]
    simpa [e] using congrFun hL z
  -- far out the quotient by the limit avoids the cut of the logarithm
  have hball : ∀ᶠ z in farEnd, w z / w₀ ∈ Metric.ball (1 : ℂ) 1 := by
    refine (hlim.div_const w₀).eventually (Metric.isOpen_ball.mem_nhds ?_)
    rw [div_self h₀]
    exact Metric.mem_ball_self one_pos
  rw [farEnd, eventually_inf_principal, Metric.cobounded_eq_cocompact.symm,
    (Metric.hasBasis_cobounded_compl_closedBall 0).eventually_iff] at hball
  obtain ⟨R₀, -, hR₀⟩ := hball
  set R := max R₀ 1
  set S := Complex.exp '' ({v : ℂ | Real.log R < v.re} ∩ endStrip) with hS
  have hSz : ∀ {z : ℂ}, z ∈ upperHalf → R < ‖z‖ → z ∈ S := fun {z} hz hn => by
    have h0 : z ≠ 0 := fun e => by
      rw [e, norm_zero] at hn
      linarith [le_max_right R₀ 1]
    obtain ⟨hm, he, hre⟩ := exists_log_near hz h0
    exact ⟨_, ⟨by
      show Real.log R < _
      rw [hre]
      exact Real.log_lt_log (lt_max_of_lt_right one_pos) hn, hm⟩, he⟩
  have hSU : ∀ {z}, z ∈ S → z ∈ upperHalf ∧ w z / w₀ ∈ Complex.slitPlane := by
    rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩
    have hu : Complex.exp v ∈ upperHalf := by
      show 0 ≤ (Complex.exp v).im
      rw [Complex.exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2)
    have hn : R₀ < ‖Complex.exp v‖ := by
      rw [Complex.norm_exp]
      exact (le_max_left R₀ 1).trans_lt ((Real.log_lt_iff_lt_exp (lt_max_of_lt_right one_pos)).1 hv)
    exact ⟨hu, Complex.ball_one_subset_slitPlane (hR₀ (by simpa using hn) hu)⟩
  have hpre : IsPreconnected S :=
    ((((convex_halfSpace_re_gt (Real.log R)).inter ((convex_halfSpace_im_ge 0).inter
      (convex_halfSpace_im_le Real.pi))).isPreconnected).image _
      Complex.continuous_exp.continuousOn)
  set G : ℂ → ℂ := fun z => L z - Complex.log (w z / w₀) - Complex.log w₀
  have hGc : ContinuousOn G S := fun z hz =>
    ((L.continuous.continuousWithinAt.sub (((hw z (hSU hz).1).mono fun v hv => (hSU hv).1).div_const
      w₀ |>.clog (hSU hz).2)).sub continuousWithinAt_const)
  have hGint : ∀ z ∈ S, ∃ n : ℤ, G z = n * (2 * Real.pi * Complex.I) := fun z hz => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (G z) = 1 by
      rw [Complex.exp_sub, Complex.exp_sub, hL' z (hSU hz).1,
        Complex.exp_log (Complex.slitPlane_ne_zero (hSU hz).2), Complex.exp_log h₀]
      field_simp [hne z (hSU hz).1])
    exact ⟨n, hn⟩
  have hz₁ : ((R + 1 : ℝ) : ℂ) ∈ S := hSz (by simp [upperHalf]) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)
  have hconst : ∀ z ∈ S, G z = G ((R + 1 : ℝ) : ℂ) := fun z hz => by
    choose n hn using hGint
    have := eq_of_isPreconnected_of_integer hpre (f := fun v => (G v).im / (2 * Real.pi))
      ((Complex.continuous_im.comp_continuousOn hGc).div_const _)
      (fun v hv => ⟨n v hv, by simp [hn v hv, Real.pi_ne_zero]⟩) hz hz₁
    rw [hn z hz, hn _ hz₁] at this
    simp [Real.pi_ne_zero] at this
    rw [hn z hz, hn _ hz₁, show n z hz = n _ hz₁ by exact_mod_cast this]
  refine ⟨L, G ((R + 1 : ℝ) : ℂ) + Complex.log w₀, L.continuous, ?_, hL'⟩
  have hlog : Tendsto (fun z => Complex.log (w z / w₀)) farEnd (𝓝 0) := by
    have := (hlim.div_const w₀).clog (by simp [div_self h₀, Complex.slitPlane])
    simpa [div_self h₀] using this
  have := (tendsto_const_nhds (x := G ((R + 1 : ℝ) : ℂ) + Complex.log w₀)).add hlog
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_far R] with z ⟨hz, hn⟩
  rw [← hconst z (hSz hz hn)]
  ring

/-! ### The weight -/

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

open Classical in
/-- The direction of the covector of a disc, extended to its punctures. -/
def extendedDirection (D : ConeDisc K J) (z : ℂ) : Space :=
  if h : ∃ i, z = D.puncture i then (D.negative h.choose).start.2 else direction (D.toFun z)

theorem extendedDirection_puncture (D : ConeDisc K J) (i : Fin D.arity) :
    extendedDirection D (D.puncture i) = (D.negative i).start.2 := by
  have h : ∃ j, (D.puncture i : ℂ) = D.puncture j := ⟨i, rfl⟩
  rw [extendedDirection, dif_pos h]
  exact congrArg (fun j => (D.negative j).start.2)
    (D.puncture_strictMono.injective (Complex.ofReal_injective h.choose_spec)).symm

theorem eventually_extendedDirection (D : ConeDisc K J) {z : ℂ}
    (hz : ∀ i, z ≠ D.puncture i) :
    extendedDirection D =ᶠ[𝓝 z] fun v => direction (D.toFun v) := by
  filter_upwards [eventually_all.2 fun i => isOpen_compl_singleton.mem_nhds (hz i)] with v hv
  rw [extendedDirection, dif_neg]
  rintro ⟨i, rfl⟩
  exact hv i rfl

theorem continuousOn_extendedDirection (D : ConeDisc K J) :
    ContinuousOn (extendedDirection D) upperHalf := by
  intro z hz
  by_cases h : ∃ i, z = D.puncture i
  · obtain ⟨i, rfl⟩ := h
    have hev : ∀ᶠ v in 𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ),
        extendedDirection D v = direction (D.toFun v) := by
      have ho : ∀ᶠ v : ℂ in 𝓝 (D.puncture i : ℂ), ∀ j, j ≠ i → v ≠ D.puncture j :=
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
          isOpen_compl_singleton.mem_nhds
            (show (D.puncture i : ℂ) ≠ D.puncture j from fun e =>
              hj (D.puncture_strictMono.injective (Complex.ofReal_injective e.symm)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with v hv ⟨_, hvi⟩
      rw [extendedDirection, dif_neg]
      rintro ⟨j, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · exact hvi rfl
      · exact hv j hj rfl
    rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, extendedDirection_puncture]
    refine (tendsto_direction (D.asymptotic_negative i) fun R => ?_).congr'
      (hev.mono fun v hv => hv.symm)
    have hb : ∀ᶠ v : ℂ in 𝓝 (D.puncture i : ℂ), ‖v - D.puncture i‖ < Real.exp (-R) :=
      mem_of_superset (Metric.ball_mem_nhds _ (Real.exp_pos _))
        fun v hv => by simpa [Metric.mem_ball, dist_eq_norm] using hv
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with v hv ⟨hu, hvi⟩
    have hne : v ≠ (D.puncture i : ℂ) := hvi
    refine ⟨by simpa using (show 0 ≤ v.im from hu), hne, ?_⟩
    have := Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hne)) hv
    rw [Real.log_exp] at this
    linarith
  · simp only [not_exists] at h
    have hU : puncturedHalf D.puncture ∈ 𝓝[upperHalf] z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_all.2 fun i => isOpen_compl_singleton.mem_nhds (h i))] with v hv hv'
      exact ⟨hv, hv'⟩
    have hc := ((D.contDiffOn z ⟨hz, h⟩).continuousWithinAt.mono_of_mem_nhdsWithin hU).snd
    exact ((hc.norm.inv₀ (norm_ne_zero_iff.2 (D.fibre_ne_zero z ⟨hz, h⟩))).smul
      hc).congr_of_eventuallyEq ((eventually_extendedDirection D h).filter_mono nhdsWithin_le_nhds)
      (eventually_extendedDirection D h).eq_of_nhds

theorem tendsto_extendedDirection (D : ConeDisc K J) :
    Tendsto (extendedDirection D) farEnd (𝓝 D.positive.start.2) := by
  have hlarge : ∀ᶠ z in farEnd, ∀ i, z ≠ (D.puncture i : ℂ) :=
    eventually_all.2 fun i => (eventually_far ‖(D.puncture i : ℂ)‖).mono fun z hz e => by
      rw [e] at hz
      exact lt_irrefl _ hz.2
  refine (tendsto_direction D.asymptotic_positive fun R => ?_).congr'
    (hlarge.mono fun z hz => ((eventually_extendedDirection D hz).eq_of_nhds).symm)
  filter_upwards [eventually_far (Real.exp R)] with z ⟨hz, hn⟩
  have h0 : z ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    linarith [Real.exp_pos R]
  refine ⟨by simpa using (show 0 ≤ z.im from hz), by simpa using h0, ?_⟩
  have := Real.log_lt_log (Real.exp_pos R) hn
  rw [Real.log_exp] at this
  simpa using this.le

/-- A frame gives orthogonal unit vectors also at the punctures. -/
theorem isUnitPair_of_isFrame (D : ConeDisc K J) {e : ℂ → Space}
    (he : IsFrame D.puncture D.toFun e) {z : ℂ} (hz : z ∈ upperHalf) :
    IsUnitPair (extendedDirection D z) (e z) := by
  obtain ⟨hc, -, hu⟩ := he
  have hp : ∀ v ∈ puncturedHalf D.puncture, IsUnitPair (extendedDirection D v) (e v) := by
    intro v hv
    rw [(eventually_extendedDirection D hv.2).eq_of_nhds]
    exact ⟨by simp [direction, norm_smul, D.fibre_ne_zero v hv], (hu v hv).1, (hu v hv).2⟩
  by_cases h : ∀ i, z ≠ D.puncture i
  · exact hp z ⟨hz, h⟩
  obtain ⟨i, rfl⟩ : ∃ i, z = D.puncture i := by simpa [not_forall] using h
  -- approach it from above
  have hT : Tendsto (fun t : ℝ => (D.puncture i : ℂ) + t * Complex.I) (𝓝[>] 0)
      (𝓝[upperHalf] (D.puncture i : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto' 0 _
        (by simp)), eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
          simpa [upperHalf] using ht.le⟩
  have hin : ∀ᶠ t : ℝ in 𝓝[>] 0, (D.puncture i : ℂ) + t * Complex.I ∈ puncturedHalf D.puncture :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ⟨by simpa using ht.le, fun j e => by
      have := congrArg Complex.im e
      simp at this
      exact ht.ne' this⟩
  have he' := (hc _ hz).tendsto.comp hT
  have hP' := (continuousOn_extendedDirection D _ hz).tendsto.comp hT
  refine ⟨tendsto_nhds_unique hP'.norm (tendsto_const_nhds.congr' ?_),
    tendsto_nhds_unique he'.norm (tendsto_const_nhds.congr' ?_),
    tendsto_nhds_unique (he'.inner hP') (tendsto_const_nhds.congr' ?_)⟩ <;>
    filter_upwards [hin] with t ht
  · exact (hp _ ht).1.symm
  · exact (hp _ ht).2.1.symm
  · exact (hp _ ht).2.2.symm

/-- Two frames over a disc have a continuous angle with a limit at infinity. -/
theorem exists_frame_angle (D : ConeDisc K J) {e e' : ℂ → Space}
    (he : IsFrame D.puncture D.toFun e) (he' : IsFrame D.puncture D.toFun e') :
    ∃ (φ : ℝ → ℝ) (φ₀ : ℝ), Continuous φ ∧ Tendsto φ atTop (𝓝 φ₀) ∧ Tendsto φ atBot (𝓝 φ₀) ∧
      ∀ s : ℝ, Complex.exp (φ s * Complex.I) = frameRatio (extendedDirection D s) (e s) (e' s) := by
  have hP := continuousOn_extendedDirection D
  have hcross : Continuous fun q : Space × Space => cross q.1 q.2 := by
    simp only [cross, crossProduct]
    fun_prop
  set w : ℂ → ℂ := fun z => frameRatio (extendedDirection D z) (e z) (e' z)
  have hwc : ContinuousOn w upperHalf :=
    (Complex.continuous_ofReal.comp_continuousOn (he'.1.inner he.1)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (he'.1.inner (hcross.comp_continuousOn (hP.prodMk he.1)))).mul continuousOn_const)
  have hw1 : ∀ z ∈ upperHalf, ‖w z‖ = 1 := fun z hz =>
    norm_frameRatio (isUnitPair_of_isFrame D he hz) (isUnitPair_of_isFrame D he' hz)
  obtain ⟨-, ⟨e₀, he₀⟩, -⟩ := id he
  obtain ⟨-, ⟨e₁, he₁⟩, -⟩ := id he'
  have hPl := tendsto_extendedDirection D
  have hwl : Tendsto w farEnd (𝓝 (frameRatio D.positive.start.2 e₀ e₁)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (he₁.inner he₀)).add
      (((Complex.continuous_ofReal.tendsto _).comp
        (he₁.inner ((hcross.tendsto _).comp (hPl.prodMk_nhds he₀)))).mul_const Complex.I)
  have hw0 : frameRatio D.positive.start.2 e₀ e₁ ≠ 0 := fun h => by
    have := farEnd_neBot
    have h1 : Tendsto (fun _ : ℂ => (1 : ℝ)) farEnd (𝓝 ‖(0 : ℂ)‖) :=
      (h ▸ hwl.norm).congr' ((eventually_far 0).mono fun z hz => hw1 z hz.1)
    simp at h1
  obtain ⟨L, L₀, hL, hLt, hLe⟩ := exists_angle hwc
    (fun z hz h => by simpa [h] using hw1 z hz) hwl hw0
  refine ⟨fun s => (L s).im, L₀.im, Complex.continuous_im.comp (hL.comp Complex.continuous_ofReal),
    (Complex.continuous_im.tendsto _).comp (hLt.comp tendsto_ofReal_farEnd.1),
    (Complex.continuous_im.tendsto _).comp (hLt.comp tendsto_ofReal_farEnd.2), fun s => ?_⟩
  have hs : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hre : (L s).re = 0 := by
    have := hw1 _ hs
    rwa [← hLe _ hs, Complex.norm_exp, Real.exp_eq_one_iff] at this
  refine Eq.trans ?_ (hLe _ hs)
  congr 1
  conv_rhs => rw [← Complex.re_add_im (L s), hre]
  simp

theorem exists_int_of_cos_sin {x y : ℝ} (hc : Real.cos x = Real.cos y)
    (hs : Real.sin x = Real.sin y) : ∃ n : ℤ, x - y = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, by rw [hn]; ring⟩

/-- Two coordinates of one point of the lift differ by whole turns, and the tangent of the knot
at them is the same. -/
theorem exists_int_torusPoint (hN : IsSeifertNormal K N) {a b : Fin 2 → ℝ}
    (h : torusPoint K N (a 0) (a 1) = torusPoint K N (b 0) (b 1)) :
    unitTangent K (a 0) = unitTangent K (b 0) ∧
      ∀ l, ∃ n : ℤ, a l - b l = n * (2 * Real.pi) := by
  simp only [torusPoint, Prod.mk.injEq] at h
  obtain ⟨-, k, hk⟩ := K.injective h.1
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * Real.pi)) = K 0 from
      funext (K.periodic 0)]
  have e : b 0 + k * (2 * Real.pi) = a 0 := by linarith
  have hT : unitTangent K (a 0) = unitTangent K (b 0) := by
    have := (hper.int_mul k) (b 0)
    rw [e] at this
    simp [unitTangent, this]
  have hN' : N (a 0) = N (b 0) := by
    have := (hN.periodic.int_mul k) (b 0)
    rwa [e] at this
  have hTn : ‖unitTangent K (a 0)‖ = 1 := by
    have hd : deriv (K 0) (a 0) ≠ 0 := fun h0 => K.mfderiv_ne_zero 0 (a 0) (by
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring (by erw [fderiv_apply_one_eq_deriv, h0]; rfl))
    simp [unitTangent, norm_smul, hd]
  refine ⟨hT, fun l => ?_⟩
  fin_cases l
  · exact ⟨k, by simp; linarith⟩
  · have hM : IsUnitPair (unitTangent K (a 0)) (N (a 0)) := by
      refine ⟨hTn, hN.norm_eq_one _, ?_⟩
      simp [unitTangent, real_inner_smul_right, hN.inner_deriv]
    obtain ⟨pp, ee, pe⟩ := hM.inner_self
    have heq := h.2
    rw [← hT, ← hN'] at heq
    have hc := congrArg (fun v => ⟪v, N (a 0)⟫) heq
    have hd := congrArg (fun v => ⟪v, cross (unitTangent K (a 0)) (N (a 0))⟫) heq
    simp only [inner_add_left, real_inner_smul_left, inner_cross_cross] at hc hd
    simp only [inner_cross_swap, (inner_self_cross _ _).2, pp, ee, pe, mul_zero, mul_one, zero_mul,
      neg_zero, add_zero, zero_add, sub_zero] at hc hd
    obtain ⟨n, hn⟩ := exists_int_of_cos_sin hc hd
    exact ⟨n, by simpa using hn⟩

/-- At a boundary point two systems of angles differ by whole turns and the angle of the frames. -/
theorem exists_int_boundary (D : ConeDisc K J) (hN : IsSeifertNormal K N) {e e' : ℂ → Space}
    (he : IsFrame D.puncture D.toFun e) (he' : IsFrame D.puncture D.toFun e')
    {lift lift' : ℝ → Fin 3 → ℝ} (hl : IsBoundaryLift K N D.puncture D.toFun e lift)
    (hl' : IsBoundaryLift K N D.puncture D.toFun e' lift') {φ : ℝ} {s : ℝ}
    (hs : ∀ i, s ≠ D.puncture i)
    (hφ : Complex.exp (φ * Complex.I) = frameRatio (extendedDirection D s) (e s) (e' s))
    (j : Fin 3) :
    ∃ n : ℤ, lift s j - lift' s j - (![0, 0, 1] : Fin 3 → ℝ) j * φ = n * (2 * Real.pi) := by
  have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hp := (eventually_extendedDirection D (z := (s : ℂ))
    fun i h => hs i (Complex.ofReal_injective h)).eq_of_nhds
  have hu := isUnitPair_of_isFrame D he hsU
  have hu' := isUnitPair_of_isFrame D he' hsU
  rw [hp] at hu hu' hφ
  obtain ⟨-, h1, h2⟩ := hl s hs
  obtain ⟨-, h1', h2'⟩ := hl' s hs
  obtain ⟨hT, hn⟩ := exists_int_torusPoint hN (a := ![lift s 0, lift s 1])
    (b := ![lift' s 0, lift' s 1]) (by simpa using h1.trans h1'.symm)
  fin_cases j
  · obtain ⟨n, hn⟩ := hn 0
    exact ⟨n, by simpa using hn⟩
  · obtain ⟨n, hn⟩ := hn 1
    exact ⟨n, by simpa using hn⟩
  · have heq := h2.symm.trans ((by simpa using hT : _ = _).trans h2')
    have := exp_angle_eq hu hu' heq
    rw [← hφ, ← Complex.exp_add] at this
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp
    linarith

/-- An integer valued function continuous on an interval has one limit there. -/
theorem eq_of_tendsto_of_integer {I : Set ℝ} (hI : IsPreconnected I) {G : ℝ → ℝ}
    (hc : ∀ s ∈ I, ContinuousAt G s) (hi : ∀ s ∈ I, ∃ n : ℤ, G s = n) {F F' : Filter ℝ}
    [F.NeBot] [F'.NeBot] (hF : I ∈ F) (hF' : I ∈ F') {a b : ℝ} (ha : Tendsto G F (𝓝 a))
    (hb : Tendsto G F' (𝓝 b)) : a = b := by
  obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hF
  have hconst : ∀ t ∈ I, G t = G s := fun t ht => eq_of_isPreconnected_of_integer hI
    (fun t ht => (hc t ht).continuousWithinAt) hi ht hs
  exact (tendsto_nhds_unique ha (tendsto_const_nhds.congr'
      (Filter.mem_of_superset hF fun t ht => (hconst t ht).symm))).trans
    (tendsto_nhds_unique hb (tendsto_const_nhds.congr'
      (Filter.mem_of_superset hF' fun t ht => (hconst t ht).symm))).symm

/-- A disc has at most one tuple of arc classes. -/
theorem hasArcClasses_eq (D : ConeDisc K J) {hN : IsSeifertNormal K N}
    {path : ∀ c, CappingCoord K N c} {A A' : Fin (D.arity + 1) → Fin 2 → ℤ}
    (h : D.HasArcTurns hN path A) (h' : D.HasArcTurns hN path A') : A = A' := by
  obtain ⟨lift, top, bot, left, right, hl, ht, hb, hlr, hA⟩ := h
  obtain ⟨lift', top', bot', left', right', hl', ht', hb', hlr', hA'⟩ := h'
  funext j l
  set x := D.puncture
  have hx : StrictMono x := D.puncture_strictMono
  set G : ℝ → ℝ := fun s => (lift s l - lift' s l) / (2 * Real.pi) with hG
  let I : Set ℝ := {s | ∀ i : Fin D.arity, ((i : ℕ) < j → x i < s) ∧ ((j : ℕ) ≤ i → s < x i)}
  have hI : IsPreconnected I := Set.OrdConnected.isPreconnected ⟨fun u hu v hv w hw i =>
    ⟨fun hi => ((hu i).1 hi).trans_le hw.1, fun hi => hw.2.trans_lt ((hv i).2 hi)⟩⟩
  have hne : ∀ s ∈ I, ∀ i, s ≠ x i := fun s hs i => by
    rcases lt_or_ge (i : ℕ) j with hi | hi
    · exact ((hs i).1 hi).ne'
    · exact ((hs i).2 hi).ne
  have hc : ∀ s ∈ I, ContinuousAt G s := fun s hs =>
    (((continuous_apply l).continuousAt.comp (hl s (hne s hs)).1).sub
      ((continuous_apply l).continuousAt.comp (hl' s (hne s hs)).1)).div_const _
  have hi : ∀ s ∈ I, ∃ n : ℤ, G s = n := fun s hs => by
    obtain ⟨n, hn⟩ := (exists_int_torusPoint hN
      ((hl s (hne s hs)).2.trans (hl' s (hne s hs)).2.symm)).2 l
    exact ⟨n, by rw [hG]; simp only; rw [hn]; field_simp⟩
  let F : Filter ℝ := Fin.cons (α := fun _ => Filter ℝ) atBot (fun i => 𝓝[>] x i) j
  let F' : Filter ℝ := Fin.snoc (α := fun _ => Filter ℝ) (fun i => 𝓝[<] x i) atTop j
  have hlim : ∀ {a b : Fin 2 → ℝ} {E : Filter ℝ}, Tendsto lift E (𝓝 a) →
      Tendsto lift' E (𝓝 b) → Tendsto G E (𝓝 ((a l - b l) / (2 * Real.pi))) := fun ha hb =>
    ((tendsto_pi_nhds.1 ha l).sub (tendsto_pi_nhds.1 hb l)).div_const _
  have hstart : I ∈ F ∧ F.NeBot ∧ Tendsto G F
      (𝓝 ((Fin.cons (α := fun _ => Fin 2 → ℝ) bot right j l -
        Fin.cons (α := fun _ => Fin 2 → ℝ) bot' right' j l) / (2 * Real.pi))) := by
    refine Fin.cases ?_ (fun a => ?_) j (motive := fun j =>
      ({s | ∀ i : Fin D.arity, ((i : ℕ) < j → x i < s) ∧ ((j : ℕ) ≤ i → s < x i)} : Set ℝ) ∈
          Fin.cons (α := fun _ => Filter ℝ) atBot (fun i => 𝓝[>] x i) j ∧
        (Fin.cons (α := fun _ => Filter ℝ) atBot (fun i => 𝓝[>] x i) j).NeBot ∧
        Tendsto G (Fin.cons (α := fun _ => Filter ℝ) atBot (fun i => 𝓝[>] x i) j)
          (𝓝 ((Fin.cons (α := fun _ => Fin 2 → ℝ) bot right j l -
            Fin.cons (α := fun _ => Fin 2 → ℝ) bot' right' j l) / (2 * Real.pi))))
    · refine ⟨?_, by simpa using atBot_neBot, by simpa using hlim hb hb'⟩
      simp only [Fin.cons_zero, Fin.val_zero, Nat.not_lt_zero, false_implies, true_and,
        Nat.zero_le, true_implies]
      exact eventually_all.2 fun i => eventually_lt_atBot (x i)
    · refine ⟨?_, by simpa using nhdsGT_neBot (x a), by simpa using hlim (hlr a).2 (hlr' a).2⟩
      simp only [Fin.cons_succ, Fin.val_succ]
      refine eventually_all.2 fun i => ?_
      rcases le_or_gt i a with hia | hia
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨fun _ => (hx.monotone hia).trans_lt hs, fun hh => by
          exact absurd hh (by omega)⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (hx hia))] with s hs
        exact ⟨fun hh => absurd hh (by omega), fun _ => hs⟩
  have hend : I ∈ F' ∧ F'.NeBot ∧ Tendsto G F'
      (𝓝 ((Fin.snoc (α := fun _ => Fin 2 → ℝ) left top j l -
        Fin.snoc (α := fun _ => Fin 2 → ℝ) left' top' j l) / (2 * Real.pi))) := by
    refine Fin.lastCases ?_ (fun a => ?_) j (motive := fun j =>
      ({s | ∀ i : Fin D.arity, ((i : ℕ) < j → x i < s) ∧ ((j : ℕ) ≤ i → s < x i)} : Set ℝ) ∈
          Fin.snoc (α := fun _ => Filter ℝ) (fun i => 𝓝[<] x i) atTop j ∧
        (Fin.snoc (α := fun _ => Filter ℝ) (fun i => 𝓝[<] x i) atTop j).NeBot ∧
        Tendsto G (Fin.snoc (α := fun _ => Filter ℝ) (fun i => 𝓝[<] x i) atTop j)
          (𝓝 ((Fin.snoc (α := fun _ => Fin 2 → ℝ) left top j l -
            Fin.snoc (α := fun _ => Fin 2 → ℝ) left' top' j l) / (2 * Real.pi))))
    · refine ⟨?_, by simpa using atTop_neBot, by simpa using hlim ht ht'⟩
      simp only [Fin.snoc_last, Fin.val_last]
      refine eventually_all.2 fun i => (eventually_gt_atTop (x i)).mono fun s hs => ?_
      exact ⟨fun _ => hs, fun hh => absurd hh (not_le.2 i.isLt)⟩
    · refine ⟨?_, by simpa using nhdsLT_neBot (x a), by simpa using hlim (hlr a).1 (hlr' a).1⟩
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      refine eventually_all.2 fun i => ?_
      rcases lt_or_ge i a with hia | hia
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds (hx hia))] with s hs
        exact ⟨fun _ => hs, fun hh => absurd hh (by omega)⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨fun hh => absurd hh (by omega), fun _ => lt_of_lt_of_le hs (hx.monotone hia)⟩
  have := hstart.2.1
  have := hend.2.1
  have e := eq_of_tendsto_of_integer hI hc hi hstart.1 hend.1 hstart.2.2 hend.2.2
  rw [div_left_inj' (by positivity)] at e
  have h1 := hA j l
  have h2 := hA' j l
  have : (A j l : ℝ) = A' j l :=
    mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by linarith)
  exact_mod_cast this

/-- A disc has at most one weight. -/
theorem hasFramedWeight_eq (D : ConeDisc K J) {hN : IsSeifertNormal K N}
    {path : ∀ c, FramedPath K N c} {m m' : Fin 3 → ℤ} (h : D.HasFramedWeight hN path m)
    (h' : D.HasFramedWeight hN path m') : m = m' := by
  obtain ⟨-, e, lift, top, bot, left, right, he, hl, ht, hb, hlr, h0, h1, h2⟩ := h
  obtain ⟨-, e', lift', top', bot', left', right', he', hl', ht', hb', hlr', h0', h1', h2'⟩ := h'
  obtain ⟨φ, φ₀, hφc, hφt, hφb, hφ⟩ := exists_frame_angle D he he'
  have key : ∀ j, top j - bot j - (path D.positive).jump j -
        ∑ i, (right i j - left i j - (path (D.negative i)).jump j) =
      top' j - bot' j - (path D.positive).jump j -
        ∑ i, (right' i j - left' i j - (path (D.negative i)).jump j) := by
    intro j
    set c : ℝ := (![0, 0, 1] : Fin 3 → ℝ) j
    have hG := total_eq_jumps D.puncture_strictMono
      (G := fun s => (lift s j - lift' s j - c * φ s) / (2 * Real.pi))
      (top := (top j - top' j - c * φ₀) / (2 * Real.pi))
      (bot := (bot j - bot' j - c * φ₀) / (2 * Real.pi))
      (left := fun i => (left i j - left' i j - c * φ (D.puncture i)) / (2 * Real.pi))
      (right := fun i => (right i j - right' i j - c * φ (D.puncture i)) / (2 * Real.pi))
      (fun s hs => by
        refine ⟨((((continuous_apply j).continuousAt.comp (hl s hs).1).sub
          ((continuous_apply j).continuousAt.comp (hl' s hs).1)).sub
          (hφc.continuousAt.const_mul c)).div_const _, ?_⟩
        obtain ⟨n, hn⟩ := exists_int_boundary D hN he he' hl hl' hs (hφ s) j
        exact ⟨n, by rw [hn]; field_simp⟩)
      ((((tendsto_pi_nhds.1 ht j).sub (tendsto_pi_nhds.1 ht' j)).sub
        (hφt.const_mul c)).div_const _)
      ((((tendsto_pi_nhds.1 hb j).sub (tendsto_pi_nhds.1 hb' j)).sub
        (hφb.const_mul c)).div_const _)
      (fun i => ⟨(((tendsto_pi_nhds.1 (hlr i).1 j).sub (tendsto_pi_nhds.1 (hlr' i).1 j)).sub
        ((hφc.tendsto _).mono_left nhdsWithin_le_nhds |>.const_mul c)).div_const _,
        (((tendsto_pi_nhds.1 (hlr i).2 j).sub (tendsto_pi_nhds.1 (hlr' i).2 j)).sub
        ((hφc.tendsto _).mono_left nhdsWithin_le_nhds |>.const_mul c)).div_const _⟩)
    rw [← sub_div, Finset.sum_congr rfl fun i _ => (sub_div _ _ _).symm, ← Finset.sum_div,
      div_left_inj' (by positivity)] at hG
    simp only [Finset.sum_sub_distrib] at hG ⊢
    linarith
  have hπ := Real.pi_ne_zero
  simp only [← key] at h0' h1' h2'
  have e0 : (m 0 : ℝ) = m' 0 :=
    mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (h0.symm.trans h0')
  have e1 : (m 1 : ℝ) = m' 1 :=
    mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (h1.symm.trans h1')
  have e2 : (m 2 : ℝ) = m' 2 :=
    mul_left_cancel₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity)
      (neg_inj.1 (h2.symm.trans h2'))
  funext i
  fin_cases i
  · exact_mod_cast e0
  · exact_mod_cast e1
  · exact_mod_cast e2

end KnotContact

end
