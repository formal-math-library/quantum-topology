import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Hausdorff

/-!
# A chart along an arc between two crossings

A plane curve runs from a crossing at the parameter `s` to the next one at `p`.  Near this arc
there is a chart in which the arc lies on the first axis from `0` to `1` and the two strands that
cross it at its ends are the vertical lines over `0` and `1`; nothing else of the curve enters a
thin rectangle of the chart.

## Main results

* `GaussWord.FingerSite.exists_chart`: the chart.
-/

open scoped ContDiff Topology
open Set Filter Diagram

namespace GaussWord

/-- The vector turned by a right angle, counterclockwise. -/
def quarterTurn (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]

/-- A vector is the combination of a nonzero vector and its quarter turn read off by areas and
products. -/
theorem eq_quarterTurn_combination {X : EuclideanSpace ℝ (Fin 2)} (hX : X ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (planeDet X w / (X 0 * X 0 + X 1 * X 1)) • quarterTurn X +
      ((X 0 * w 0 + X 1 * w 1) / (X 0 * X 0 + X 1 * X 1)) • X := by
  have h : X 0 * X 0 + X 1 * X 1 ≠ 0 := fun h0 => hX (by
    ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (X 0), mul_self_nonneg (X 1)])
  ext i
  fin_cases i <;>
    simp only [quarterTurn, planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h] <;> ring

/-- The area spanned by a vector and a combination of its quarter turn and itself. -/
theorem planeDet_quarterTurn_combination (X : EuclideanSpace ℝ (Fin 2)) (A B : ℝ) :
    planeDet X (A • quarterTurn X + B • X) = A * (X 0 * X 0 + X 1 * X 1) := by
  simp [planeDet, quarterTurn]
  ring

/-- Two crossings at the ends of an arc of the curve `γ` that meets nothing in between: the arc
runs from the parameter `s` to `p`, the crossing at `s` is with the parameter `q` and the one at
`p` with `r`; `z` and `σ` are the signs of the areas of the velocities. -/
structure FingerSite (γ : ℝ → EuclideanSpace ℝ (Fin 2)) where
  /-- The parameter at the beginning of the arc. -/
  s : ℝ
  /-- The parameter at the end of the arc. -/
  p : ℝ
  /-- The other parameter at the first crossing. -/
  q : ℝ
  /-- The other parameter at the second crossing. -/
  r : ℝ
  /-- The margin. -/
  η : ℝ
  /-- The sign of the area at the first crossing. -/
  z : ℤˣ
  /-- The sign of the area at the second crossing. -/
  σ : ℤˣ
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- The curve is immersed. -/
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  /-- The curve is the line far out. -/
  eq_line : ∃ R, ∀ t, R ≤ |t| → γ t = !₂[t, 0]
  /-- The arc goes forwards. -/
  lt : s < p
  /-- The margin is positive. -/
  pos : 0 < η
  /-- The first crossing. -/
  eq_s : γ s = γ q
  /-- The second crossing. -/
  eq_p : γ p = γ r
  /-- The sign at the first crossing. -/
  det_s : 0 < ((z : ℤ) : ℝ) * planeDet (deriv γ s) (deriv γ q)
  /-- The sign at the second crossing. -/
  det_p : 0 < ((σ : ℤ) : ℝ) * planeDet (deriv γ p) (deriv γ r)
  /-- The second strand at the first crossing is away from the arc. -/
  q_notMem : q ∉ Icc (s - η) (p + η)
  /-- The second strand at the second crossing is away from the arc. -/
  r_notMem : r ∉ Icc (s - η) (p + η)
  /-- The arc meets nothing else. -/
  meet : ∀ u ∈ Icc (s - η) (p + η), ∀ t, γ t = γ u → t = u ∨ (u = s ∧ t = q) ∨ (u = p ∧ t = r)

namespace FingerSite

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (F : FingerSite γ)

/-- The parameter of the arc over the first coordinate. -/
def arcParam (ξ : ℝ) : ℝ := F.s + ξ * (F.p - F.s)

/-- The velocity of the first crossing strand, oriented across the arc to the left. -/
noncomputable def leftDir : EuclideanSpace ℝ (Fin 2) := ((F.z : ℤ) : ℝ) • deriv γ F.q

/-- The velocity of the second crossing strand, oriented across the arc to the left. -/
noncomputable def rightDir : EuclideanSpace ℝ (Fin 2) := ((F.σ : ℤ) : ℝ) • deriv γ F.r

/-- A field of vectors across the arc that agrees with the two strands at its ends. -/
noncomputable def across (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let X := deriv γ F.s
  let Y := deriv γ F.p
  ((1 - ξ) * (planeDet X F.leftDir / (X 0 * X 0 + X 1 * X 1)) +
      ξ * (planeDet Y F.rightDir / (Y 0 * Y 0 + Y 1 * Y 1))) •
      quarterTurn (deriv γ (F.arcParam ξ)) +
    ((1 - ξ) * ((X 0 * F.leftDir 0 + X 1 * F.leftDir 1) / (X 0 * X 0 + X 1 * X 1)) +
      ξ * ((Y 0 * F.rightDir 0 + Y 1 * F.rightDir 1) / (Y 0 * Y 0 + Y 1 * Y 1))) •
      deriv γ (F.arcParam ξ)

/-- The chart: the arc, the two strands, and straight lines across the arc between them. -/
noncomputable def chart (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ (F.arcParam v.1) + v.2 • F.across v.1 +
    (1 - v.1) • (γ (F.q + ((F.z : ℤ) : ℝ) * v.2) - γ F.q - v.2 • F.leftDir) +
    v.1 • (γ (F.r + ((F.σ : ℤ) : ℝ) * v.2) - γ F.r - v.2 • F.rightDir)

/-- The field at the beginning of the arc is the first strand. -/
theorem across_zero : F.across 0 = F.leftDir := by
  simpa [across, arcParam] using (eq_quarterTurn_combination (F.deriv_ne_zero F.s) F.leftDir).symm

/-- The field at the end of the arc is the second strand. -/
theorem across_one : F.across 1 = F.rightDir := by
  simpa [across, arcParam] using
    (eq_quarterTurn_combination (F.deriv_ne_zero F.p) F.rightDir).symm

/-- The field crosses the arc from right to left. -/
theorem planeDet_across_pos {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    0 < planeDet (deriv γ (F.arcParam ξ)) (F.across ξ) := by
  have hn : ∀ t, 0 < deriv γ t 0 * deriv γ t 0 + deriv γ t 1 * deriv γ t 1 := fun t => by
    by_contra h
    refine F.deriv_ne_zero t ?_
    ext i
    fin_cases i <;> simp <;>
      nlinarith [mul_self_nonneg (deriv γ t 0), mul_self_nonneg (deriv γ t 1)]
  have h₁ : 0 < planeDet (deriv γ F.s) F.leftDir := by
    have := F.det_s
    simp [leftDir, planeDet] at this ⊢
    linarith
  have h₂ : 0 < planeDet (deriv γ F.p) F.rightDir := by
    have := F.det_p
    simp [rightDir, planeDet] at this ⊢
    linarith
  rw [across, planeDet_quarterTurn_combination]
  refine mul_pos ?_ (hn _)
  rcases hξ.2.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (div_pos h₁ (hn _)))
      (mul_nonneg hξ.1 (div_nonneg h₂.le (hn _).le))
  · simpa [h] using div_pos h₂ (hn F.p)

/-- The chart is smooth. -/
theorem contDiff_chart : ContDiff ℝ ∞ F.chart := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 F.contDiff).2
  have ha : ContDiff ℝ ∞ fun v : ℝ × ℝ => F.arcParam v.1 := by unfold arcParam; fun_prop
  have hda : ContDiff ℝ ∞ fun v : ℝ × ℝ => deriv γ (F.arcParam v.1) := hd.comp ha
  have hq : ContDiff ℝ ∞ fun v : ℝ × ℝ => quarterTurn (deriv γ (F.arcParam v.1)) := by
    refine contDiff_euclidean.2 fun i => ?_
    have h := contDiff_euclidean.1 hda
    fin_cases i
    · simpa [quarterTurn] using (h 1).neg
    · simpa [quarterTurn] using h 0
  have hs : ∀ c₀ c₁ : ℝ, ContDiff ℝ ∞ fun v : ℝ × ℝ => (1 - v.1) * c₀ + v.1 * c₁ :=
    fun c₀ c₁ => by fun_prop
  have hac : ContDiff ℝ ∞ fun v : ℝ × ℝ => F.across v.1 :=
    ((hs _ _).smul hq).add ((hs _ _).smul hda)
  have hγ : ∀ c b : ℝ, ContDiff ℝ ∞ fun v : ℝ × ℝ => γ (c + b * v.2) := fun c b =>
    F.contDiff.comp (by fun_prop)
  exact (((F.contDiff.comp ha).add (contDiff_snd.smul hac)).add
    ((contDiff_const.sub contDiff_fst).smul
      (((hγ _ _).sub contDiff_const).sub (contDiff_snd.smul contDiff_const)))).add
    (contDiff_fst.smul (((hγ _ _).sub contDiff_const).sub (contDiff_snd.smul contDiff_const)))

/-- On the axis the chart is the arc. -/
theorem chart_axis (ξ : ℝ) : F.chart (ξ, 0) = γ (F.arcParam ξ) := by
  simp [chart]

/-- Over the first end the chart is the first strand. -/
theorem chart_left (δ : ℝ) : F.chart (0, δ) = γ (F.q + ((F.z : ℤ) : ℝ) * δ) := by
  simp [chart, across_zero, arcParam, F.eq_s]

/-- Over the second end the chart is the second strand. -/
theorem chart_right (δ : ℝ) : F.chart (1, δ) = γ (F.r + ((F.σ : ℤ) : ℝ) * δ) := by
  simp [chart, across_one, arcParam, F.eq_p]

/-- The derivative of the chart on the axis: along the arc and along the field. -/
theorem fderiv_chart_axis (ξ : ℝ) :
    fderiv ℝ F.chart (ξ, 0) (1, 0) = (F.p - F.s) • deriv γ (F.arcParam ξ) ∧
      fderiv ℝ F.chart (ξ, 0) (0, 1) = F.across ξ := by
  have hΦ := ((F.contDiff_chart).differentiable (by simp) (ξ, 0)).hasFDerivAt
  have hg := fun t => (F.contDiff.differentiable (by simp) t).hasDerivAt
  constructor
  · have hl : HasDerivAt (fun h : ℝ => (h, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) ξ :=
      (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ 0)
    have h1 := hΦ.comp_hasDerivAt ξ hl
    simp only [Function.comp_def, chart_axis] at h1
    have h2 : HasDerivAt (fun h => γ (F.arcParam h)) ((F.p - F.s) • deriv γ (F.arcParam ξ)) ξ := by
      have : HasDerivAt F.arcParam (F.p - F.s) ξ := by
        unfold arcParam
        simpa using ((hasDerivAt_id ξ).mul_const (F.p - F.s)).const_add F.s
      exact (hg (F.arcParam ξ)).scomp ξ this
    exact h1.unique h2
  · have hl : HasDerivAt (fun h : ℝ => (ξ, h)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) ξ).prodMk (hasDerivAt_id (0 : ℝ))
    have h1 := hΦ.comp_hasDerivAt (0 : ℝ) hl
    have hstrand : ∀ c b : ℝ, HasDerivAt (fun h : ℝ => γ (c + b * h)) (b • deriv γ c) 0 := by
      intro c b
      have : HasDerivAt (fun h : ℝ => c + b * h) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add c
      have h := HasDerivAt.scomp (0 : ℝ) (h := fun h : ℝ => c + b * h) (g₁ := γ)
        (g₁' := deriv γ c) (by simpa using hg c) this
      exact h
    have h2 : HasDerivAt (fun h => F.chart (ξ, h)) (F.across ξ) 0 := by
      have a := (((hasDerivAt_id (0 : ℝ)).smul_const (F.across ξ)).const_add
        (γ (F.arcParam ξ))).add
        ((((hstrand F.q ((F.z : ℤ) : ℝ)).sub_const (γ F.q)).sub
          ((hasDerivAt_id (0 : ℝ)).smul_const F.leftDir)).const_smul (1 - ξ))
      have b := a.add ((((hstrand F.r ((F.σ : ℤ) : ℝ)).sub_const (γ F.r)).sub
          ((hasDerivAt_id (0 : ℝ)).smul_const F.rightDir)).const_smul ξ)
      have b' : HasDerivAt (fun h => F.chart (ξ, h)) _ 0 := b
      simpa [leftDir, rightDir] using b'
    exact h1.unique h2

/-- A linear map of the plane into itself with positive area on the standard basis is injective. -/
theorem det2_apply (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v w : ℝ × ℝ) :
    planeDet (L v) (L w) = (v.1 * w.2 - v.2 * w.1) * planeDet (L (1, 0)) (L (0, 1)) := by
  have hL : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hL v, hL w]
  simp [planeDet]
  ring

/-- The rectangle of half width `a` around the arc in the chart. -/
def rect (a : ℝ) : Set (ℝ × ℝ) := Icc (-a) (1 + a) ×ˢ Icc (-a) a

/-- Away from the parameters near the crossings the curve stays away from the arc in the
chart. -/
theorem exists_isOpen_not_meet {b : ℝ} (hb : 0 < b) (J : Set ℝ) (hJ : IsCompact J) :
    ∃ V, Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ V ∧ IsOpen V ∧ ∀ w ∈ V, ∀ t ∈ J \
      (Ioo (F.s - b * (F.p - F.s)) (F.p + b * (F.p - F.s)) ∪ Ioo (F.q - b) (F.q + b) ∪
        Ioo (F.r - b) (F.r + b)), γ t ≠ F.chart w := by
  set C := J \ (Ioo (F.s - b * (F.p - F.s)) (F.p + b * (F.p - F.s)) ∪ Ioo (F.q - b) (F.q + b) ∪
    Ioo (F.r - b) (F.r + b)) with hC
  have hCc : IsCompact C := hJ.diff ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo)
  refine ⟨interior {w | ∀ t ∈ C, γ t ≠ F.chart w}, fun v hv => ?_, isOpen_interior,
    fun w hw => interior_subset (s := {w | ∀ t ∈ C, γ t ≠ F.chart w}) hw⟩
  obtain ⟨ξ, δ⟩ := v
  obtain ⟨hξ, hδ⟩ := hv
  obtain rfl : δ = 0 := hδ
  refine mem_interior_iff_mem_nhds.2 (hCc.eventually_forall_of_forall_eventually fun t ht => ?_)
  have hps : 0 < F.p - F.s := sub_pos.2 F.lt
  have harc : F.arcParam ξ ∈ Icc F.s F.p :=
    ⟨by unfold arcParam; nlinarith [hξ.1], by unfold arcParam; nlinarith [hξ.2]⟩
  have hwide : Icc F.s F.p ⊆ Icc (F.s - F.η) (F.p + F.η) :=
    Icc_subset_Icc (by linarith [F.pos]) (by linarith [F.pos])
  have hne : γ t ≠ F.chart (ξ, 0) := fun h => by
    rw [chart_axis] at h
    have hbp : 0 < b * (F.p - F.s) := mul_pos hb hps
    refine ht.2 ?_
    rcases F.meet _ (hwide harc) _ h with e | ⟨-, e⟩ | ⟨-, e⟩
    · exact .inl (.inl ⟨by linarith [harc.1], by linarith [harc.2]⟩)
    · exact .inl (.inr ⟨by linarith, by linarith⟩)
    · exact .inr ⟨by linarith, by linarith⟩
  have hc : ContinuousAt (fun x : (ℝ × ℝ) × ℝ => (F.chart x.1, γ x.2)) ((ξ, 0), t) :=
    ((F.contDiff_chart.continuous.comp continuous_fst).prodMk
      (F.contDiff.continuous.comp continuous_snd)).continuousAt
  exact (hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne.symm)).mono
    fun x hx e => hx e.symm

/-- **The chart along the arc.**  On a thin rectangle it is an injective local diffeomorphism that
keeps orientation, and the curve enters it only along the three axes, at parameters near the
crossings. -/
theorem exists_chart : ∃ a, 0 < a ∧ a < 1 ∧ a * (F.p - F.s) < F.η ∧ a < F.η ∧
    InjOn F.chart (rect a) ∧
    (∀ v ∈ rect a, 0 < planeDet (fderiv ℝ F.chart v (1, 0)) (fderiv ℝ F.chart v (0, 1))) ∧
    ∀ t v, v ∈ rect a → γ t = F.chart v →
      (v.2 = 0 ∧ t = F.arcParam v.1) ∨ (v.1 = 0 ∧ t = F.q + ((F.z : ℤ) : ℝ) * v.2) ∨
        (v.1 = 1 ∧ t = F.r + ((F.σ : ℤ) : ℝ) * v.2) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hps : 0 < F.p - F.s := sub_pos.2 F.lt
  have hpos : ∀ v ∈ S, 0 < planeDet (fderiv ℝ F.chart v (1, 0)) (fderiv ℝ F.chart v (0, 1)) := by
    rintro ⟨ξ, δ⟩ ⟨hξ, rfl⟩
    obtain ⟨h1, h2⟩ := F.fderiv_chart_axis ξ
    have e : ∀ c X N, planeDet (c • X) N = c * planeDet X N := fun c X N => by
      simp [planeDet]; ring
    rw [h1, h2, e]
    exact mul_pos hps (F.planeDet_across_pos hξ)
  have hcont : Continuous fun v =>
      planeDet (fderiv ℝ F.chart v (1, 0)) (fderiv ℝ F.chart v (0, 1)) := by
    have h := (F.contDiff_chart.continuous_fderiv (by simp))
    have h1 := h.clm_apply continuous_const (f := fun v => fderiv ℝ F.chart v)
      (g := fun _ => ((1 : ℝ), (0 : ℝ)))
    have h2 := h.clm_apply continuous_const (f := fun v => fderiv ℝ F.chart v)
      (g := fun _ => ((0 : ℝ), (1 : ℝ)))
    simp only [planeDet]
    fun_prop
  have harc : ∀ {ξ : ℝ}, ξ ∈ Icc (0 : ℝ) 1 → F.arcParam ξ ∈ Icc F.s F.p := fun {ξ} hξ =>
    ⟨by unfold arcParam; nlinarith [hξ.1], by unfold arcParam; nlinarith [hξ.2]⟩
  have hwide : Icc F.s F.p ⊆ Icc (F.s - F.η) (F.p + F.η) :=
    Icc_subset_Icc (by linarith [F.pos]) (by linarith [F.pos])
  have hinj : InjOn F.chart S := by
    rintro ⟨ξ, δ⟩ ⟨hξ, rfl⟩ ⟨ξ', δ'⟩ ⟨hξ', rfl⟩ h
    rw [chart_axis, chart_axis] at h
    rcases F.meet _ (hwide (harc hξ')) _ h with e | ⟨-, e⟩ | ⟨-, e⟩
    · simpa [arcParam, hps.ne'] using e
    · exact absurd (hwide (harc hξ)) (e ▸ F.q_notMem)
    · exact absurd (hwide (harc hξ)) (e ▸ F.r_notMem)
  have hloc : ∀ v ∈ S, ∃ u ∈ 𝓝 v, InjOn F.chart u := by
    intro v hv
    have hbij : Function.Injective (fderiv ℝ F.chart v) := fun x y h => by
      have h1 := det2_apply (fderiv ℝ F.chart v) (x - y) (1, 0)
      have h2 := det2_apply (fderiv ℝ F.chart v) (x - y) (0, 1)
      simp [map_sub, h, planeDet] at h1 h2
      have hne := (hpos v hv).ne'
      simp [planeDet] at hne
      have k1 := h2.resolve_right hne
      have k2 := h1.resolve_right hne
      exact Prod.ext (by linarith) (by linarith)
    let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ F.chart v : ℝ × ℝ →ₗ[ℝ] _) hbij
        (by simp)).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt F.chart (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v := by
      have he : (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = fderiv ℝ F.chart v := by
        ext x <;> rfl
      rw [he]
      exact F.contDiff_chart.contDiffAt.hasStrictFDerivAt (by simp)
    exact ⟨_, (hstrict.toOpenPartialHomeomorph F.chart).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source,
      fun x hx y hy h => (hstrict.toOpenPartialHomeomorph F.chart).injOn hx hy h⟩
  obtain ⟨U, hU, hSU, hUinj⟩ := hinj.exists_isOpen_superset hSc
    (fun v _ => F.contDiff_chart.continuous.continuousAt) hloc
  set U' := U ∩ {v | 0 < planeDet (fderiv ℝ F.chart v (1, 0)) (fderiv ℝ F.chart v (0, 1))}
  have hU' : IsOpen U' := hU.inter (isOpen_lt continuous_const hcont)
  have hSU' : S ⊆ U' := fun v hv => ⟨hSU hv, hpos v hv⟩
  obtain ⟨a₁, ha₁, hsub₁⟩ := hSc.exists_cthickening_subset_open hU' hSU'
  have hrect : ∀ {b : ℝ}, 0 ≤ b → rect b ⊆ Metric.cthickening b S := by
    rintro b hb ⟨ξ, δ⟩ ⟨hξ, hδ⟩
    refine Metric.mem_cthickening_of_dist_le _ (max 0 (min 1 ξ), (0 : ℝ)) _ _
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    refine max_le (abs_le.2 ?_) (abs_le.2 ⟨hδ.1, hδ.2⟩)
    rcases max_cases 0 (min 1 ξ) with ⟨e, hm⟩ | ⟨e, hm⟩ <;>
      rcases min_cases 1 ξ with ⟨e', hm'⟩ | ⟨e', hm'⟩ <;> constructor <;>
        linarith [hξ.1, hξ.2]
  -- the curve meets the arc only at the crossings
  obtain ⟨R, hR⟩ := F.eq_line
  obtain ⟨B, hB⟩ := ((hSc.cthickening (r := a₁)).image F.contDiff_chart.continuous).isBounded
    |>.exists_norm_le
  have hfar : ∀ t, max R (B + 1) ≤ |t| → ∀ v ∈ rect a₁, γ t ≠ F.chart v := by
    intro t ht v hv h
    have h1 := hB _ (mem_image_of_mem F.chart (hrect ha₁.le hv))
    rw [← h, hR t ((le_max_left _ _).trans ht)] at h1
    have h2 := abs_le.1 ((PiLp.norm_apply_le (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) 0).trans h1)
    simp at h2
    rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [(le_max_right R (B + 1)).trans ht]
  obtain ⟨V, hSV, hV, hVC⟩ := F.exists_isOpen_not_meet ha₁
    (Icc (-max R (B + 1)) (max R (B + 1))) isCompact_Icc
  obtain ⟨a₂, ha₂, hsub₂⟩ := hSc.exists_cthickening_subset_open hV hSV
  set a := min (min (min a₁ a₂) (F.η / 2)) (min (F.η / (2 * (F.p - F.s))) (1 / 2)) with ha
  have hle : a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ F.η / 2 ∧ a ≤ F.η / (2 * (F.p - F.s)) ∧ a ≤ 1 / 2 :=
    ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hapos : 0 < a := lt_min (lt_min (lt_min ha₁ ha₂) (half_pos F.pos))
    (lt_min (div_pos F.pos (by positivity)) one_half_pos)
  have hmul : a * (F.p - F.s) ≤ F.η / 2 := by
    have := (le_div_iff₀ (by positivity)).1 hle.2.2.2.1
    linarith
  have hsubU : ∀ {b}, 0 ≤ b → b ≤ a₁ → rect b ⊆ U' := fun hb hb' =>
    (hrect hb).trans ((Metric.cthickening_mono hb' S).trans hsub₁)
  refine ⟨a, hapos, by linarith [hle.2.2.2.2], by linarith [F.pos], by linarith [F.pos, hle.2.2.1],
    hUinj.mono fun v hv => (hsubU hapos.le hle.1 hv).1,
    fun v hv => (hsubU hapos.le hle.1 hv).2, fun t v hv h => ?_⟩
  have hv₁ : v ∈ rect a₁ := ⟨⟨by linarith [hv.1.1, hle.1], by linarith [hv.1.2, hle.1]⟩,
    ⟨by linarith [hv.2.1, hle.1], by linarith [hv.2.2, hle.1]⟩⟩
  have hvU : v ∈ U := (hsubU ha₁.le le_rfl hv₁).1
  have htW : t ∈ Ioo (F.s - a₁ * (F.p - F.s)) (F.p + a₁ * (F.p - F.s)) ∪
      Ioo (F.q - a₁) (F.q + a₁) ∪ Ioo (F.r - a₁) (F.r + a₁) := by
    by_contra htW
    by_cases ht : |t| ≤ max R (B + 1)
    · exact hVC v (hsub₂ ((Metric.cthickening_mono hle.2.1 S) (hrect hapos.le hv))) t
        ⟨abs_le.1 ht, htW⟩ h
    · exact hfar t (le_of_not_ge ht) v hv₁ h
  rcases htW with (ht | ht) | ht
  · set ξ := (t - F.s) / (F.p - F.s) with hξ
    have e : F.arcParam ξ = t := by
      rw [arcParam, hξ, div_mul_cancel₀ _ hps.ne']; ring
    have hmem : (ξ, (0 : ℝ)) ∈ rect a₁ := by
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hξ, le_div_iff₀ hps]; linarith [ht.1]
      · rw [hξ, div_le_iff₀ hps]; linarith [ht.2]
    have := hUinj hvU (hsubU ha₁.le le_rfl hmem).1 (by rw [chart_axis, e, h])
    exact .inl ⟨by rw [this], by rw [this]; exact e.symm⟩
  · set δ := ((F.z : ℤ) : ℝ) * (t - F.q) with hδ
    have hzz : ((F.z : ℤ) : ℝ) * ((F.z : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self F.z
    have e : F.q + ((F.z : ℤ) : ℝ) * δ = t := by rw [hδ, ← mul_assoc, hzz]; ring
    have hmem : ((0 : ℝ), δ) ∈ rect a₁ := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases Int.units_eq_one_or F.z with h' | h' <;> simp [hδ, h'] <;>
        constructor <;> linarith [ht.1, ht.2]
    have := hUinj hvU (hsubU ha₁.le le_rfl hmem).1 (by rw [chart_left, e, h])
    exact .inr (.inl ⟨by rw [this], by rw [this]; exact e.symm⟩)
  · set δ := ((F.σ : ℤ) : ℝ) * (t - F.r) with hδ
    have hzz : ((F.σ : ℤ) : ℝ) * ((F.σ : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self F.σ
    have e : F.r + ((F.σ : ℤ) : ℝ) * δ = t := by rw [hδ, ← mul_assoc, hzz]; ring
    have hmem : ((1 : ℝ), δ) ∈ rect a₁ := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases Int.units_eq_one_or F.σ with h' | h' <;> simp [hδ, h'] <;>
        constructor <;> linarith [ht.1, ht.2]
    have := hUinj hvU (hsubU ha₁.le le_rfl hmem).1 (by rw [chart_right, e, h])
    exact .inr (.inr ⟨by rw [this], by rw [this]; exact e.symm⟩)

end FingerSite

end GaussWord
