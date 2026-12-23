/-
A model arc and the model crosscap put into a box at the edge of a spanning surface.
-/
import Canon.Lemmas.GordonLitherland.CrosscapBox
import Canon.Lemmas.GordonLitherland.CrosscapCurve
import Canon.Lemmas.GordonLitherland.CrosscapSheet
import Canon.Lemmas.Knot.ArcReplace
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SurfaceLocal

/-!
# The crosscap in a box

An arc of the model replaces the short arc of the component in a box, and a smooth family of
model arcs gives an isotopy.  So the link with the kink is isotopic to the link; and the surface
with the model crosscap in the box is a smooth surface with this link as edge.

## Main definitions

* `Knot.GordonLitherland.EdgeBox.arcLink`, `Knot.GordonLitherland.EdgeBox.surface`.

## Main results

* `Knot.GordonLitherland.EdgeBox.isotopicB_arcLink_kink`,
  `Knot.GordonLitherland.EdgeBox.carrier_arcLink`.
* `Knot.GordonLitherland.EdgeBox.isSurfaceAt_surface`,
  `Knot.GordonLitherland.EdgeBox.isSurfaceWithEdgeAt_surface`.
-/

open Set Metric Filter Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

/-- The parameters of the line up to nineteen lie in the ball of radius twenty. -/
theorem line_mem_ball {s : ℝ} (hs : |s| ≤ 19) : vec 0 (-2) s ∈ ball (0 : E3) 20 := by
  rw [mem_ball_zero_iff]
  have hn : ‖vec 0 (-2) s‖ ^ 2 = 4 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
    ring
  nlinarith [norm_nonneg (vec 0 (-2) s), abs_le.1 hs]

/-- A point of the line in the ball has its parameter less than twenty. -/
theorem abs_lt_of_line_mem_ball {s : ℝ} (hs : vec 0 (-2) s ∈ ball (0 : E3) 20) : |s| < 20 := by
  rw [mem_ball_zero_iff] at hs
  have hn : ‖vec 0 (-2) s‖ ^ 2 = 4 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
    ring
  rw [abs_lt]
  constructor <;> nlinarith [norm_nonneg (vec 0 (-2) s)]

/-- A model arc stays in the ball of radius twenty for parameters up to nineteen. -/
theorem Crosscap.IsModelArc.mem_ball {γ : ℝ → E3} (hγ : IsModelArc γ) {s : ℝ} (hs : |s| ≤ 19) :
    γ s ∈ ball (0 : E3) 20 := by
  rcases le_or_gt |s| 8 with h | h
  · exact mem_ball_zero_iff.2 ((hγ.norm_lt s h).trans (by norm_num))
  · rw [hγ.eq_line s h.le]
    exact line_mem_ball hs

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}

namespace EdgeBox

variable (B : EdgeBox L F j)

/-- The chart is injective, so its extension is injective on the ball. -/
theorem injOn_map : InjOn B.map (ball 0 20) := fun p hp q hq h =>
  B.chart.injOn (B.source_eq ▸ hp) (B.source_eq ▸ hq) (by rw [B.eqOn p hp, B.eqOn q hq, h])

/-- The image of the ball is the range of the chart. -/
theorem image_ball : B.map '' ball 0 20 = B.chart.target := by
  rw [← B.chart.image_source_eq_target, B.source_eq]
  exact image_congr fun p hp => (B.eqOn p hp).symm

/-- The images of open subsets of the ball are open. -/
theorem isOpen_image {S : Set E3} (hS : IsOpen S) (hsub : S ⊆ ball 0 20) :
    IsOpen (B.map '' S) := by
  rw [show B.map '' S = B.chart '' S from image_congr fun p hp => (B.eqOn p (hsub hp)).symm]
  exact B.chart.isOpen_image_of_subset_source hS (B.source_eq ▸ hsub)

/-- The extension is regular on the ball. -/
theorem injective_fderiv_map {p : E3} (hp : p ∈ ball (0 : E3) 20) :
    Function.Injective (fderiv ℝ B.map p) := by
  have hg := B.mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
  have hs : ContDiffOn ℝ ∞ B.chart.symm B.chart.target := by
    simpa [contDiffPregroupoid] using hg.2
  have ht : B.map p ∈ B.chart.target := B.image_ball ▸ mem_image_of_mem _ hp
  have hd : HasFDerivAt (fun x => B.chart.symm (B.map x))
      ((fderiv ℝ B.chart.symm (B.map p)).comp (fderiv ℝ B.map p)) p :=
    ((hs.differentiableOn (by simp)).differentiableAt
      (B.chart.open_target.mem_nhds ht)).hasFDerivAt.comp p
      (B.contDiff_map.differentiable (by simp) p).hasFDerivAt
  have hid : HasFDerivAt (fun x => B.chart.symm (B.map x)) (ContinuousLinearMap.id ℝ E3) p := by
    refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hp] with x hx
    rw [← B.eqOn x hx, B.chart.left_inv (B.source_eq ▸ hx), id]
  intro a b h
  have e := hd.unique hid
  rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) a, ← ContinuousLinearMap.id_apply (R₁ := ℝ) b,
    ← e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

/-- A point of the component near the box parameter is on the line. -/
theorem apply_line_add (s : ℝ) (k : ℤ) (hs : vec 0 (-2) s ∈ ball (0 : E3) 20) :
    L j (B.scale * s + k * (2 * Real.pi)) = B.map (vec 0 (-2) s) := by
  rw [(L.periodic j).int_mul k (B.scale * s), B.apply_line s hs]

/-- A parameter in the box is far from the ends of the period. -/
theorem abs_mul_lt {s : ℝ} (hs : |s| < 20) : |B.scale * s| < Real.pi := by
  rw [abs_mul, abs_of_pos B.scale_pos]
  nlinarith [B.scale_lt, B.scale_pos, abs_nonneg s]

/-- The only points of the link in the box are those of the line. -/
theorem eq_of_apply_eq_map {i : Fin n} {t : ℝ} {p : E3} (hp : p ∈ ball (0 : E3) 20)
    (h : L i t = B.map p) :
    i = j ∧ p = vec 0 (-2) (p 2) ∧ ∃ k : ℤ, t = B.scale * p 2 + k * (2 * Real.pi) := by
  obtain ⟨h0, h1⟩ := (B.mem_carrier_iff p hp).1 (h ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
  have hpl : p = vec 0 (-2) (p 2) := eq_vec_iff.2 ⟨h0, h1, rfl⟩
  obtain ⟨hi, k, hk⟩ := L.injective
    (h.trans ((congrArg B.map hpl).trans (B.apply_line _ (hpl ▸ hp)).symm))
  exact ⟨hi, hpl, k, by linarith⟩

/-- The reduced parameter of a time. -/
private def offset (t : ℝ) : ℝ := toIcoMod Real.two_pi_pos (-Real.pi) t

/-- The reduced parameter differs from the time by periods. -/
private theorem exists_offset (t : ℝ) : ∃ k : ℤ, t = offset t + k * (2 * Real.pi) :=
  ⟨toIcoDiv Real.two_pi_pos (-Real.pi) t, by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) t
    rw [zsmul_eq_mul] at this
    exact this.symm⟩

/-- The reduced parameter of a time in the window. -/
private theorem offset_eq {u : ℝ} (hu : |u| < Real.pi) (k : ℤ) :
    offset (u + k * (2 * Real.pi)) = u := by
  obtain ⟨m, hm⟩ := exists_offset (u + k * (2 * Real.pi))
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (u + k * (2 * Real.pi))
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  have hk : m - k = 0 := by
    have h1 : ((-1 : ℤ) : ℝ) < ((m - k : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hmem.1, hmem.2, show offset (u + k * (2 * Real.pi)) =
        toIcoMod Real.two_pi_pos (-Real.pi) (u + k * (2 * Real.pi)) from rfl]
    have h2 : ((m - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hmem.1, hmem.2, show offset (u + k * (2 * Real.pi)) =
        toIcoMod Real.two_pi_pos (-Real.pi) (u + k * (2 * Real.pi)) from rfl]
    have h1' : (-1 : ℤ) < m - k := by exact_mod_cast h1
    have h2' : m - k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [sub_eq_zero] at hk
  subst hk
  linarith

open scoped Classical in
/-- The component with the arc in place of the line. -/
def arcCurve (γ : ℝ → E3) (i : Fin n) (t : ℝ) : E3 :=
  if i = j ∧ |offset t| ≤ 9 * B.scale then B.map (γ (offset t / B.scale)) else L i t

variable {γ : ℝ → E3}

/-- In the box the new component is the arc. -/
theorem arcCurve_eq_map (hγ : IsModelArc γ) {s : ℝ} (k : ℤ)
    (hs : vec 0 (-2) s ∈ ball (0 : E3) 20) :
    B.arcCurve γ j (B.scale * s + k * (2 * Real.pi)) = B.map (γ s) := by
  rw [arcCurve, offset_eq (B.abs_mul_lt (abs_lt_of_line_mem_ball hs))]
  split_ifs with h
  · rw [mul_div_cancel_left₀ s B.scale_pos.ne']
  · rw [B.apply_line_add s k hs, hγ.eq_line s]
    by_contra h8
    push Not at h8
    refine h ⟨rfl, ?_⟩
    rw [abs_mul, abs_of_pos B.scale_pos]
    nlinarith [B.scale_pos]

/-- Outside the box the link is unchanged. -/
theorem arcCurve_eq_self (hγ : IsModelArc γ) {i : Fin n} {t : ℝ}
    (h : i = j → ∀ k : ℤ, 8 * B.scale ≤ |t + k * (2 * Real.pi)|) :
    B.arcCurve γ i t = L i t := by
  rw [arcCurve]
  split_ifs with hc
  · obtain ⟨rfl, hu⟩ := hc
    obtain ⟨k, hk⟩ := exists_offset t
    have h8 := h rfl (-k)
    rw [show t + ((-k : ℤ) : ℝ) * (2 * Real.pi) = offset t by push_cast; linarith] at h8
    have hle : |offset t / B.scale| ≤ 9 ∧ 8 ≤ |offset t / B.scale| := by
      rw [abs_div, abs_of_pos B.scale_pos, div_le_iff₀ B.scale_pos, le_div_iff₀ B.scale_pos]
      exact ⟨hu, h8⟩
    rw [hγ.eq_line _ hle.2, ← B.apply_line_add _ k (line_mem_ball (by linarith [hle.1])),
      mul_div_cancel₀ _ B.scale_pos.ne', ← hk]
  · rfl

/-- Every time is in the box or stays outside it nearby. -/
theorem box_cases (i : Fin n) (t : ℝ) :
    (i = j ∧ ∃ (s : ℝ) (k : ℤ), |s| ≤ 8 ∧ t = B.scale * s + k * (2 * Real.pi)) ∨
      (i = j → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc (-(8 * B.scale)) (8 * B.scale)) := by
  by_cases h : i = j ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc (-(8 * B.scale)) (8 * B.scale)
  · obtain ⟨hi, k, hk⟩ := h
    refine Or.inl ⟨hi, (t + k * (2 * Real.pi)) / B.scale, -k, ?_, ?_⟩
    · rw [abs_div, abs_of_pos B.scale_pos, div_le_iff₀ B.scale_pos]
      exact abs_le.2 hk
    · rw [mul_div_cancel₀ _ B.scale_pos.ne']
      push_cast
      ring
  · exact Or.inr fun hi k hk => h ⟨hi, k, hk⟩

/-- Outside the window the bound holds. -/
theorem le_abs_of_notMem {i : Fin n} {t : ℝ}
    (h : i = j → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc (-(8 * B.scale)) (8 * B.scale)) :
    i = j → ∀ k : ℤ, 8 * B.scale ≤ |t + k * (2 * Real.pi)| := fun hi k => by
  by_contra h'
  push Not at h'
  exact h hi k ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2.le⟩

/-- Near a time the new component is the arc or the old one. -/
theorem eventually_arcCurve_eq (i : Fin n) (t : ℝ) :
    (i = j ∧ ∃ (s : ℝ) (k : ℤ), |s| ≤ 8 ∧ t = B.scale * s + k * (2 * Real.pi) ∧
      ∀ᶠ t' in 𝓝 t, ∀ γ : ℝ → E3, IsModelArc γ →
        B.arcCurve γ i t' = B.map (γ ((t' - k * (2 * Real.pi)) / B.scale))) ∨
      ((i = j → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc (-(8 * B.scale)) (8 * B.scale)) ∧
        ∀ᶠ t' in 𝓝 t, ∀ γ : ℝ → E3, IsModelArc γ → B.arcCurve γ i t' = L i t') := by
  rcases B.box_cases i t with ⟨rfl, s, k, hs, ht⟩ | h
  · refine Or.inl ⟨rfl, s, k, hs, ht, ?_⟩
    have hc : Continuous fun t' : ℝ => |(t' - k * (2 * Real.pi)) / B.scale| := by fun_prop
    have h9 : |(t - k * (2 * Real.pi)) / B.scale| < 9 := by
      rw [ht, add_sub_cancel_right, mul_div_cancel_left₀ s B.scale_pos.ne']
      linarith
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds h9)] with t' ht' γ hγ
    have := B.arcCurve_eq_map hγ k (line_mem_ball (s := (t' - k * (2 * Real.pi)) / B.scale)
      (by linarith))
    rwa [mul_div_cancel₀ _ B.scale_pos.ne', sub_add_cancel] at this
  · refine Or.inr ⟨h, ?_⟩
    by_cases hi : i = j
    · filter_upwards [(Link.isOpen_setOf_forall_int_notMem_Icc _ _).mem_nhds (h hi)]
        with t' ht' γ hγ
      exact B.arcCurve_eq_self hγ (B.le_abs_of_notMem fun _ => ht')
    · exact Eventually.of_forall fun t' γ hγ => B.arcCurve_eq_self hγ fun h' => absurd h' hi

/-- The component with the arc is smooth, jointly in a parameter of the arc. -/
theorem contDiff_arcCurve {γ : ℝ → ℝ → E3} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (harc : ∀ u, IsModelArc (γ u)) (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => B.arcCurve (γ p.1) i p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases B.eventually_arcCurve_eq i p.2 with ⟨-, s, k, -, -, h⟩ | ⟨-, h⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      ((continuous_snd.tendsto p).eventually (h.mono fun t' ht' u => ht' (γ u) (harc u))
        |>.mono fun q hq => hq q.1)
    exact (B.contDiff_map.comp (hγ.comp (contDiff_fst.prodMk
      ((contDiff_snd.sub contDiff_const).div_const _)))).contDiffAt
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      ((continuous_snd.tendsto p).eventually (h.mono fun t' ht' u => ht' (γ u) (harc u))
        |>.mono fun q hq => hq q.1)
    exact ((L.contDiff i).comp contDiff_snd).contDiffAt

/-- The component with the arc has no stationary point. -/
theorem deriv_arcCurve_ne_zero (hγ : IsModelArc γ) (i : Fin n) (t : ℝ) :
    deriv (B.arcCurve γ i) t ≠ 0 := by
  rcases B.eventually_arcCurve_eq i t with ⟨-, s, k, hs, ht, h⟩ | ⟨-, h⟩
  · have hev : B.arcCurve γ i =ᶠ[𝓝 t]
        fun t' => B.map (γ ((t' - k * (2 * Real.pi)) / B.scale)) := h.mono fun t' ht' => ht' γ hγ
    rw [hev.deriv_eq]
    have hst : (t - k * (2 * Real.pi)) / B.scale = s := by
      rw [ht, add_sub_cancel_right, mul_div_cancel_left₀ s B.scale_pos.ne']
    have h1 : HasDerivAt (fun t' => γ ((t' - k * (2 * Real.pi)) / B.scale))
        ((1 / B.scale) • deriv γ s) t := by
      have hd : HasDerivAt γ (deriv γ s) ((t - k * (2 * Real.pi)) / B.scale) := by
        rw [hst]; exact (hγ.contDiff.differentiable (by simp) s).hasDerivAt
      exact hd.scomp t (((hasDerivAt_id t).sub_const _).div_const _)
    have h2 := (B.contDiff_map.differentiable (by simp)
      (γ ((t - k * (2 * Real.pi)) / B.scale))).hasFDerivAt.comp_hasDerivAt t h1
    simp only [Function.comp_def] at h2
    rw [h2.deriv, hst]
    intro hzero
    have := B.injective_fderiv_map (hγ.mem_ball (by linarith)) (hzero.trans (map_zero _).symm)
    rcases smul_eq_zero.1 this with h' | h'
    · exact one_div_ne_zero B.scale_pos.ne' h'
    · exact hγ.deriv_ne_zero s h'
  · have hev : B.arcCurve γ i =ᶠ[𝓝 t] L i := h.mono fun t' ht' => ht' γ hγ
    rw [hev.deriv_eq]
    exact L.deriv_ne_zero i t

/-- The new components have no double point. -/
theorem injective_arcCurve (hγ : IsModelArc γ) {i i' : Fin n} {t t' : ℝ}
    (h : B.arcCurve γ i t = B.arcCurve γ i' t') :
    i = i' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have mixed : ∀ (i : Fin n) (s t : ℝ), |s| ≤ 8 →
      (i = j → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc (-(8 * B.scale)) (8 * B.scale)) →
      B.map (γ s) ≠ L i t := by
    intro i s t hs hout he
    obtain ⟨hi, hline, k, hk⟩ := B.eq_of_apply_eq_map (hγ.mem_ball (by linarith)) he.symm
    have hq : 8 < |γ s 2| := by
      by_contra hq
      push Not at hq
      refine hout hi (-k) (abs_le.1 ?_)
      rw [hk, show B.scale * γ s 2 + k * (2 * Real.pi) + ((-k : ℤ) : ℝ) * (2 * Real.pi) =
        B.scale * γ s 2 by push_cast; ring, abs_mul, abs_of_pos B.scale_pos]
      nlinarith [B.scale_pos]
    have := hγ.injective ((hγ.eq_line _ hq.le).trans hline.symm)
    rw [this] at hq
    linarith
  have hin : ∀ (s : ℝ) (k : ℤ), |s| ≤ 8 →
      B.arcCurve γ j (B.scale * s + k * (2 * Real.pi)) = B.map (γ s) := fun s k hs =>
    B.arcCurve_eq_map hγ k (line_mem_ball (by linarith))
  rcases B.box_cases i t with ⟨rfl, s, k, hs, rfl⟩ | hout <;>
    rcases B.box_cases i' t' with ⟨rfl, s', k', hs', rfl⟩ | hout'
  · rw [hin s k hs, hin s' k' hs'] at h
    have := hγ.injective (B.injOn_map (hγ.mem_ball (by linarith)) (hγ.mem_ball (by linarith)) h)
    exact ⟨rfl, k - k', by rw [this]; push_cast; ring⟩
  · rw [hin s k hs, B.arcCurve_eq_self hγ (B.le_abs_of_notMem hout')] at h
    exact absurd h (mixed i' s t' hs hout')
  · rw [hin s' k' hs', B.arcCurve_eq_self hγ (B.le_abs_of_notMem hout)] at h
    exact absurd h.symm (mixed i s' t hs' hout)
  · rw [B.arcCurve_eq_self hγ (B.le_abs_of_notMem hout),
      B.arcCurve_eq_self hγ (B.le_abs_of_notMem hout')] at h
    exact L.injective h

/-- The link with the arc in the box. -/
def arcLink (γ : ℝ → E3) (hγ : IsModelArc γ) : Link (𝓡 3) E3 n where
  toFun := B.arcCurve γ
  contMDiff' i := contMDiff_iff_contDiff.2 ((B.contDiff_arcCurve (γ := fun _ => γ)
    (hγ.contDiff.comp contDiff_snd) (fun _ => hγ) i).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id) :
        ContDiff ℝ ∞ fun t : ℝ => B.arcCurve γ i t)
  periodic' i t := by
    have h : offset (t + 2 * Real.pi) = offset t := toIcoMod_add_right _ _ _
    simp only [arcCurve, h, L.periodic i t]
  mfderiv_ne_zero' i t := by
    rw [mfderiv_eq_fderiv]
    intro hz
    apply B.deriv_arcCurve_ne_zero hγ i t
    rw [← fderiv_apply_one_eq_deriv]
    exact (congrArg (fun f : ℝ →L[ℝ] E3 => f 1) hz).trans rfl
  injective' _ _ _ _ h := B.injective_arcCurve hγ h

/-- The arcs of a smooth family give isotopic links. -/
theorem isotopicB_arcLink {γ : ℝ → ℝ → E3} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (harc : ∀ u ∈ Icc (0 : ℝ) 1, IsModelArc (γ u)) :
    (B.arcLink (γ 0) (harc 0 (left_mem_Icc.2 zero_le_one))).IsotopicB
      (B.arcLink (γ 1) (harc 1 (right_mem_Icc.2 zero_le_one))) := by
  have harc' : ∀ u, IsModelArc (γ (Real.smoothTransition u)) := fun u =>
    harc _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => B.arcLink _ (harc' u), fun i => ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    exact B.contDiff_arcCurve (γ := fun u => γ (Real.smoothTransition u))
      (hγ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) harc' i
  · refine Link.ext fun i t => ?_
    show B.arcCurve _ i t = B.arcCurve _ i t
    rw [Real.smoothTransition.zero]
  · refine Link.ext fun i t => ?_
    show B.arcCurve _ i t = B.arcCurve _ i t
    rw [Real.smoothTransition.one]

/-- **The kinked link is isotopic to the link.** -/
theorem isotopicB_arcLink_kink : L.IsotopicB (B.arcLink kink isModelArc_kink) := by
  obtain ⟨c1, c2, c3⟩ := contDiff_kink_stages
  obtain ⟨s1, s2, s3, s4⟩ := kink_stages
  have congr' : ∀ {a b : ℝ → E3} (ha : IsModelArc a) (hb : IsModelArc b), a = b →
      (B.arcLink a ha).IsotopicB (B.arcLink b hb) := by
    rintro a b ha hb rfl
    exact Link.IsotopicB.refl _
  have h1 := B.isotopicB_arcLink (γ := raiseKink) c1 fun u hu => isModelArc_raiseKink hu
  have h2 := B.isotopicB_arcLink (γ := flattenKink) c2 fun u hu => isModelArc_flattenKink hu
  have h3 := B.isotopicB_arcLink (γ := dropKink) c3 fun u hu => isModelArc_dropKink hu
  have h0 : B.arcLink (dropKink 1) (isModelArc_dropKink (right_mem_Icc.2 zero_le_one)) = L := by
    refine Link.ext fun i t => ?_
    show B.arcCurve (dropKink 1) i t = L i t
    rw [s4, arcCurve]
    split_ifs with h
    · obtain ⟨rfl, hu⟩ := h
      obtain ⟨k, hk⟩ := exists_offset t
      have h19 : |offset t / B.scale| ≤ 19 := by
        rw [abs_div, abs_of_pos B.scale_pos, div_le_iff₀ B.scale_pos]
        linarith [B.scale_pos]
      rw [← B.apply_line_add _ k (line_mem_ball h19), mul_div_cancel₀ _ B.scale_pos.ne', ← hk]
    · rfl
  have a1 := congr' isModelArc_kink (isModelArc_raiseKink (left_mem_Icc.2 zero_le_one)) s1.symm
  have a2 := congr' (isModelArc_raiseKink (right_mem_Icc.2 zero_le_one))
    (isModelArc_flattenKink (left_mem_Icc.2 zero_le_one)) s2
  have a3 := congr' (isModelArc_flattenKink (right_mem_Icc.2 zero_le_one))
    (isModelArc_dropKink (left_mem_Icc.2 zero_le_one)) s3
  have hall := (((((a1.trans h1).trans a2).trans h2).trans a3).trans h3).symm
  rwa [h0] at hall

/-- The surface with the crosscap in the box. -/
def surface (B : EdgeBox L F j) : Set E3 :=
  B.map '' (ball 0 20 ∩ Crosscap.surface) ∪ (F \ B.chart.target)

/-- A point of the box is on the new surface exactly if it is on the model surface. -/
theorem map_mem_surface_iff {p : E3} (hp : p ∈ ball (0 : E3) 20) :
    B.map p ∈ B.surface ↔ p ∈ Crosscap.surface := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨p, ⟨hp, h⟩, rfl⟩⟩
  rcases h with ⟨q, ⟨hq, hq'⟩, e⟩ | ⟨-, h⟩
  · rwa [← B.injOn_map hq hp e]
  · exact absurd (B.image_ball ▸ mem_image_of_mem _ hp) h

/-- Outside a smaller ball of the box the new surface is the old one. -/
theorem surface_diff_eq : B.surface \ B.map '' closedBall 0 4 = F \ B.map '' closedBall 0 4 := by
  ext x
  simp only [Set.mem_sdiff, and_congr_left_iff]
  intro hx
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    have h4 : 4 ≤ ‖p‖ := by
      by_contra h
      exact hx ⟨p, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
    rw [B.map_mem_surface_iff hp, B.mem_iff p hp, mem_surface_iff_of_le h4]
  · refine ⟨fun h => h.elim (fun ⟨q, hq, e⟩ => ?_) fun h => h.1, fun h => Or.inr ⟨h, ht⟩⟩
    exact absurd (B.image_ball ▸ e ▸ mem_image_of_mem _ hq.1) ht

/-- **The carrier of the kinked link.** -/
theorem carrier_arcLink :
    (B.arcLink kink isModelArc_kink).carrier =
      B.map '' (ball 0 20 ∩ edge) ∪ (L.carrier \ B.chart.target) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    show B.arcCurve kink i t ∈ _
    rcases B.box_cases i t with ⟨rfl, s, k, hs, rfl⟩ | hout
    · rw [B.arcCurve_eq_map isModelArc_kink k (line_mem_ball (by linarith))]
      exact Or.inl ⟨_, ⟨isModelArc_kink.mem_ball (by linarith), range_kink ▸ mem_range_self s⟩, rfl⟩
    · rw [B.arcCurve_eq_self isModelArc_kink (B.le_abs_of_notMem hout)]
      by_cases ht : L i t ∈ B.chart.target
      · obtain ⟨p, hp, hpe⟩ := B.image_ball.symm ▸ ht
        obtain ⟨hi, hline, k, hk⟩ := B.eq_of_apply_eq_map hp hpe.symm
        have hq : 8 < |p 2| := by
          by_contra hq
          push Not at hq
          refine hout hi (-k) (abs_le.1 ?_)
          rw [hk, show B.scale * p 2 + k * (2 * Real.pi) + ((-k : ℤ) : ℝ) * (2 * Real.pi) =
            B.scale * p 2 by push_cast; ring, abs_mul, abs_of_pos B.scale_pos]
          nlinarith [B.scale_pos]
        refine Or.inl ⟨p, ⟨hp, ?_⟩, hpe⟩
        rw [hline, ← kink_eq_line (by linarith : 1 / 4 ≤ |p 2|)]
        exact range_kink ▸ mem_range_self _
      · exact Or.inr ⟨mem_iUnion.2 ⟨i, t, rfl⟩, ht⟩
  · rintro x (⟨p, ⟨hp, hpe⟩, rfl⟩ | ⟨hx, ht⟩)
    · obtain ⟨s, rfl⟩ := range_kink.symm ▸ hpe
      have hs : vec 0 (-2) s ∈ ball (0 : E3) 20 := by
        rcases le_or_gt (1 / 4) |s| with h | h
        · rwa [← kink_eq_line h]
        · exact line_mem_ball (by linarith)
      refine mem_iUnion.2 ⟨j, B.scale * s + ((0 : ℤ) : ℝ) * (2 * Real.pi), ?_⟩
      show B.arcCurve kink j _ = _
      exact B.arcCurve_eq_map isModelArc_kink 0 hs
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨i, t, ?_⟩
      show B.arcCurve kink i t = _
      refine B.arcCurve_eq_self isModelArc_kink fun hi k => ?_
      by_contra h
      push Not at h
      subst hi
      refine ht (B.image_ball ▸ ⟨vec 0 (-2) ((t + k * (2 * Real.pi)) / B.scale), ?_, ?_⟩)
      · refine line_mem_ball ?_
        rw [abs_div, abs_of_pos B.scale_pos, div_le_iff₀ B.scale_pos]
        linarith [B.scale_pos]
      · rw [← B.apply_line_add _ (-k), mul_div_cancel₀ _ B.scale_pos.ne']
        · congr 1; push_cast; ring
        · refine line_mem_ball ?_
          rw [abs_div, abs_of_pos B.scale_pos, div_le_iff₀ B.scale_pos]
          linarith [B.scale_pos]

/-- A set defined in the box and outside it is, in the box, the image of its model. -/
theorem inter_target_eq {S T : Set E3} :
    B.chart '' (B.chart.source ∩ S) ∩ B.chart.target =
      (B.map '' (ball 0 20 ∩ S) ∪ (T \ B.chart.target)) ∩ B.chart.target := by
  rw [union_inter_distrib_right, sdiff_inter_self, union_empty, B.source_eq]
  congr 1
  exact image_congr fun p hp => B.eqOn p hp.1

/-- A point in the smaller box is in the box. -/
theorem image_closedBall_subset {r : ℝ} (hr : r < 20) : B.map '' closedBall 0 r ⊆ B.chart.target :=
  B.image_ball ▸ image_mono (closedBall_subset_ball hr)

/-- The new surface is compact. -/
theorem isCompact_surface (hF : L.IsSpanningSurface F) : IsCompact B.surface := by
  have hK : IsCompact (B.map '' (closedBall 0 5 ∩ Crosscap.surface)) := by
    refine ((isCompact_closedBall 0 5).inter_right ?_).image B.contDiff_map.continuous
    rw [surface_eq_union]
    have hc : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i => PiLp.continuous_apply 2 _ i
    exact isCompact_nearPart.isClosed.union ((isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_le continuous_const (hc 1)).inter
        (isClosed_le continuous_const ((hc 1).add (hc 2).abs))))
  have he : B.surface = B.map '' (closedBall 0 5 ∩ Crosscap.surface) ∪
      (F \ B.map '' ball 0 5) := by
    ext x
    by_cases hx : x ∈ B.map '' ball 0 5
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp20 : p ∈ ball (0 : E3) 20 := ball_subset_ball (by norm_num) hp
      rw [B.map_mem_surface_iff hp20]
      exact ⟨fun h => Or.inl ⟨p, ⟨ball_subset_closedBall hp, h⟩, rfl⟩, fun h => h.elim
        (fun ⟨q, ⟨hq, hq'⟩, e⟩ =>
          B.injOn_map (closedBall_subset_ball (by norm_num) hq) hp20 e ▸ hq')
        fun h => absurd ⟨p, hp, rfl⟩ h.2⟩
    · have h4 : x ∉ B.map '' closedBall 0 4 := fun h =>
        hx (image_mono (closedBall_subset_ball (by norm_num)) h)
      have := Set.ext_iff.1 B.surface_diff_eq x
      simp only [Set.mem_sdiff, h4, not_false_eq_true, and_true] at this
      rw [this]
      refine ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun h' => ?_) fun h => h.1⟩
      obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := h'
      exact this.1 ((B.map_mem_surface_iff (closedBall_subset_ball (by norm_num) hq)).2 hq')
  rw [he]
  exact hK.union (hF.1.diff (B.isOpen_image isOpen_ball (ball_subset_ball (by norm_num))))

/-- Outside the smaller box the new edge is the old one. -/
theorem carrier_arcLink_diff_eq :
    (B.arcLink kink isModelArc_kink).carrier \ B.map '' closedBall 0 4 =
      L.carrier \ B.map '' closedBall 0 4 := by
  ext x
  simp only [Set.mem_sdiff, and_congr_left_iff]
  intro hx
  rw [B.carrier_arcLink]
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    have h4 : 4 ≤ ‖p‖ := by
      by_contra h
      exact hx ⟨p, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
    rw [B.mem_carrier_iff p hp, ← mem_edge_iff_of_le h4]
    exact ⟨fun h => h.elim (fun ⟨q, ⟨hq, hq'⟩, e⟩ => B.injOn_map hq hp e ▸ hq')
      fun h => absurd (B.image_ball ▸ mem_image_of_mem _ hp) h.2, fun h => Or.inl ⟨p, ⟨hp, h⟩, rfl⟩⟩
  · refine ⟨fun h => h.elim (fun ⟨q, hq, e⟩ => ?_) fun h => h.1, fun h => Or.inr ⟨h, ht⟩⟩
    exact absurd (B.image_ball ▸ e ▸ mem_image_of_mem _ hq.1) ht

/-- The new surface is smooth off the new link. -/
theorem isSurfaceAt_surface (hF : L.IsSpanningSurface F) :
    ∀ x ∈ B.surface \ (B.arcLink kink isModelArc_kink).carrier, IsSurfaceAt B.surface x := by
  rintro x ⟨hx, hxC⟩
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    have hps := (B.map_mem_surface_iff hp).1 hx
    have hpe : p ∉ edge := fun h => hxC (B.carrier_arcLink.symm ▸ Or.inl ⟨p, ⟨hp, h⟩, rfl⟩)
    have h := (Crosscap.isSurfaceAt_surface ⟨hps, hpe⟩).image_of_mem_groupoid B.mem_groupoid
      (B.source_eq ▸ hp)
    rw [B.eqOn p hp] at h
    exact h.of_inter_eq B.chart.open_target ht B.inter_target_eq
  · have h4 : x ∉ B.map '' closedBall 0 4 := fun h =>
      ht (B.image_closedBall_subset (by norm_num) h)
    have hcl : IsClosed (B.map '' closedBall 0 4) :=
      ((isCompact_closedBall 0 4).image B.contDiff_map.continuous).isClosed
    refine (hF.2.2.1 x ⟨((Set.ext_iff.1 B.surface_diff_eq x).1 ⟨hx, h4⟩).1, fun hc =>
      hxC ((Set.ext_iff.1 B.carrier_arcLink_diff_eq x).2 ⟨hc, h4⟩).1⟩).of_inter_eq
        hcl.isOpen_compl h4 ?_
    rw [← sdiff_eq, ← sdiff_eq]
    exact B.surface_diff_eq.symm

/-- The new surface has the new link as its edge. -/
theorem isSurfaceWithEdgeAt_surface (hF : L.IsSpanningSurface F) :
    ∀ x ∈ (B.arcLink kink isModelArc_kink).carrier,
      IsSurfaceWithEdgeAt B.surface (B.arcLink kink isModelArc_kink).carrier x := by
  intro x hx
  by_cases ht : x ∈ B.chart.target
  · obtain ⟨p, hp, rfl⟩ := B.image_ball.symm ▸ ht
    have hpe : p ∈ edge := by
      rcases B.carrier_arcLink ▸ hx with ⟨q, ⟨hq, hq'⟩, e⟩ | ⟨-, h⟩
      · rwa [← B.injOn_map hq hp e]
      · exact absurd ht h
    have h := (Crosscap.isSurfaceWithEdgeAt_surface hpe).image_of_mem_groupoid B.mem_groupoid
      (B.source_eq ▸ hp)
    rw [B.eqOn p hp] at h
    refine h.of_inter_eq B.chart.open_target ht B.inter_target_eq ?_
    rw [B.carrier_arcLink]
    exact B.inter_target_eq
  · have h4 : x ∉ B.map '' closedBall 0 4 := fun h =>
      ht (B.image_closedBall_subset (by norm_num) h)
    have hcl : IsClosed (B.map '' closedBall 0 4) :=
      ((isCompact_closedBall 0 4).image B.contDiff_map.continuous).isClosed
    refine (hF.2.2.2 x ((Set.ext_iff.1 B.carrier_arcLink_diff_eq x).1 ⟨hx, h4⟩).1).of_inter_eq
      hcl.isOpen_compl h4 ?_ ?_
    · rw [← sdiff_eq, ← sdiff_eq]
      exact B.surface_diff_eq.symm
    · rw [← sdiff_eq, ← sdiff_eq]
      exact B.carrier_arcLink_diff_eq.symm

end EdgeBox

end Knot.GordonLitherland
