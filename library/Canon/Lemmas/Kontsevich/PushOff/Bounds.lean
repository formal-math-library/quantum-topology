/-
Bounds of the forms of the chords from a Morse string link to its push-off.
-/
import Canon.Lemmas.Kontsevich.PushOff.Points
import Canon.Lemmas.Kontsevich.PushOff.Speed
import Canon.Lemmas.Kontsevich.PushOff.Tube
import Canon.Lemmas.Kontsevich.PushOff.Majorant

/-!
# Bounds of the forms of the chords to the push-off

Let the string picture `M` present a framed Morse string link with a horizontal framing. The
derivatives of the positions and of the framing vectors with respect to the height are bounded by
the weights of the edges. The distance of two points of the string link and its push-off at one
height is at least a constant times the distance of the points before the push, and at least a
constant times the amount of the push. So the forms of the chords to the push-off are bounded.

## Main results

* `Kontsevich.PushOff.exists_deriv_le`: the bound of the derivatives.
* `Kontsevich.PushOff.exists_le_norm_sub`: the bound of the distance.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set stringLinkIntegral Invariance Filter Topology
open scoped ContDiff

variable {m : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {ε : ℝ}

/-- The inverse of the derivative of the height along a Morse string link is bounded by the weights
of the edges. -/
theorem exists_inv_deriv_le {T : TangleB m 0} (hP : M.PresentsBy T a b) (hT : T.IsMorse) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ e t, M.Alive e t →
      |deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t)|⁻¹ ≤ D * M.edgeWeight e t := by
  have hd : ∀ i, Differentiable ℝ (T.arcHeight i) := fun i =>
    (TangleB.contDiff_arcHeight T i).differentiable (by simp)
  have hd' : ∀ i, Differentiable ℝ (deriv (T.arcHeight i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (TangleB.contDiff_arcHeight T i)).2.differentiable (by simp)
  have hinj : ∀ e, ∀ x ∈ Ioo (a e) (b e),
      T.arcHeight (M.strand e) x ≠ T.arcHeight (M.strand e) (a e) ∧
        T.arcHeight (M.strand e) x ≠ T.arcHeight (M.strand e) (b e) := by
    intro e x hx
    have h := hP.alive_arcHeight hx
    rw [Picture.Alive, hP.lo e, hP.hi e] at h
    constructor <;> intro h'
    · rw [h'] at h
      rcases le_total (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) with h1 | h1
      · exact absurd h.1 (by simp [h1])
      · exact absurd h.2 (by simp [h1])
    · rw [h'] at h
      rcases le_total (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) with h1 | h1
      · exact absurd h.2 (by simp [h1])
      · exact absurd h.1 (by simp [h1])
  choose D hD0 hD using fun e => exists_inv_abs_deriv_le (hd (M.strand e)) (hd' (M.strand e))
    (hP.deriv_ne e) (fun x hx => hT.1 (M.strand e) x ⟨(hP.mem e).1.trans hx.1,
      hx.2.trans (hP.mem e).2.2⟩) (hinj e)
  refine ⟨∑ e, D e, Finset.sum_nonneg fun e _ => hD0 e, fun e t ht => ?_⟩
  have h1 := hD e _ (hP.edgeParam_mem ht)
  rw [hP.arcHeight_edgeParam ht] at h1
  have h2 : (√|t - T.arcHeight (M.strand e) (a e)|)⁻¹ + (√|t - T.arcHeight (M.strand e) (b e)|)⁻¹ =
      M.edgeWeight e t := by
    have h3 : M.lo e < t := ht.1
    have h4 : t < M.hi e := ht.2
    rw [Picture.edgeWeight]
    rw [hP.lo e] at h3 ⊢
    rw [hP.hi e] at h4 ⊢
    rcases le_total (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) with h | h
    · rw [min_eq_left h] at h3 ⊢
      rw [max_eq_right h] at h4 ⊢
      rw [abs_of_pos (sub_pos.2 h3), abs_of_neg (sub_neg.2 h4), neg_sub]
    · rw [min_eq_right h] at h3 ⊢
      rw [max_eq_left h] at h4 ⊢
      rw [abs_of_pos (sub_pos.2 h3), abs_of_neg (sub_neg.2 h4), neg_sub, add_comm]
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun e _ => hD0 e)
    (Finset.mem_univ e)) (add_nonneg (by positivity) (by positivity)))

/-- The derivatives of the positions and of the framing vectors with respect to the height are
bounded by the weights of the edges. -/
theorem exists_deriv_le (hP : M.PresentsBy F.toTangleB a b) (hT : F.toTangleB.IsMorse) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ e t, M.Alive e t → ‖deriv (M.pos e) t‖ ≤ D * M.edgeWeight e t ∧
      ‖deriv (edgeFrame F M a b e) t‖ ≤ D * M.edgeWeight e t := by
  obtain ⟨D, hD0, hD⟩ := exists_inv_deriv_le hP hT
  have hb : ∀ g : Fin m → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) →
      ∃ B : ℝ, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv (g i) s‖ ≤ B := by
    intro g hg
    choose B hB using fun i => isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      ((hg i).continuous_deriv (by simp)).continuousOn
    refine ⟨∑ i, |B i|, fun i s hs => ((hB i s hs).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨B, hB⟩ := hb (planar F.arc) fun i => TangleB.contDiff_planar F.toTangleB i
  obtain ⟨B', hB'⟩ := hb (planar F.arcFrame) fun i => contDiff_planar_arcFrame F i
  refine ⟨(|B| + |B'|) * D, by positivity, fun e t ht => ?_⟩
  have hw : 0 ≤ M.edgeWeight e t := add_nonneg (by positivity) (by positivity)
  have hs := hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ht)
  have key : ∀ z : ℂ, ∀ B₁, ‖z‖ ≤ B₁ → B₁ ≤ |B| + |B'| →
      ‖z / ((deriv (F.toTangleB.arcHeight (M.strand e)) (edgeParam M F.toTangleB a b e t) : ℝ) : ℂ)‖
        ≤ (|B| + |B'|) * D * M.edgeWeight e t := by
    intro z B₁ h1 h2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul (h1.trans h2) (hD e t ht) (by positivity) (by positivity)
  constructor
  · rw [← hP.slope_edgePoint ht]
    exact key _ B (hB _ _ hs) ((le_abs_self B).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [(hasDerivAt_edgeFrame hP ht).deriv]
    exact key _ B' (hB' _ _ hs) ((le_abs_self B').trans (le_add_of_nonneg_left (abs_nonneg _)))

/-- A string link and its push-off along a framing stay apart: the distance of a point from a pushed
point is at least a constant times the distance of the two points and the amount of the push. -/
theorem exists_le_norm_sub_pushed (F : FramedTangleB m 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∀ (i j : Fin m),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        c * (‖F.arc i s - F.arc j t‖ + |ε|) ≤ ‖F.arc i s - pushed F ε j t‖ := by
  have hK : IsCompact (univ ×ˢ Icc (0 : ℝ) 1 : Set (Fin m × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hcont : ∀ g : Fin m → ℝ → ℝ × ℝ × ℝ, (∀ i, Continuous (g i)) →
      Continuous fun x : Fin m × ℝ => g x.1 x.2 := fun g hg =>
    continuous_prod_of_discrete_left.2 hg
  have hloc : ∀ x ∈ (univ ×ˢ Icc (0 : ℝ) 1 : Set (Fin m × ℝ)), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ q : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ in 𝓝 ((x, x), 0),
        c * (‖F.arc q.1.1.1 q.1.1.2 - F.arc q.1.2.1 q.1.2.2‖ + |q.2|) ≤
          ‖F.arc q.1.1.1 q.1.1.2 - F.arc q.1.2.1 q.1.2.2 - q.2 • F.arcFrame q.1.2.1 q.1.2.2‖ := by
    rintro ⟨i, s⟩ ⟨-, hs⟩
    have hind : LinearIndependent ℝ ![deriv (F.arc i) s, F.arcFrame i s] :=
      (LinearIndependent.pair_iff' (F.arc_deriv_ne_zero i s hs)).2 fun r hr =>
        F.arcFrame_not_tangent i s hs r hr.symm
    obtain ⟨c, hc, hev⟩ := eventually_le_norm_sub_sub_smul
      ((F.arc_contDiff i).contDiffAt.hasStrictDerivAt (by simp))
      (F.arcFrame_contDiff i).continuous.continuousAt hind
    refine ⟨c, hc, ?_⟩
    have h1 : Tendsto (fun q : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ => ((q.1.1.2, q.1.2.2), q.2))
        (𝓝 (((i, s), (i, s)), 0)) (𝓝 ((s, s), 0)) :=
      (by fun_prop : Continuous fun q : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ =>
        ((q.1.1.2, q.1.2.2), q.2)).tendsto _
    have h2 : ∀ᶠ q : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ in 𝓝 (((i, s), (i, s)), 0),
        q.1.1.1 = i ∧ q.1.2.1 = i := by
      have h3 : IsOpen {q : ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ | q.1.1.1 = i ∧ q.1.2.1 = i} :=
        ((isOpen_discrete {i}).preimage (by fun_prop : Continuous fun q :
            ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ => q.1.1.1)).inter
          ((isOpen_discrete {i}).preimage (by fun_prop : Continuous fun q :
            ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ => q.1.2.1))
      exact h3.mem_nhds ⟨rfl, rfl⟩
    filter_upwards [h1.eventually hev, h2] with q hq hqi
    rw [hqi.1, hqi.2]
    exact hq
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := exists_forall_le_norm_sub_sub_smul hK
    (γ := fun x : Fin m × ℝ => F.arc x.1 x.2) (ν := fun x : Fin m × ℝ => F.arcFrame x.1 x.2)
    (hcont _ fun i => (F.arc_contDiff i).continuous).continuousOn
    (hcont _ fun i => (F.arcFrame_contDiff i).continuous).continuousOn
    (fun x hx y hy hxy => Prod.ext (F.arc_injective x.1 y.1 x.2 hx.2 y.2 hy.2 hxy).1
      (F.arc_injective x.1 y.1 x.2 hx.2 y.2 hy.2 hxy).2) hloc
  refine ⟨c, hc, ε₀, hε₀, fun ε hε i j s hs t ht => ?_⟩
  have := h ε hε (i, s) ⟨mem_univ _, hs⟩ (j, t) ⟨mem_univ _, ht⟩
  rwa [sub_sub] at this

/-- The distance at one height of the point of an edge from the pushed point of an edge. -/
theorem exists_le_norm_pos_sub (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∀ e f t, M.Alive e t → M.Alive f t →
      c * (‖M.pos e t - M.pos f t‖ + |ε|) ≤
        ‖M.pos e t - M.pos f t - ε * edgeFrame F M a b f t‖ := by
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := exists_le_norm_sub_pushed F
  refine ⟨c / 2, half_pos hc, ε₀, hε₀, fun ε hε e f t he hf => ?_⟩
  have hes := hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem he)
  have hfs := hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem hf)
  have h1 := h ε hε (M.strand e) (M.strand f) _ hes _ hfs
  have hcoord : ∀ p : ℝ × ℝ × ℝ, p.2.2 = 0 → ‖(⟨p.1, p.2.1⟩ : ℂ)‖ ≤ 2 * ‖p‖ ∧
      ‖p‖ ≤ ‖(⟨p.1, p.2.1⟩ : ℂ)‖ := by
    rintro ⟨x, y, z⟩ hz
    obtain rfl : z = 0 := hz
    have h2 : |x| ≤ ‖(x, y, (0 : ℝ))‖ := norm_fst_le (x, y, (0 : ℝ))
    have h3 : |y| ≤ ‖(x, y, (0 : ℝ))‖ :=
      (norm_fst_le (y, (0 : ℝ))).trans (norm_snd_le (x, y, (0 : ℝ)))
    constructor
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |x| + |y| ≤ 2 * ‖(x, y, (0 : ℝ))‖
      linarith
    · refine max_le (Complex.abs_re_le_norm ⟨x, y⟩) (max_le (Complex.abs_im_le_norm ⟨x, y⟩) ?_)
      simp
  have e1 : (⟨(F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
        F.arc (M.strand f) (edgeParam M F.toTangleB a b f t)).1,
      (F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
        F.arc (M.strand f) (edgeParam M F.toTangleB a b f t)).2.1⟩ : ℂ) =
      M.pos e t - M.pos f t := by
    rw [← hP.planar_edgePoint he, ← hP.planar_edgePoint hf]
    rfl
  have e2 : (⟨(F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
        pushed F ε (M.strand f) (edgeParam M F.toTangleB a b f t)).1,
      (F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
        pushed F ε (M.strand f) (edgeParam M F.toTangleB a b f t)).2.1⟩ : ℂ) =
      M.pos e t - M.pos f t - ε * edgeFrame F M a b f t := by
    rw [← hP.planar_edgePoint he, ← hP.planar_edgePoint hf, sub_sub]
    exact congrArg (planar F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) - ·)
      (planar_pushed F ε _ _)
  have z1 : (F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
      F.arc (M.strand f) (edgeParam M F.toTangleB a b f t)).2.2 = 0 :=
    sub_eq_zero.2 ((hP.arcHeight_edgeParam he).trans (hP.arcHeight_edgeParam hf).symm)
  have z2 : (F.arc (M.strand e) (edgeParam M F.toTangleB a b e t) -
      pushed F ε (M.strand f) (edgeParam M F.toTangleB a b f t)).2.2 = 0 :=
    sub_eq_zero.2 ((hP.arcHeight_edgeParam he).trans
      ((height_pushed hF ε _ hfs).trans (hP.arcHeight_edgeParam hf)).symm)
  have h2 := (hcoord _ z1).1
  have h3 := (hcoord _ z2).2
  rw [e1] at h2
  rw [e2] at h3
  have h4 := abs_nonneg ε
  nlinarith

end Kontsevich.PushOff

end
