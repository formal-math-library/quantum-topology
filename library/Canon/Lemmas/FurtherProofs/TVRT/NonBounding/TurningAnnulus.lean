/-
The framed annulus turns over in space.
-/
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.ModelPath
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.RoundModels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The annulus that turns over

The unit circle times a line lies in the plane as an annulus, with the framing that is invariant
under the rotations and the scalings.  It has a coordinate on the line as a second direction, so it
can be turned over in space by half a turn around an axis of the plane, while it is stretched to a
cylinder over the unit circle.  This is a path of framed bordisms, from the annulus in the plane to
the cylinder.

## Main definitions

* `FurtherProofs.TVRT.turnModel`: the path as a model, times a third direction.

## Main results

* `FurtherProofs.TVRT.fits_turnModel`: the annulus avoids intervals around it, all the way.
-/

open Bundle Set Function HigherBord HigherBord.Torus
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TVRT

/-- The radius of the annulus at a parameter. -/
def turnRadius (v : RoundSpace (ℝ × ℝ)) (p : ℝ) : ℝ := (1 - p) * Real.exp v.2.1 + p

/-- The maps of the turning annulus. -/
def turnMap (z : RoundSpace (ℝ × ℝ) × ℝ) : (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (![turnRadius z.1 z.2 * z.1.1 0 0 * Real.cos (Real.pi * z.2),
      turnRadius z.1 z.2 * z.1.1 0 0 * Real.sin (Real.pi * z.2)],
    ![(1 - z.2) / 2 + turnRadius z.1 z.2 * z.1.1 0 1, 64 * Real.exp (2 * z.1.2.1) - 1 / 2,
      z.1.2.2])

/-- The maps of the turning annulus are smooth in the point and the parameter. -/
theorem contDiff_turnMap : ContDiff ℝ ∞ turnMap := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_)
  · fin_cases i
    · show ContDiff ℝ ∞ fun z : RoundSpace (ℝ × ℝ) × ℝ =>
        ((1 - z.2) * Real.exp z.1.2.1 + z.2) * z.1.1 0 0 * Real.cos (Real.pi * z.2)
      fun_prop
    · show ContDiff ℝ ∞ fun z : RoundSpace (ℝ × ℝ) × ℝ =>
        ((1 - z.2) * Real.exp z.1.2.1 + z.2) * z.1.1 0 0 * Real.sin (Real.pi * z.2)
      fun_prop
  · fin_cases i
    · show ContDiff ℝ ∞ fun z : RoundSpace (ℝ × ℝ) × ℝ =>
        (1 - z.2) / 2 + ((1 - z.2) * Real.exp z.1.2.1 + z.2) * z.1.1 0 1
      fun_prop
    · show ContDiff ℝ ∞ fun z : RoundSpace (ℝ × ℝ) × ℝ => 64 * Real.exp (2 * z.1.2.1) - 1 / 2
      fun_prop
    · show ContDiff ℝ ∞ fun z : RoundSpace (ℝ × ℝ) × ℝ => z.1.2.2
      fun_prop

/-- The derivatives of the maps of the turning annulus. -/
def turnDeriv (v u : RoundSpace (ℝ × ℝ)) (p : ℝ) : (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (![((1 - p) * Real.exp v.2.1 * u.2.1 * v.1 0 0 + turnRadius v p * u.1 0 0) *
        Real.cos (Real.pi * p),
      ((1 - p) * Real.exp v.2.1 * u.2.1 * v.1 0 0 + turnRadius v p * u.1 0 0) *
        Real.sin (Real.pi * p)],
    ![(1 - p) * Real.exp v.2.1 * u.2.1 * v.1 0 1 + turnRadius v p * u.1 0 1,
      128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2])

/-- The derivative of the maps of the turning annulus in the point. -/
theorem fderiv_turnMap (v u : RoundSpace (ℝ × ℝ)) (p : ℝ) :
    fderiv ℝ (fun w => turnMap (w, p)) v u = turnDeriv v u p := by
  have hd : ContDiff ℝ ∞ fun w => turnMap (w, p) :=
    contDiff_turnMap.comp (contDiff_id.prodMk contDiff_const)
  refine fderiv_apply_eq_of_hasDerivAt_line (hd.differentiable (by simp) v) ?_
  have ha : ∀ j, HasDerivAt (fun s : ℝ => v.1 0 j + s * u.1 0 j) (u.1 0 j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.1 0 j)).const_add (v.1 0 j)
  have hσ : HasDerivAt (fun s : ℝ => v.2.1 + s * u.2.1) u.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add v.2.1
  have ht : HasDerivAt (fun s : ℝ => v.2.2 + s * u.2.2) u.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.2).const_add v.2.2
  have hR : HasDerivAt (fun s : ℝ => (1 - p) * Real.exp (v.2.1 + s * u.2.1) + p)
      ((1 - p) * Real.exp v.2.1 * u.2.1) 0 := by
    have h := (hσ.exp.const_mul (1 - p)).add_const p
    simpa [mul_assoc] using h
  have hRa : ∀ j, HasDerivAt (fun s : ℝ => ((1 - p) * Real.exp (v.2.1 + s * u.2.1) + p) *
      (v.1 0 j + s * u.1 0 j))
      ((1 - p) * Real.exp v.2.1 * u.2.1 * v.1 0 j + turnRadius v p * u.1 0 j) 0 := fun j => by
    simpa [turnRadius] using hR.fun_mul (ha j)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · fin_cases i
    · exact (hRa 0).mul_const (Real.cos (Real.pi * p))
    · exact (hRa 0).mul_const (Real.sin (Real.pi * p))
  · fin_cases i
    · exact (hRa 1).const_add ((1 - p) / 2)
    · have h : HasDerivAt (fun s : ℝ => 64 * Real.exp (2 * (v.2.1 + s * u.2.1)) - 1 / 2)
          (128 * Real.exp (2 * v.2.1) * u.2.1) 0 := by
        refine ((((hσ.const_mul 2).exp).const_mul 64).sub_const (1 / 2)).congr_deriv ?_
        simp
        ring
      exact h
    · exact ht

/-- The radius is positive. -/
theorem turnRadius_pos (v : RoundSpace (ℝ × ℝ)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < turnRadius v p := by
  have h := Real.exp_pos v.2.1
  rcases hp.1.eq_or_lt with rfl | h0
  · simpa [turnRadius] using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hp.2) h.le) h0

/-- A number with both multiples by the cosine and the sine of an angle zero is zero. -/
theorem eq_of_mul_cos_of_mul_sin {x y θ : ℝ} (h : x * Real.cos θ = y * Real.cos θ)
    (h' : x * Real.sin θ = y * Real.sin θ) : x = y := by
  have e := Real.sin_sq_add_cos_sq θ
  linear_combination Real.cos θ * h + Real.sin θ * h' - (x - y) * e

/-- The maps of the turning annulus are immersions. -/
theorem injective_fderiv_turnMap (v : RoundSpace (ℝ × ℝ)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Injective (fderiv ℝ (fun w => turnMap (w, p)) v) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [fderiv_turnMap] at hu
  have hR := turnRadius_pos v hp
  have h0 := congrFun (congrArg Prod.fst hu) 0
  have h1 := congrFun (congrArg Prod.fst hu) 1
  have k0 := congrFun (congrArg Prod.snd hu) 0
  have k1 := congrFun (congrArg Prod.snd hu) 1
  have k2 := congrFun (congrArg Prod.snd hu) 2
  have hσ : u.2.1 = 0 := by
    have : 128 * Real.exp (2 * v.2.1) * u.2.1 = 0 := k1
    simpa using this
  have ht : u.2.2 = 0 := k2
  have ha : turnRadius v p * u.1 0 0 = 0 := by
    refine eq_of_mul_cos_of_mul_sin (θ := Real.pi * p) ?_ ?_
    · simpa [turnDeriv, hσ] using h0
    · simpa [turnDeriv, hσ] using h1
  have hb : turnRadius v p * u.1 0 1 = 0 := by simpa [turnDeriv, hσ] using k0
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext hσ ht)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases j
  · exact (mul_eq_zero.1 ha).resolve_left hR.ne'
  · exact (mul_eq_zero.1 hb).resolve_left hR.ne'

/-- The maps of the turning annulus are injective. -/
theorem injective_turnMap {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Injective fun w : RoundSpace (ℝ × ℝ) => turnMap (w, p) := by
  intro v w h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h1 := congrFun (congrArg Prod.fst h) 1
  have k0 := congrFun (congrArg Prod.snd h) 0
  have k1 := congrFun (congrArg Prod.snd h) 1
  have k2 := congrFun (congrArg Prod.snd h) 2
  have hσ : v.2.1 = w.2.1 := by
    have h' : 64 * Real.exp (2 * v.2.1) - 1 / 2 = 64 * Real.exp (2 * w.2.1) - 1 / 2 := k1
    have h'' : Real.exp (2 * v.2.1) = Real.exp (2 * w.2.1) := by linarith
    linarith [Real.exp_injective h'']
  have hR : turnRadius v p = turnRadius w p := by rw [turnRadius, turnRadius, hσ]
  have hpos := turnRadius_pos w hp
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext hσ k2)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases j
  · refine mul_left_cancel₀ hpos.ne' (eq_of_mul_cos_of_mul_sin (θ := Real.pi * p) ?_ ?_)
    · simpa [turnMap, hR] using h0
    · simpa [turnMap, hR] using h1
  · refine mul_left_cancel₀ hpos.ne' ?_
    have h' : (1 - p) / 2 + turnRadius v p * v.1 0 1 = (1 - p) / 2 + turnRadius w p * w.1 0 1 := k0
    rw [hR] at h'
    exact add_left_cancel h'

/-- The framing of the annulus in terms of the speeds. -/
def turnFrame (v : RoundSpace (ℝ × ℝ)) : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w := WithLp.toLp 2 ![w.1, 128 * Real.exp (2 * v.2.1) * w.2.1, w.2.2]
  map_add' u w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c u := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun e := (e 0, e 1 / (128 * Real.exp (2 * v.2.1)), e 2)
  left_inv w := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact mul_div_cancel_left₀ _ (by positivity)
  right_inv e := by
    ext i
    fin_cases i
    · rfl
    · exact mul_div_cancel₀ _ (by positivity)
    · rfl

/-- The framing of the annulus is continuous in the point. -/
theorem continuous_turnFrame :
    Continuous fun q : RoundSpace (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => turnFrame q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · show Continuous fun q : RoundSpace (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => q.2.1
    fun_prop
  · show Continuous fun q : RoundSpace (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      128 * Real.exp (2 * q.1.2.1) * q.2.2.1
    fun_prop
  · show Continuous fun q : RoundSpace (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => q.2.2.2
    fun_prop

/-- **The turning annulus**. -/
def turnModel : Model (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 2 3 (RoundSpace (ℝ × ℝ)) :=
  roundModel (by simp) turnMap contDiff_turnMap (fun v _ _ hp => injective_fderiv_turnMap v hp)
    (fun _ hp => (injective_turnMap hp).injOn) turnFrame continuous_turnFrame

/-- Intervals that the annulus fits at the parameters `μ`: in the first direction they keep away
from the annulus, in the other two they span the unit interval. -/
def IsAround {k : Fin 3 → ℕ} {l : ℕ} (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (μ : (Fin (l + 1) → ℝ) → ℝ) : Prop :=
  ∀ s : ExtSimplex l,
    (∀ j, (I 0).b j s = (1 - μ s.1) / 4 - 2 * μ s.1 ∨
      (I 0).a j s = (1 - μ s.1) * (3 / 4) + 2 * μ s.1) ∧
    (I 1).a 0 s = 0 ∧ (I 1).b (Fin.last _) s = 1 ∧ (I 2).a 0 s = 0 ∧ (I 2).b (Fin.last _) s = 1

/-- The annulus lies between the intervals of the first direction. -/
theorem not_between {v : RoundSpace (ℝ × ℝ)} (hv : |v.1 0 1| ≤ 1)
    (hσ : Real.exp (2 * v.2.1) < 1 / 16) {p a b : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : b = (1 - p) / 4 - 2 * p ∨ a = (1 - p) * (3 / 4) + 2 * p)
    (ha : a ≤ (turnMap (v, p)).2 0) (hb : (turnMap (v, p)).2 0 ≤ b) : False := by
  have hexp : Real.exp v.2.1 < 1 / 4 := by
    have h2 : Real.exp (2 * v.2.1) = Real.exp v.2.1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2] at hσ
    nlinarith [Real.exp_pos v.2.1]
  change a ≤ (1 - p) / 2 + turnRadius v p * v.1 0 1 at ha
  change (1 - p) / 2 + turnRadius v p * v.1 0 1 ≤ b at hb
  have hR := turnRadius_pos v hp
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hlt : turnRadius v p < (1 - p) / 4 + 2 * p := by
    rcases hp.1.eq_or_lt with rfl | h0
    · simpa [turnRadius] using hexp
    · have := mul_nonneg (sub_nonneg.2 hp.2) (sub_nonneg.2 hexp.le)
      unfold turnRadius
      linarith
  rcases h with rfl | rfl
  · nlinarith
  · nlinarith

/-- **The annulus fits the intervals around it.** -/
theorem fits_turnModel {k : Fin 3 → ℕ} {l : ℕ} {I : ∀ i : Fin 3, IntSimplex (k i) l}
    {μ : (Fin (l + 1) → ℝ) → ℝ} (hμ : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hI : IsAround I μ) :
    turnModel.Fits I μ := by
  have hbox : ∀ (v : RoundSpace (ℝ × ℝ)) (s : ExtSimplex l),
      ((turnModel.map (v, μ s.1)).2, s) ∈ boxFamily I →
        (0 < 64 * Real.exp (2 * v.2.1) - 1 / 2 ∧ 64 * Real.exp (2 * v.2.1) - 1 / 2 < 1) ∧
          0 < v.2.2 ∧ v.2.2 < 1 := fun v s h => by
    obtain ⟨-, h1, h1', h2, h2'⟩ := hI s
    have k1 := h 1
    have k2 := h 2
    rw [h1, h1'] at k1
    rw [h2, h2'] at k2
    exact ⟨k1, k2⟩
  refine ⟨⟨sphereProd (fun _ : Fin 1 => 1) ×ˢ (Icc (Real.log (1 / 128) / 2)
      (Real.log (3 / 128) / 2) ×ˢ Icc (0 : ℝ) 1), fun v hv => ⟨hv.1, mem_univ _⟩,
      (isCompact_sphereProd _).prod (isCompact_Icc.prod isCompact_Icc), fun v hv s hs => ?_⟩,
    fun i j v hv s hs ha hb w => ?_⟩
  · obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hbox v s hs
    refine ⟨hv.1, ⟨?_, ?_⟩, h2.le, h2'.le⟩
    · have := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 128)).2
        (show (1 : ℝ) / 128 ≤ Real.exp (2 * v.2.1) by linarith)
      linarith
    · have := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3 / 128)).2
        (show Real.exp (2 * v.2.1) ≤ (3 : ℝ) / 128 by linarith)
      linarith
  · obtain ⟨⟨h1, h1'⟩, -⟩ := hbox v s hs
    by_cases hi : i = 0
    · subst hi
      exact absurd (show |v.1 0 1| ≤ 1 from abs_le_one_iff_mul_self_le_one.2 (by
        nlinarith [mem_roundSet.1 hv, sq_nonneg (v.1 0 0)])) fun hb1 =>
          not_between hb1 (by linarith) (hμ s.1) ((hI s).1 j) ha hb
    · refine ⟨(0, w 1 / (128 * Real.exp (2 * v.2.1)), w 2),
        (mem_tangentSpace_roundSet hv).2 (by simp), fun i' hi' => ?_⟩
      have e : fderiv ℝ (fun x => turnModel.map (x, μ s.1)) v
          (0, w 1 / (128 * Real.exp (2 * v.2.1)), w 2) = turnDeriv v _ _ := fderiv_turnMap v _ _
      rw [e]
      fin_cases i'
      · exact absurd (le_antisymm hi' (Fin.zero_le i)) hi
      · exact mul_div_cancel₀ _ (by positivity)
      · rfl

end FurtherProofs.TVRT
