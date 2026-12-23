/-
The classes on the cables of the round unknot that the dots on all parallels kill.
-/
import Canon.Lemmas.KhovanovStudies.UnknotCable
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.HandleValue
import Canon.Lemmas.FurtherNotions.Models.Discs.DotKernel
import Canon.Lemmas.FurtherNotions.Models.Discs.LevelCharts
import Canon.Lemmas.FurtherNotions.Models.Discs.OuterChart
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.SphereValue

/-!
# Dots on concentric circles

The parallels of the round unknot along its tube of framing zero are concentric circles.  The last
one bounds a disc through infinity, off the others.  So the classes which the dots on all parallels
kill are multiples of one class.

## Main results

* `FurtherNotions.isPlanarLevel_concentricCable`: the last parallel in the chart about its outer disc.
* `FurtherNotions.exists_dotKernel_le_span_concentricCable`: the classes killed by all dots.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter Function Metric
open FoamCat.KirbyColour FoamCat.KirbyColour.HandledUnknot
open Lasagna (copyRadius)
open Lasagna.LevelSheet (Slice)
open Knot (stereoInv contMDiff_stereoInv)

noncomputable section

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace FurtherNotions

/-- The parallel number `j` of the round unknot in the 3-sphere. -/
def concentricCurve (j : ℕ) (t : ℝ) : S3 :=
  stereoInv (unknotTube 0 (parallelSign j * t, (copyRadius j : ℂ)))

theorem concentricCurve_eq (j : ℕ) (t : ℝ) : concentricCurve j t =
    stereoInv !₂[Real.exp (copyRadius j) * Real.cos (parallelSign j * t),
      Real.exp (copyRadius j) * Real.sin (parallelSign j * t), 0] := by
  simp [concentricCurve, unknotTube_apply]

variable {m : ℕ} {v : TangentBundle (𝓡 3) S3}

/-- The cable of the round unknot with `m` parallels. -/
abbrev concentricCable (m : ℕ) : Lasagna.SphereLink := framedCable unknotTube fun _ => m

theorem toSphere_alternatingCable (i : Fin (Fintype.card (Parallel fun _ : Fin 1 => m))) :
    (alternatingCable unknotTube fun _ => m).toSphere i =
      concentricCurve ((Fintype.equivFin (Parallel fun _ : Fin 1 => m)).symm i).2 := rfl

theorem mem_tangents_concentricCable : v ∈ (concentricCable m).tangents ↔
    ∃ j < m, ∃ t a : ℝ, 0 < a ∧ v = ⟨concentricCurve j t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (concentricCurve j) t (1 : ℝ)⟩ := by
  constructor
  · rintro ⟨i, t, a, ha, rfl⟩
    exact ⟨_, Fin.is_lt _, t, a, ha, rfl⟩
  · rintro ⟨j, hj, t, a, ha, rfl⟩
    refine ⟨Fintype.equivFin (Parallel fun _ : Fin 1 => m) ⟨0, ⟨j, hj⟩⟩, t, a, ha, ?_⟩
    rw [toSphere_alternatingCable, Equiv.symm_apply_apply]

theorem mem_framing_concentricCable : v ∈ (concentricCable m).framing ↔
    ∃ j < m, ∃ t : ℝ, v = tangentMap (𝓡 3) (𝓡 3) stereoInv
      ⟨unknotTube 0 (t, (copyRadius j : ℂ)), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := by
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨((Fintype.equivFin (Parallel fun _ : Fin 1 => m)).symm i).2, Fin.is_lt _,
      parallelSign ((Fintype.equivFin (Parallel fun _ : Fin 1 => m)).symm i).2 * t, ?_⟩
    rw [parallelField_toSphere_unknotTube, Subsingleton.elim
      ((Fintype.equivFin (Parallel fun _ : Fin 1 => m)).symm i).1 0]
  · rintro ⟨j, hj, t, rfl⟩
    refine ⟨Fintype.equivFin (Parallel fun _ : Fin 1 => m) ⟨0, ⟨j, hj⟩⟩, parallelSign j * t, ?_⟩
    rw [Equiv.symm_apply_apply, parallelField_toSphere_unknotTube, ← mul_assoc,
      parallelSign_mul_self, one_mul]

theorem mem_carrier_concentricCable {x : S3} : x ∈ (concentricCable m).carrier ↔
    ∃ j < m, ∃ t : ℝ, x = stereoInv (unknotTube 0 (t, (copyRadius j : ℂ))) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj, t, a, -, rfl⟩ := mem_tangents_concentricCable.1 hv
    exact ⟨j, hj, parallelSign j * t, rfl⟩
  · rintro ⟨j, hj, t, rfl⟩
    have e : concentricCurve j (parallelSign j * t) =
        stereoInv (unknotTube 0 (t, (copyRadius j : ℂ))) := by
      rw [concentricCurve, ← mul_assoc, parallelSign_mul_self, one_mul]
    exact ⟨_, mem_tangents_concentricCable.2 ⟨j, hj, parallelSign j * t, 1, one_pos, rfl⟩, e⟩

/-- The radius of the last parallel but `m`. -/
abbrev lastRadius (m : ℕ) : ℝ := Real.exp (copyRadius m)

/-- The chart about the outer disc of the parallel number `m`. -/
abbrev lastChart (m : ℕ) : Slice → S3 := outerChart (lastRadius m)

/-- A neighbourhood of its outer disc that has no other parallel of smaller number. -/
def lastDomain (m : ℕ) : Set Slice := {p | ‖p.1‖ < Real.exp (1 / ((m + 1) * (m + 2)))}

theorem isOpen_lastDomain : IsOpen (lastDomain m) :=
  isOpen_lt continuous_fst.norm continuous_const

theorem mem_lastDomain {p : Slice} (h : ‖p.1‖ ≤ 1) : p ∈ lastDomain m :=
  h.trans_lt (Real.one_lt_exp_iff.2 (by positivity))

theorem lastChart_circle (j : ℕ) (t : ℝ) :
    lastChart m ((lastRadius m / lastRadius j : ℝ) * Complex.exp (t * Complex.I), 0) =
      stereoInv (unknotTube 0 (t, (copyRadius j : ℂ))) := by
  rw [lastChart, outerChart_circle (Real.exp_ne_zero _) (Real.exp_ne_zero _), unknotTube_apply]
  simp

theorem norm_circle (j : ℕ) (t : ℝ) :
    ‖(lastRadius m / lastRadius j : ℝ) * Complex.exp (t * Complex.I)‖ =
      Real.exp (copyRadius m - copyRadius j) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.exp_sub,
    Real.norm_of_nonneg (by positivity)]

/-- The parallels of smaller numbers are off the outer disc. -/
theorem notMem_lastDomain {j : ℕ} (hj : j < m) (t : ℝ) :
    (((lastRadius m / lastRadius j : ℝ) * Complex.exp (t * Complex.I), 0) : Slice) ∉
      lastDomain m := fun h => by
  rw [lastDomain, mem_ofPred_eq, norm_circle, Real.exp_lt_exp, copyRadius, copyRadius] at h
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  rw [div_sub_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
    (by positivity)] at h
  have h₁ : (j : ℝ) + 2 ≤ (m - j) * (m + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₁ (by positivity : (0 : ℝ) ≤ m + 2)]

/-- A point of a parallel in the chart. -/
theorem eq_of_lastChart {p : Slice} {j : ℕ} {t : ℝ}
    (h : lastChart m p = stereoInv (unknotTube 0 (t, (copyRadius j : ℂ)))) :
    p = ((lastRadius m / lastRadius j : ℝ) * Complex.exp (t * Complex.I), 0) :=
  injective_outerChart (Real.exp_ne_zero _) (h.trans (lastChart_circle j t).symm)

theorem exists_arg {w : ℂ} (h : ‖w‖ = 1) : ∃ t : ℝ, w = Complex.exp (t * Complex.I) :=
  ⟨w.arg, by conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, h, Complex.ofReal_one, one_mul]⟩

/-- **The last parallel is the unit circle** of the chart about its outer disc. -/
theorem isPlanarLevel_concentricCable (m : ℕ) :
    (concentricCable (m + 1)).IsPlanarLevel (lastChart m) (lastDomain m)
      fun w => -parallelSign m * (‖w‖ ^ 2 - 1) := by
  have hs := parallelSign_mul_self m
  have hs0 := parallelSign_ne_zero m
  have hR : lastRadius m / lastRadius m = 1 := div_self (Real.exp_ne_zero _)
  have hnorm : ∀ w : ℂ, -parallelSign m * (‖w‖ ^ 2 - 1) = 0 ↔ ‖w‖ = 1 := fun w => by
    rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 hs0), sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
  have hd : ∀ w u : ℂ, fderiv ℝ (fun w : ℂ => -parallelSign m * (‖w‖ ^ 2 - 1)) w u =
      -parallelSign m * (2 * (w.re * u.re + w.im * u.im)) := fun w u => by
    have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1).const_mul (-parallelSign m)
    rw [h.fderiv, ← Lasagna.SphereLink.fderiv_circle w u,
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1).fderiv]
    rfl
  refine Lasagna.SphereLink.isPlanarLevel_of_mem (fun p hp => ?_) (fun w _ hw => ?_)
    fun w _ hw => ?_
  · rw [mem_carrier_concentricCable, hnorm]
    constructor
    · rintro ⟨j, hj, t, h⟩
      obtain rfl := eq_of_lastChart h
      obtain rfl : j = m := (Nat.lt_succ_iff_lt_or_eq.1 hj).resolve_left fun hj =>
        notMem_lastDomain hj t hp
      exact ⟨rfl, by rw [norm_circle, sub_self, Real.exp_zero]⟩
    · rintro ⟨h2, h1⟩
      obtain ⟨t, ht⟩ := exists_arg h1
      refine ⟨m, m.lt_succ_self, t, ?_⟩
      rw [← lastChart_circle, hR, Complex.ofReal_one, one_mul, ← ht, ← h2]
  · obtain ⟨φ, rfl⟩ := exists_arg ((hnorm w).1 hw)
    have h1 : (Complex.exp (φ * Complex.I)).re ^ 2 + (Complex.exp (φ * Complex.I)).im ^ 2 = 1 := by
      rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
    refine ⟨parallelSign m • (Complex.exp (φ * Complex.I) * Complex.I), ?_, ?_, ?_⟩
    · rw [hd]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [hd]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    · have hφ : parallelSign m * (parallelSign m * φ) = φ := by rw [← mul_assoc, hs, one_mul]
      have hc : HasDerivAt (fun t : ℝ =>
          ((Complex.exp ((parallelSign m * t : ℝ) * Complex.I), (0 : ℝ)) : Slice))
          (parallelSign m • (Complex.exp (φ * Complex.I) * Complex.I), (0 : ℝ))
          (parallelSign m * φ) := by
        have h := (Knot.Tube.hasDerivAt_cexp_mul_I (parallelSign m * (parallelSign m * φ))).scomp
          (parallelSign m * φ) ((hasDerivAt_id _).const_mul (parallelSign m))
        rw [hφ, mul_one] at h
        exact h.prodMk (hasDerivAt_const _ _)
      have he : lastChart m ∘ (fun t : ℝ =>
          ((Complex.exp ((parallelSign m * t : ℝ) * Complex.I), (0 : ℝ)) : Slice)) =
          concentricCurve m := funext fun t => by
        rw [comp_apply, concentricCurve, ← lastChart_circle, hR, Complex.ofReal_one, one_mul]
      rw [tangentMap_of_curve (contMDiff_outerChart.mdifferentiableAt (by simp)) hc (by rw [hφ]),
        he]
      exact mem_tangents_concentricCable.2 ⟨m, m.lt_succ_self, parallelSign m * φ, 1, one_pos,
        Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ _).symm)⟩
  · obtain ⟨φ, rfl⟩ := exists_arg ((hnorm w).1 hw)
    refine mem_framing_concentricCable.2 ⟨m, m.lt_succ_self, φ, ?_⟩
    rw [lastChart, tangentMap_outerChart_vertical (Real.exp_ne_zero _), unknotTube_apply]
    simp

variable {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}
  {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The classes which the dots on all parallels kill** are the multiples of one class, on every
cable of the round unknot. -/
theorem exists_dotKernel_le_span_concentricCable (hA : A.HasUnlinkValues) (hx : A.IsDot x) (m : ℕ) :
    ∃ w, A.dotKernel x (concentricCable m) ≤ Submodule.span k {w} := by
  induction m with
  | zero =>
    have hc : concentricCable 0 = Lasagna.emptySphereLink :=
      (Lasagna.OrientedFramedLink.eq_empty_iff_carrier_eq_empty _).2 <|
        eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨j, hj, -⟩ := mem_carrier_concentricCable.1 hx
          exact j.not_lt_zero hj
    rw [hc]
    refine ⟨A.unitClass, le_trans le_top fun v _ => ?_⟩
    clear * - hA
    induction v using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of p y =>
      obtain ⟨c, hc⟩ := hA.unitSpans p y
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    | add v w hv hw => exact add_mem hv hw
  | succ m ih =>
    have hcirc : ∀ t : ℝ, stereoInv (unknotTube 0 (t, (copyRadius m : ℂ))) ∈
        lastChart m '' lastDomain m := fun t =>
      ⟨_, mem_lastDomain (by rw [norm_circle, sub_self, Real.exp_zero]), lastChart_circle m t⟩
    have hrest : ∀ p ∈ (concentricCable m).carrier, p ∉ lastChart m '' lastDomain m := by
      rintro _ hp ⟨p, hpV, rfl⟩
      obtain ⟨j, hj, t, h⟩ := mem_carrier_concentricCable.1 hp
      obtain rfl := eq_of_lastChart h
      exact notMem_lastDomain hj t hpV
    refine StatementNotions.exists_dotKernel_le_span_of_disc hA hx
      (fun _ => ignoresFraming_unknotCable hA _) (fun _ => ignoresFraming_unknotCable hA _)
      (q := lastChart m) (V := lastDomain m) (σ := -parallelSign m) isOpen_lastDomain
      contMDiff_outerChart.contMDiffOn (injective_outerChart (Real.exp_ne_zero _)).injOn
      (fun p _ => injective_mfderiv_outerChart (Real.exp_ne_zero _) p)
      (fun w hw => mem_lastDomain hw) (by rw [neg_mul_neg, parallelSign_mul_self])
      (isPlanarLevel_concentricCable m) hrest (fun v hv => ⟨?_, ?_⟩) ih
    · rw [mem_tangents_concentricCable, mem_tangents_concentricCable]
      constructor
      · rintro ⟨j, hj, t, a, ha, rfl⟩
        refine ⟨j, (Nat.lt_succ_iff_lt_or_eq.1 hj).resolve_right ?_, t, a, ha, rfl⟩
        rintro rfl
        exact hv (hcirc _)
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj.trans m.lt_succ_self, h⟩
    · rw [mem_framing_concentricCable, mem_framing_concentricCable]
      constructor
      · rintro ⟨j, hj, t, rfl⟩
        refine ⟨j, (Nat.lt_succ_iff_lt_or_eq.1 hj).resolve_right ?_, t, rfl⟩
        rintro rfl
        exact hv (hcirc _)
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj.trans m.lt_succ_self, h⟩

end FurtherNotions

end
