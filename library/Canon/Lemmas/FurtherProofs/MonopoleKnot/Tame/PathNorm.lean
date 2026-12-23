/-
The Sobolev norms of smooth paths of pairs are seminorms and depend continuously on parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families

/-!
# The Sobolev norms of smooth paths

The `L²_k` norm on `[0, 1] × Y` is a seminorm on the smooth paths of pairs, and along a smooth
family of paths it is continuous.

## Main definitions

* `FurtherProofs.MonopoleKnot.smoothPaths Y`: the space of smooth paths of pairs.

## Main results

* `FurtherProofs.MonopoleKnot.continuous_pathNormNat`: continuity along smooth families.
* `FurtherProofs.MonopoleKnot.pathNormNat_add_le`: the triangle inequality.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

universe u

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth paths of pairs. -/
def smoothPaths : Submodule ℝ (ℝ → MonopoleFloer.Field Y) where
  carrier := {z | IsSmoothFamily z}
  add_mem' := isSmoothFamily_add
  zero_mem' := ⟨contMDiff_const, contMDiff_const⟩
  smul_mem' := fun _ _ hz => isSmoothFamily_smul hz contDiff_const

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

section Families

/-- The derivatives in the time of a smooth family of paths form a smooth family. -/
theorem isSmoothFamily_timeDeriv {z : P → ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily fun p : P × ℝ => z p.1 p.2) (j : ℕ) :
    IsSmoothFamily fun p : P × ℝ => timeDeriv j (z p.1) p.2 := by
  induction j with
  | zero => simpa [IsSmoothFamily, timeDeriv] using hz
  | succ j ih =>
    simpa [IsSmoothFamily, timeDeriv, iteratedDeriv_succ] using
      isSmoothFamily_deriv (z := fun p => timeDeriv j (z p)) ih

include he

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [LocallyCompactSpace P]

/-- The squares of the norms of the members of a smooth family are continuous. -/
theorem continuous_fieldNorm_sq_family {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (k : ℕ) : Continuous fun p => fieldNorm e k (z p) ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine Continuous.congr (continuous_finsetSum (Finset.range (k + 1)) fun l _ => ?_) fun p =>
    (Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y => add_nonneg
      (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))).symm
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := frameVolume e) (f := fun p y => derivNormSq e l (z p).2 y +
      ∑ i, derivNormSq e l (fun x => (z p).1 x i) y)
    ((continuous_derivNormSq he l (F := fun p => (z p).2) hz.2).add
      (continuous_finsetSum Finset.univ fun i _ => continuous_derivNormSq he l
        (F := fun p y => (z p).1 y i) (contMDiff_pi_space.1 hz.1 i))) isCompact_univ

/-- **The norms of the paths of a smooth family are continuous.** -/
theorem continuous_pathNormNat {z : P → ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily fun p : P × ℝ => z p.1 p.2) (k : ℕ) :
    Continuous fun p => pathNormNat e k (z p) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    continuous_parametric_integral_of_continuous (f := fun p t =>
      fieldNorm e (k - j) (timeDeriv j (z p) t) ^ 2)
      (continuous_fieldNorm_sq_family he (isSmoothFamily_timeDeriv hz j) _) isCompact_Icc)

end Families

section Seminorm

/-- A square norm: its values on a line form a quadratic polynomial. -/
private theorem sqrt_le_sqrt_add_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 ≤ a + r * (c - a - b) + r ^ 2 * b) : √c ≤ √a + √b := by
  have hd := discrim_le_zero (a := b) (b := c - a - b) (c := a) fun r => by linarith [h r, sq r]
  rw [discrim] at hd
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : (c - a - b) ^ 2 ≤ (2 * (√a * √b)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [le_of_abs_le h2]

/-- Integrals of functions that are quadratic on lines. -/
private theorem integral_line {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (r : ℝ)
    (hd : ∀ x, d x = a x + r * (c x - a x - b x) + r ^ 2 * b x) :
    ∫ x, d x ∂μ = ∫ x, a x ∂μ + r * (∫ x, c x ∂μ - ∫ x, a x ∂μ - ∫ x, b x ∂μ) +
      r ^ 2 * ∫ x, b x ∂μ := by
  have h : ∀ x, d x = (1 - r) * a x + (r * c x + (r ^ 2 - r) * b x) := fun x => by rw [hd]; ring
  simp only [h]
  rw [integral_add (ha.const_mul _) ((hc.const_mul _).fun_add (hb.const_mul _)),
    integral_add (hc.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

include he in
/-- The sums of squares of derivatives along the frame are quadratic on lines. -/
private theorem derivNormSq_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (l : ℕ)
    {f g : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (r : ℝ)
    (y : Y) : derivNormSq e l (f + r • g) y = derivNormSq e l f y +
      r * (derivNormSq e l (f + g) y - derivNormSq e l f y - derivNormSq e l g y) +
        r ^ 2 * derivNormSq e l g y := by
  induction l generalizing f g with
  | zero =>
    simp only [derivNormSq, Pi.add_apply, Pi.smul_apply]
    rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  | succ l ih =>
    have hl : ∀ (s : ℝ) i, frameDeriv e i (f + s • g) = frameDeriv e i f + s • frameDeriv e i g :=
      fun s i => funext fun x => (frameDeriv_fun_add e i (hf.mdifferentiableAt (by simp))
        (((ContinuousLinearMap.lsmul ℝ ℝ s).contMDiff.comp hg).mdifferentiableAt (by simp))).trans
          (congrArg _ (frameDeriv_const_smul i s (hg.mdifferentiableAt (by simp))))
    have h1 := hl 1
    simp only [one_smul] at h1
    have hd : ∀ {f : Y → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ i,
        ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv e i f) := fun hf i =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    simp only [derivNormSq, hl, h1, ih (hd hf _) (hd hg _), Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_sub_distrib, mul_sub]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

include he in
/-- The squares of the norms of pairs are quadratic on lines. -/
private theorem fieldNorm_sq_line (k : ℕ) {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (r : ℝ) : fieldNorm e k (x + r • h) ^ 2 = fieldNorm e k x ^ 2 +
      r * (fieldNorm e k (x + h) ^ 2 - fieldNorm e k x ^ 2 - fieldNorm e k h ^ 2) +
        r ^ 2 * fieldNorm e k h ^ 2 := by
  have hsq : ∀ x : MonopoleFloer.Field Y, fieldNorm e k x ^ 2 = ∑ l ∈ Finset.range (k + 1),
      ∫ y, derivNormSq e l x.2 y + ∑ i, derivNormSq e l (fun p => x.1 p i) y ∂frameVolume e :=
    fun x => Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y => add_nonneg
      (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))
  have hi : ∀ l {x : MonopoleFloer.Field Y}, IsSmoothField x → Integrable (fun y =>
      derivNormSq e l x.2 y + ∑ i, derivNormSq e l (fun p => x.1 p i) y) (frameVolume e) :=
    fun l x hx => integrable_frameVolume he (((continuous_derivNormSq he l (P := ℝ)
      (F := fun _ => x.2) (hx.2.comp contMDiff_snd)).comp (Continuous.prodMk_right 0)).add
        (continuous_finsetSum _ fun i _ => (continuous_derivNormSq he l (P := ℝ)
          (F := fun _ y => x.1 y i) ((contMDiff_pi_space.1 hx.1 i).comp contMDiff_snd)).comp
            (Continuous.prodMk_right 0)))
  have hxh : IsSmoothField (x + h) := ⟨hx.1.add hh.1, hx.2.add hh.2⟩
  simp only [hsq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => integral_line (hi l hx) (hi l hh) (hi l hxh) r fun y => ?_
  have h1 := derivNormSq_line he l hx.2 hh.2 r y
  have h2 := fun i => derivNormSq_line he l (contMDiff_pi_space.1 hx.1 i)
    (contMDiff_pi_space.1 hh.1 i) r y
  have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = _) fun i _ => h2 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h3
  refine (congrArg₂ (· + ·) h1 h3).trans ?_
  simp only [Prod.fst_add, Prod.snd_add]
  ring!

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The derivatives in the time are linear on smooth paths. -/
theorem timeDeriv_add_smul (j : ℕ) {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) (r t : ℝ) :
    timeDeriv j (z + r • w) t = timeDeriv j z t + r • timeDeriv j w t := by
  have h1 := fun y => (contDiff_of_isSmoothFamily hz y)
  have h2 := fun y => (contDiff_of_isSmoothFamily hw y)
  have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact (iteratedDeriv_fun_add ((h1 y).1.of_le hj).contDiffAt
      (((h2 y).1.of_le hj).const_smul r).contDiffAt).trans
        (congrArg _ (iteratedDeriv_fun_const_smul_field r _))
  · exact (iteratedDeriv_fun_add ((h1 y).2.of_le hj).contDiffAt
      (((h2 y).2.of_le hj).const_smul r).contDiffAt).trans
        (congrArg _ (iteratedDeriv_fun_const_smul_field r _))

omit [CompactSpace Y] in
/-- The square of the norm of a path. -/
private theorem pathNormNat_sq (k : ℕ) (z : ℝ → MonopoleFloer.Field Y) : pathNormNat e k z ^ 2 =
    ∑ j ∈ Finset.range (k + 1), ∫ t in Icc (0 : ℝ) 1, fieldNorm e (k - j) (timeDeriv j z t) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

include he in
/-- The squares of the norms of paths are quadratic on lines. -/
private theorem pathNormNat_sq_line (k : ℕ) {z w : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) (r : ℝ) :
    pathNormNat e k (z + r • w) ^ 2 = pathNormNat e k z ^ 2 +
      r * (pathNormNat e k (z + w) ^ 2 - pathNormNat e k z ^ 2 - pathNormNat e k w ^ 2) +
        r ^ 2 * pathNormNat e k w ^ 2 := by
  have hs : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → ∀ j,
      IsSmoothFamily (timeDeriv j z) := fun hz j => MonopoleFloer.isSmoothFamily_timeDeriv hz j
  have hf : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → ∀ t, IsSmoothField (z t) :=
    fun {z} hz t => isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hz contDiff_const)
  have hi : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → ∀ j, IntegrableOn
      (fun t => fieldNorm e (k - j) (timeDeriv j z t) ^ 2) (Icc 0 1) := fun hz j =>
    (continuous_fieldNorm_sq he (hs hz j) _).integrableOn_Icc
  have hadd : ∀ j t, timeDeriv j (z + w) t = timeDeriv j z t + timeDeriv j w t := fun j t => by
    simpa only [one_smul] using timeDeriv_add_smul j hz hw 1 t
  simp only [pathNormNat_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => integral_line (hi hz j) (hi hw j)
    (hi (isSmoothFamily_add hz hw) j) r fun t => ?_
  rw [timeDeriv_add_smul j hz hw, show timeDeriv j (fun p => z p + w p) t = _ from hadd j t]
  exact fieldNorm_sq_line he _ (hf (hs hz j) t) (hf (hs hw j) t) r

include he in
/-- **The triangle inequality** for the norms of smooth paths. -/
theorem pathNormNat_add_le (k : ℕ) {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) : pathNormNat e k (z + w) ≤ pathNormNat e k z + pathNormNat e k w := by
  have h := sqrt_le_sqrt_add_sqrt (sq_nonneg (pathNormNat e k z)) (sq_nonneg (pathNormNat e k w))
    fun r => (sq_nonneg (pathNormNat e k (z + r • w))).trans_eq (pathNormNat_sq_line he k hz hw r)
  have h0 : ∀ z, √(pathNormNat e k z ^ 2) = pathNormNat e k z := fun z =>
    Real.sqrt_sq (Real.sqrt_nonneg _)
  simpa only [h0] using h

include he in
/-- The norm of a multiple of a smooth path. -/
theorem pathNormNat_smul (k : ℕ) {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) (r : ℝ) :
    pathNormNat e k (r • w) = |r| * pathNormNat e k w := by
  have h := pathNormNat_sq_line he k (z := 0) ⟨contMDiff_const, contMDiff_const⟩ hw r
  have h1 := pathNormNat_sq_line he k (z := 0) (w := 0) ⟨contMDiff_const, contMDiff_const⟩
    ⟨contMDiff_const, contMDiff_const⟩ 2
  have h0 : ∀ z, 0 ≤ pathNormNat e k z := fun _ => Real.sqrt_nonneg _
  simp only [zero_add, smul_zero] at h h1
  refine (sq_eq_sq₀ (h0 _) (mul_nonneg (abs_nonneg r) (h0 _))).1 ?_
  have h2 : pathNormNat e k (0 : ℝ → MonopoleFloer.Field Y) ^ 2 = 0 := by linarith
  rw [mul_pow, sq_abs, h, h2]
  ring

/-- The `L²_k` norm on `[0, 1] × Y`, as a seminorm on the smooth paths of pairs. -/
def pathSeminorm (k : ℕ) : Seminorm ℝ (smoothPaths Y) :=
  .of (fun z => pathNormNat e k z.1) (fun z w => pathNormNat_add_le he k z.2 w.2)
    fun r z => pathNormNat_smul he k z.2 r

end Seminorm

end FurtherProofs.MonopoleKnot
