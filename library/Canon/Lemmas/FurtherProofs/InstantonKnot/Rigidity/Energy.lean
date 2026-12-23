/-
Connections on the projective plane whose self-dual curvature is small do not concentrate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Cokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.SelfDualForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Truncation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm

/-!
# The energy does not concentrate

On the projective plane, the standard connection of the bundle `F` is anti-self-dual. If the
self-dual curvature of another connection `A` of `F` is small in the mean, there is a section `f` of
the homomorphisms between the two connections whose length is close to one and whose derivatives are
small. Comparing the curvatures by means of `f`, the energy of `A` is small in the mean outside the
points where its density is at most four.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.chargeVariation`: the first variation of the
  density of the charge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsKaehler.selfDualCurvature_zero`: the standard
  connection is anti-self-dual.
* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_chargeVariation`: the first variation of
  the charge vanishes.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsKaehler.exists_energyDensity_sub_le`: the energy
  against a section of length at most one.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsKaehler.exists_section`: the section between the
  two connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_integral_energyDensity_le`: the energy does
  not concentrate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- The curvature of the reference connection in a gauge acts by commutators. -/
theorem lie_curvature_localForm_zero (F : QuaternionBundle T) {k : T.Index} (x : T.piece k)
    (i j : Fin 4) (v : ℍ[ℝ]) :
    ⁅PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) i j x, v⁆ =
      F.gaugeCurvature k i j x v := by
  obtain ⟨p, rfl⟩ := (F.turn k x).surjective v
  rw [← F.sum_turn_curvatureMap x.2,
    ← sum_turn_curvature (F := F) (A := 0) (MetricBundle.isSmooth_zero.isDiffAt _)]
  simp only [F.curvatureMap_apply, F.turn_lie]
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm]

/-- The length of an imaginary quaternion in terms of its commutators. -/
private theorem norm_sq_le_of_lie {q : ℍ[ℝ]} (hq : q.re = 0) {c : ℝ}
    (h : ∀ v : ℍ[ℝ], ‖⁅q, v⁆‖ ≤ 2 * c * ‖v‖) : ‖q‖ ^ 2 ≤ 3 / 2 * c ^ 2 := by
  have h1 (v : ℍ[ℝ]) : ‖v‖ ^ 2 = v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 (a b d : ℝ) : (q.imJ * d - q.imK * b) ^ 2 + (q.imK * a - q.imI * d) ^ 2 +
      (q.imI * b - q.imJ * a) ^ 2 ≤ c ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2) := by
    obtain ⟨v, v0, v1, v2, v3⟩ : ∃ v : ℍ[ℝ], v.re = 0 ∧ v.imI = a ∧ v.imJ = b ∧ v.imK = d :=
      ⟨⟨0, a, b, d⟩, rfl, rfl, rfl, rfl⟩
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
    rw [mul_pow, h1, h1] at h3
    simp only [Ring.lie_def, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, hq, v0, v1, v2, v3] at h3
    linarith
  rw [h1, hq]
  linarith [h2 1 0 0, h2 0 1 0, h2 0 0 1]

variable {x : M}

/-- The curvature of the reference connection in a gauge is imaginary. -/
theorem re_curvature_localForm_zero (F : QuaternionBundle T) {k : T.Index} (x : T.piece k)
    (i j : Fin 4) : (PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (F.localForm k 0) i j x).re = 0 := by
  rw [← sum_turn_curvature (F := F) (A := 0) (MetricBundle.isSmooth_zero.isDiffAt _)]
  have h (p q : Fin 4) : (F.turn k x (F.curvature 0 p q x)).re = 0 := by
    rw [F.re_turn]
    exact re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _) p q
  simp [Fin.sum_univ_four, h]

/-- **The standard connection is anti-self-dual.** -/
theorem IsKaehler.selfDualCurvature_zero (hF : F.IsKaehler) (i : Fin 3) (x : M) :
    F.selfDualCurvature 0 i x = 0 := by
  set k := T.index x
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  obtain ⟨J, -, hJ⟩ := hF k x y.2
  refine (selfDualCurvature_localForm_eq_zero_iff (F := F) isConnection_zero y).1 (fun i => ?_) i
  refine eq_zero_of_forall_lie ?_ fun v => ?_
  · rw [PropertyP.selfDualCurvature, PropertyP.selfDual, Quaternion.re_add,
      F.re_curvature_localForm_zero, F.re_curvature_localForm_zero, add_zero]
  · have h (i j : Fin 4) := (F.lie_curvature_localForm_zero y i j v).trans (by rw [hJ])
    rw [PropertyP.selfDualCurvature, PropertyP.selfDual, Ring.lie_def, add_mul, mul_add,
      add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def, h, h]
    fin_cases i <;> simp [kaehlerMatrix]

/-- The energy of the standard connection. -/
theorem IsKaehler.energyDensity_zero_le (hF : F.IsKaehler) (x : M) : F.energyDensity 0 x ≤ 3 := by
  set k := T.index x
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  obtain ⟨J, hJ0, hJ⟩ := hF k x y.2
  rw [← energyDensity_localForm (x := y) (MetricBundle.isSmooth_zero.isDiffAt _)]
  have h (i j : Fin 4) : ‖PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (F.localForm k 0) i j y‖ ^ 2 ≤ 3 / 2 * (kaehlerMatrix i j : ℝ) ^ 2 := by
    rw [← sq_abs (kaehlerMatrix i j : ℝ)]
    refine norm_sq_le_of_lie (F.re_curvature_localForm_zero y i j) fun v => ?_
    rw [F.lie_curvature_localForm_zero y i j v, hJ, _root_.smul_apply, norm_smul, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hJ0 v) (abs_nonneg (kaehlerMatrix i j : ℝ))
    linarith
  have h1 := add_le_add (h 0 1) (h 2 3)
  have h2 := add_le_add (h 0 2) (h 3 1)
  have h3 := add_le_add (h 0 3) (h 1 2)
  rw [PropertyP.energyDensity, Fin.sum_univ_three]
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  rw [show kaehlerMatrix 0 1 = 1 from rfl, show kaehlerMatrix 2 3 = -1 from rfl,
    show kaehlerMatrix 0 2 = 0 from rfl, show kaehlerMatrix 3 1 = 0 from rfl,
    show kaehlerMatrix 0 3 = 0 from rfl, show kaehlerMatrix 1 2 = 0 from rfl]
  norm_num

variable {A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]

variable (F A a) in
/-- The first variation of the density of the charge, with the opposite sign. -/
def chargeVariation (x : M) : ℝ :=
  ∑ i : Fin 3, (⟪F.curvature A 0 i.succ x, F.covExtDeriv A a (i + 1).succ (i + 2).succ x⟫ +
    ⟪F.covExtDeriv A a 0 i.succ x, F.curvature A (i + 1).succ (i + 2).succ x⟫)

/-- **The first variation of the charge** vanishes. -/
theorem integral_chargeVariation (hA : F.IsConnection A) (ha : F.IsConnection a) :
    Integrable (F.chargeVariation A a) T.volume ∧ ∫ x, F.chargeVariation A a x ∂T.volume = 0 := by
  have h (s : ℝ) := integral_chargeDensity_sub_eq_zero hA (hA.add (ha.const_smul s))
    (HasCompactSupport.of_compactSpace _)
  have h1 (s : ℝ) (i j : Fin 4) (x : M) : F.curvature (A + s • a) i j x = F.curvature A i j x +
      s • F.covExtDeriv A a i j x + s ^ 2 • ⁅a x i, a x j⁆ := by
    refine (curvature_add (hA.1.isDiffAt x) ((ha.const_smul s).1.isDiffAt x) i j).trans ?_
    have h2 (i : Fin 4) : F.forms.deriv i (s • a) x = s • F.forms.deriv i a x :=
      MetricBundle.deriv_const_smul (ha.1.isDiffAt x) s
    simp only [covExtDeriv, MetricBundle.extDeriv, h2, Pi.smul_apply, PiLp.smul_apply, Ring.lie_def,
      smul_mul_assoc, mul_smul_comm]
    module
  have h2 : F.chargeVariation A a = fun x =>
      12⁻¹ * (8 * (F.chargeDensity (A + (-1 : ℝ) • a) x - F.chargeDensity A x) -
        8 * (F.chargeDensity (A + (1 : ℝ) • a) x - F.chargeDensity A x) +
        (F.chargeDensity (A + (2 : ℝ) • a) x - F.chargeDensity A x) -
        (F.chargeDensity (A + (-2 : ℝ) • a) x - F.chargeDensity A x)) := by
    funext x
    simp only [chargeVariation, chargeDensity, h1, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three]
    ring
  have i1 := ((h (-1)).1.const_mul 8).sub ((h 1).1.const_mul 8)
  have i2 := i1.add (h 2).1
  rw [h2]
  refine ⟨(i2.sub (h (-2)).1).const_mul _, ?_⟩
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ((integral_sub i2 (h (-2)).1).trans ?_)
  rw [(h (-2)).2, sub_zero]
  refine (integral_add i1 (h 2).1).trans ?_
  rw [(h 2).2, add_zero]
  refine (integral_sub ((h (-1)).1.const_mul 8) ((h 1).1.const_mul 8)).trans ?_
  rw [integral_const_mul, integral_const_mul, (h _).2, (h _).2, sub_self]

/-- The estimate for one component of the curvature. -/
private theorem norm_sq_le_of_pair {p q f u v W : ℍ[ℝ]} (hq : q.re = 0) (hq2 : ‖q‖ ≤ 2)
    (hf : ‖f‖ ≤ 1) (hW : W = star u * v - star v * u + star f * (p * f - f * q)) :
    0 ≤ ‖p‖ ^ 2 - ‖q‖ ^ 2 + (1 - ‖f‖ ^ 2) * ‖q‖ ^ 2 - ⟪q, W - star W⟫ + 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ∧
      ‖p‖ ^ 2 ≤ 4 * (‖p‖ ^ 2 - ‖q‖ ^ 2 + (1 - ‖f‖ ^ 2) * ‖q‖ ^ 2 - ⟪q, W - star W⟫ +
        4 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) + 4 / 3 * ‖q‖ ^ 2 := by
  have h1 : ⟪q, W - star W⟫ = 2 * ⟪q, star u * v - star v * u⟫ + 2 * ⟪p * f - f * q, f * q⟫ := by
    rw [hW]
    simp only [Quaternion.inner_def]
    simp [hq]
    ring
  have h2 : |⟪q, star u * v - star v * u⟫| ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := norm_sub_le (star u * v) (star v * u)
    simp only [norm_mul, norm_star] at h3
    nlinarith [norm_nonneg q, norm_nonneg u, norm_nonneg v, norm_nonneg (star u * v - star v * u),
      sq_nonneg (‖u‖ - ‖v‖), mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have h4 : ‖p * f - f * q‖ ^ 2 + 2 * ⟪p * f - f * q, f * q⟫ = ‖f‖ ^ 2 * (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, norm_mul, norm_mul]
    ring
  have h5 : ‖f‖ ^ 2 * ‖p‖ ^ 2 ≤ 4 * ‖p * f - f * q‖ ^ 2 + 4 / 3 * (‖f‖ ^ 2 * ‖q‖ ^ 2) := by
    have h6 := norm_le_norm_sub_add (p * f) (f * q)
    rw [norm_mul, norm_mul] at h6
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    nlinarith [sq_nonneg (3 * ‖p * f - f * q‖ - ‖f‖ * ‖q‖)]
  have h8 := abs_le.1 h2
  have h9 : ‖f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg f) hf
  have h10 := mul_nonneg (sub_nonneg.2 h9) (sq_nonneg ‖p‖)
  have h11 := mul_nonneg (sub_nonneg.2 h9) (sq_nonneg ‖q‖)
  have h12 := sq_nonneg ‖p * f - f * q‖
  constructor <;> linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] in
/-- **The energy against a section of length at most one.** -/
theorem IsKaehler.exists_energyDensity_sub_le (hF : F.IsKaehler) (hA : F.IsConnection A)
    {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (h1 : ∀ x, ‖f x‖ ≤ 1) :
    ∃ a, F.IsConnection a ∧ ∀ x, max (F.energyDensity A x - 4) 0 ≤
      4 * (F.energyDensity A x - F.energyDensity 0 x + 3 * (1 - ‖f x‖ ^ 2) +
        F.chargeVariation 0 a x + 12 * ‖F.defect A 0 f x‖ ^ 2) := by
  have h0 : F.IsConnection 0 := isConnection_zero
  let S : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  have hS : IsParallel F.toMetricBundle F.toMetricBundle S := F.isParallel_star
  -- the form
  set h := F.defect A 0 f
  set w : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun y => WithLp.toLp 2 fun k => star (f y) * h y k
  have hw : F.forms.IsSmooth w :=
    F.isParallelPairing_mul.forms.isSmooth (isSmooth_star hf) (isSmooth_defect hA.1 h0.1 hf)
  have hw' : F.forms.IsSmooth fun y => mapForm 4 S (w y) := hS.forms.isSmooth hw
  refine ⟨fun y => w y - mapForm 4 S (w y), ⟨hw.sub hw', fun x i => ?_⟩, fun x => ?_⟩
  · simp [S]
  -- the components of its exterior derivative
  have hd (i j : Fin 4) : F.covExtDeriv 0 (fun y => w y - mapForm 4 S (w y)) i j x =
      F.covExtDeriv 0 w i j x - star (F.covExtDeriv 0 w i j x) := by
    rw [covExtDeriv_zero, covExtDeriv_zero, MetricBundle.extDeriv_sub (hw.isDiffAt x)
      (hw'.isDiffAt x), hS.extDeriv (hw.isDiffAt x)]
    rfl
  have hW (i j : Fin 4) : F.covExtDeriv 0 w i j x = star (h x i) * h x j - star (h x j) * h x i +
      star (f x) * (F.curvature A i j x * f x - f x * F.curvature 0 i j x) :=
    covExtDeriv_star_mul_defect (hA.1.isDiffAt x) (h0.1.isDiffAt x) (hA.2 x) (h0.2 x)
      (hf.isSmoothAt x) i j
  have hre (i j : Fin 4) := re_curvature h0.2 (h0.1.isDiffAt x) i j
  have hE := hF.energyDensity_zero_le x
  have hn (i : Fin 3) : ‖F.curvature 0 0 i.succ x‖ ≤ 2 ∧
      ‖F.curvature 0 (i + 1).succ (i + 2).succ x‖ ≤ 2 := by
    have h2 := Finset.single_le_sum (f := fun i : Fin 3 => ‖F.curvature 0 0 i.succ x‖ ^ 2 +
      ‖F.curvature 0 (i + 1).succ (i + 2).succ x‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h3 := h2.trans hE
    constructor <;> nlinarith [sq_nonneg ‖F.curvature 0 0 i.succ x‖,
      sq_nonneg ‖F.curvature 0 (i + 1).succ (i + 2).succ x‖]
  have h2 (i : Fin 3) := norm_sq_le_of_pair (hre 0 i.succ) (hn i).1 (h1 x) (hW 0 i.succ)
  have h3 (i : Fin 3) := norm_sq_le_of_pair (hre (i + 1).succ (i + 2).succ) (hn i).2 (h1 x)
    (hW (i + 1).succ (i + 2).succ)
  have hq (i : Fin 3) : F.curvature 0 (i + 1).succ (i + 2).succ x = -F.curvature 0 0 i.succ x :=
    eq_neg_of_add_eq_zero_right (hF.selfDualCurvature_zero i x)
  have hh (i : Fin 3) : ‖h x 0‖ ^ 2 + ‖h x i.succ‖ ^ 2 +
      (‖h x (i + 1).succ‖ ^ 2 + ‖h x (i + 2).succ‖ ^ 2) = ‖h x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    fin_cases i
    · exact (add_assoc _ _ _).symm
    · show ‖h x 0‖ ^ 2 + ‖h x 2‖ ^ 2 + (‖h x 3‖ ^ 2 + ‖h x 1‖ ^ 2) = _
      ring
    · show ‖h x 0‖ ^ 2 + ‖h x 3‖ ^ 2 + (‖h x 1‖ ^ 2 + ‖h x 2‖ ^ 2) = _
      ring
  have hc : F.chargeVariation 0 (fun y => w y - mapForm 4 S (w y)) x =
      -∑ i : Fin 3, (⟪F.curvature 0 0 i.succ x, F.covExtDeriv 0 w 0 i.succ x -
        star (F.covExtDeriv 0 w 0 i.succ x)⟫ + ⟪F.curvature 0 (i + 1).succ (i + 2).succ x,
          F.covExtDeriv 0 w (i + 1).succ (i + 2).succ x -
            star (F.covExtDeriv 0 w (i + 1).succ (i + 2).succ x)⟫) := by
    rw [chargeVariation, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd, hd, hq, inner_neg_right, inner_neg_left, real_inner_comm (F.curvature 0 0 i.succ x)]
    ring
  have hf2 := mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg (f x)) (h1 x)))
    (sub_nonneg.2 hE)
  rw [hc]
  simp only [energyDensity, Fin.sum_univ_three] at hE hf2 ⊢
  refine max_le ?_ ?_
  · linarith [(h2 0).2, (h2 1).2, (h2 2).2, (h3 0).2, (h3 1).2, (h3 2).2, hh 0, hh 1, hh 2]
  · linarith [(h2 0).1, (h2 1).1, (h2 2).1, (h3 0).1, (h3 1).1, (h3 2).1, hh 0, hh 1, hh 2]

/-- **The first component of a pair in the kernel** of the adjoint of the deformation operator: its
derivative is bounded by the self-dual curvature. -/
private theorem integral_gradient_le {B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hB0 : ∀ i x, F.selfDualCurvature B i x = 0)
    {w : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hw : (F.between hA hB).values.IsSmooth w)
    (h0 : ∀ x, ∑ i, ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)
      ((F.between hA hB).values.deriv i w x) = 0)
    {e : M → ℝ} (he : Continuous e) (he2 : ∀ x, √(∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) ≤ e x)
    {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖(F.between hA hB).gradient (fun y => w y 0) x‖ ^ 2 ∂T.volume ≤
      t / 2 * ∫ x, e x * ‖w x 0‖ ^ 2 ∂T.volume +
        (2 * t)⁻¹ * ∫ x, e x * ‖w x - WithLp.toLp 2 (Pi.single 0 (w x 0))‖ ^ 2 ∂T.volume := by
  have he0 (x : M) : 0 ≤ e x := (Real.sqrt_nonneg _).trans (he2 x)
  have h2 (x : M) : ∑ m : Fin 3, ⟪PropertyP.selfDual
      (fun i j => (F.between hA hB).curvatureMap i j x (w x 0)) m, w x m.succ⟫ ≤
        t / 2 * (e x * ‖w x 0‖ ^ 2) +
          (2 * t)⁻¹ * (e x * ‖w x - WithLp.toLp 2 (Pi.single 0 (w x 0))‖ ^ 2) := by
    set u := w x - WithLp.toLp 2 (Pi.single 0 (w x 0)) with hu
    have h3 : ‖u‖ = √(∑ m : Fin 3, ‖w x m.succ‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
      simp [hu]
    have h4 : ∑ m : Fin 3, ⟪PropertyP.selfDual
        (fun i j => (F.between hA hB).curvatureMap i j x (w x 0)) m, w x m.succ⟫ ≤
          ‖w x 0‖ * (e x * ‖u‖) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (he2 x)
        (norm_nonneg u)) (norm_nonneg _))
      rw [h3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
        (norm_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => (real_inner_le_norm _ _).trans_eq ?_
      rw [selfDual_curvatureMap_between, hB0, mul_zero, sub_zero, norm_mul]
      ring
    have h5 : t / 2 * (e x * ‖w x 0‖ ^ 2) + (2 * t)⁻¹ * (e x * ‖u‖ ^ 2) -
        ‖w x 0‖ * (e x * ‖u‖) = (2 * t)⁻¹ * e x * (t * ‖w x 0‖ - ‖u‖) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ (2 * t)⁻¹ * e x * (t * ‖w x 0‖ - ‖u‖) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (he0 x)) (sq_nonneg _)
    linarith
  have hf : (F.between hA hB).IsSmooth fun y => w y 0 :=
    (F.between hA hB).isParallel_values_proj.isSmooth hw
  have i3 : Integrable (fun x => t / 2 * (e x * ‖w x 0‖ ^ 2)) T.volume :=
    ((he.mul hf.contMDiff_norm_sq.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have i4 : Integrable (fun x => (2 * t)⁻¹ *
      (e x * ‖w x - WithLp.toLp 2 (Pi.single 0 (w x 0))‖ ^ 2)) T.volume :=
    ((he.mul (MetricBundle.isSmooth_sub_single
      hw).contMDiff_norm_sq.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [MetricBundle.integral_norm_sq_gradient_eq hw h0, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i3 i4]
  by_cases h7 : Integrable (fun x => ∑ m : Fin 3, ⟪PropertyP.selfDual
    (fun i j => (F.between hA hB).curvatureMap i j x (w x 0)) m, w x m.succ⟫) T.volume
  · exact integral_mono h7 (i3.add i4) h2
  · rw [integral_undef h7]
    exact integral_nonneg fun x => add_nonneg (mul_nonneg (by positivity) (mul_nonneg (he0 x)
      (sq_nonneg _))) (mul_nonneg (by positivity) (mul_nonneg (he0 x) (sq_nonneg _)))

/-- The constants of the following proof. -/
private theorem le_of_le_add_mul {N P a b s c r : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : 0 < r)
    (hP : 0 ≤ P) (h : N ≤ 2 * s * c * r / 2 * a + (2 * (2 * s * c * r))⁻¹ * b)
    (ha : a ≤ s * r * (P + N)) (hb : b ≤ s * r * (c * N)) (h4 : s ^ 2 * c * r ^ 2 ≤ 1 / 4) :
    N ≤ 2 * (s ^ 2 * c) * r ^ 2 * P := by
  have h1 : (2 * (2 * s * c * r))⁻¹ * (s * r * (c * N)) = N / 4 := by
    field_simp
    ring
  have h2 := h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [h1] at h2
  have h3 : 0 ≤ s ^ 2 * c * r ^ 2 := by positivity
  by_cases hN : 0 ≤ N
  · nlinarith
  · exact (not_le.1 hN).le.trans (by positivity)

/-- **A section between a connection with small self-dual curvature and the standard one** which
has the length one in the mean and small derivatives. -/
theorem IsKaehler.exists_section [Nonempty M] (hT : T.IsFubiniStudy) (hF : F.IsKaehler) :
    ∃ η₀ > 0, ∃ K, 0 ≤ K ∧ ∀ η > 0, η ≤ η₀ → ∀ {A} (hA : F.IsConnection A),
      ∫ x, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume ≤ η →
      ∃ f, F.IsSmooth f ∧ ∫ x, ‖f x‖ ^ 2 ∂T.volume = T.volume.real univ ∧
        ∫ x, ‖(F.between hA isConnection_zero).gradient f x‖ ^ 2 ∂T.volume ≤
          K * η * T.volume.real univ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h00 : F.IsConnection 0 := isConnection_zero
  obtain ⟨η₃, hη₃, C, hC⟩ := exists_integral_selfDual_le hT
  obtain ⟨S, hS⟩ := T.exists_integral_mul_norm_sq_le
  have hK0 : 0 < (S + 1 : ℝ) ^ 2 * (|C| + 1) := by positivity
  refine ⟨min η₃ (1 / (4 * ((S + 1 : ℝ) ^ 2 * (|C| + 1)))), by positivity,
    2 * ((S + 1 : ℝ) ^ 2 * (|C| + 1)), by positivity, fun η hη hη0 A hA hle => ?_⟩
  have hsd (i : Fin 3) (x : M) : F.selfDualCurvature 0 i x = 0 := hF.selfDualCurvature_zero i x
  set V := F.between hA h00
  obtain ⟨w, hw, hw0, hD⟩ := exists_sum_adjoint_eq_zero hT hF hA h00
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u T.volume :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set f : M → ℍ[ℝ] := fun x => w x 0
  have hf : V.IsSmooth f := V.isParallel_values_proj.isSmooth hw
  set w₁ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun x => w x - WithLp.toLp 2 (Pi.single 0 (w x 0))
  have hw₁ : V.values.IsSmooth w₁ := MetricBundle.isSmooth_sub_single hw
  set P := ∫ x, ‖f x‖ ^ 2 ∂T.volume
  set N := ∫ x, ‖V.gradient f x‖ ^ 2 ∂T.volume
  set Q := ∫ x, (‖w₁ x‖ ^ 2 + ‖V.values.gradient w₁ x‖ ^ 2) ∂T.volume
  have hP0 : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  -- the self-dual form is bounded by the derivative of the section
  have h1 : Q ≤ (|C| + 1) * N := by
    have h2 (x : M) := eq_neg_of_add_eq_zero_right
      ((MetricBundle.gradient_add_sum_adjoint_eq hw x).trans (hD x))
    have h3 := hC F hA h00 ?_ w₁ hw₁ fun x => ?_
    · simp only [w₁, h2, norm_neg] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hN0)
    · simpa [hsd] using hle.trans (hη0.trans (min_le_left _ _))
    · simp [w₁]
  -- the derivative is bounded by the self-dual curvature
  have h2 : N ≤ 2 * ((S + 1 : ℝ) ^ 2 * (|C| + 1)) * η * P := by
    have h (x : M) : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 =
        F.energyDensity A x - 2 * F.chargeDensity A x := by linarith [F.energyDensity_eq A x]
    have he : Continuous fun x => √(∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) := by
      simp only [h]
      exact ((continuous_energyDensity hA).sub ((continuous_chargeDensity hA).const_mul 2)).sqrt
    have he2 : √(∫ x, √(∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) ^ 2 ∂T.volume) ≤ √η := by
      refine Real.sqrt_le_sqrt ((integral_congr_ae (ae_of_all _ fun x => ?_)).trans_le hle)
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h6 := mul_le_mul (le_add_of_nonneg_right zero_le_one : (S : ℝ) ≤ S + 1) he2
      (Real.sqrt_nonneg _) (by positivity)
    have h3 := (hS V hf he).trans (mul_le_mul_of_nonneg_right h6
      (integral_nonneg fun x => by positivity))
    have h4 := (hS V.values hw₁ he).trans (mul_le_mul h6 h1
      (integral_nonneg fun x => by positivity) (by positivity))
    rw [integral_add (hi hf.contMDiff_norm_sq.continuous)
      (hi (MetricBundle.isSmooth_gradient hf).contMDiff_norm_sq.continuous)] at h3
    have h5 : 0 < √η := Real.sqrt_pos.2 hη
    have h7 := le_of_le_add_mul (by positivity) (by positivity) h5 hP0
      (integral_gradient_le hA h00 hsd hw hD he (fun _ => le_rfl) (by positivity)) h3 h4
    rw [Real.sq_sqrt hη.le] at h7
    refine h7 ((mul_le_mul_of_nonneg_left (hη0.trans (min_le_right _ _)) hK0.le).trans_eq ?_)
    field_simp
  have h3 : 0 < P := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hw0
    have h4 : 0 < ∫ x, ‖w x‖ ^ 2 ∂T.volume :=
      hw.contMDiff_norm_sq.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀)
        (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (by simpa using hx₀)
    have i1 := hi hw₁.contMDiff_norm_sq.continuous
    have h5 : ∫ x, ‖w x‖ ^ 2 ∂T.volume = P + ∫ x, ‖w₁ x‖ ^ 2 ∂T.volume := by
      rw [← integral_add (hi hf.contMDiff_norm_sq.continuous) i1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [w₁, f, add_assoc]
    have h6 : ∫ x, ‖w₁ x‖ ^ 2 ∂T.volume ≤ Q :=
      integral_mono i1 hw₁.integrable_norm_sq_add fun x => le_add_of_nonneg_right (sq_nonneg _)
    refine hP0.lt_of_ne fun h7 => ?_
    rw [← h7, mul_zero] at h2
    rw [← h7, zero_add] at h5
    have h8 := h1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    linarith
  set c : ℝ := √(T.volume.real univ / P) with hc
  have hc2 : c ^ 2 = T.volume.real univ / P := Real.sq_sqrt (by positivity)
  refine ⟨fun x => c • f x, hf.const_smul c, ?_, ?_⟩
  · simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2]
    rw [integral_const_mul, div_mul_cancel₀ _ h3.ne']
  · simp only [MetricBundle.gradient_const_smul (hf.isDiffAt _), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hc2]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp

/-- **The energy does not concentrate**: where the self-dual curvature is small in the mean, the
energy above four times the unit density is small in the mean. -/
theorem exists_integral_energyDensity_le [PreconnectedSpace M] (hT : T.IsFubiniStudy)
    (hF : F.IsKaehler) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ A, F.IsConnection A →
      ∫ x, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume ≤ η →
        ∫ x, max (F.energyDensity A x - 4) 0 ∂T.volume ≤ δ := by
  cases isEmpty_or_nonempty M
  · exact ⟨1, one_pos, fun A _ _ => integral_of_isEmpty.trans_le hδ.le⟩
  have : ConnectedSpace M := ⟨inferInstance⟩
  have h00 : F.IsConnection 0 := isConnection_zero
  obtain ⟨η₀, hη₀, K, hK, hsec⟩ := hF.exists_section hT
  obtain ⟨C, hC, htr⟩ := T.exists_truncation
  set v := T.volume.real univ
  have hv : 0 ≤ v := measureReal_nonneg
  obtain ⟨τ, hτ, hτv⟩ : ∃ τ > 0, 384 * τ ^ 2 * v ≤ δ := by
    refine ⟨√(δ / (384 * (v + 1))), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right hδ.le (div_le_one_of_le₀
      (le_add_of_nonneg_right zero_le_one : v ≤ v + 1) (by positivity)))
    field_simp
  set L := 4 * (1 + 3 * (C * (K * v)) + 12 * ((2 / τ) ^ 2 * (K * v))) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min η₀ (min (1 / (C * K + 1)) (δ / (2 * L))), by positivity, fun A hA hle => ?_⟩
  set η := min η₀ (min (1 / (C * K + 1)) (δ / (2 * L))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨f, hf, hf1, hf2⟩ := hsec η hη0 (min_le_left _ _) hA hle
  have hKC : C * ∫ x, ‖(F.between hA h00).gradient f x‖ ^ 2 ∂T.volume ≤ v := by
    have h1 : η * (C * K + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    refine (mul_le_mul_of_nonneg_left hf2 hC).trans ?_
    nlinarith
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := htr (F.between hA h00) hf hf1 hKC τ hτ
  obtain ⟨a, ha, h⟩ := hF.exists_energyDensity_sub_le hA hg hg1
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u T.volume :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcA := continuous_energyDensity hA
  have hc0 := continuous_energyDensity h00
  have hg4 := hg.contMDiff_norm_sq.continuous
  have hg5 := (MetricBundle.isSmooth_gradient hg).contMDiff_norm_sq.continuous
  rw [gradient_between] at hg5 hg3
  have i1 : Integrable (fun x => F.energyDensity A x - F.energyDensity 0 x) T.volume :=
    hi (hcA.sub hc0)
  have i2 : Integrable (fun x => 3 * (1 - ‖g x‖ ^ 2)) T.volume :=
    hi (continuous_const.mul (continuous_const.sub hg4))
  have i3 : Integrable (fun x => 12 * ‖F.defect A 0 g x‖ ^ 2) T.volume :=
    hi (continuous_const.mul hg5)
  obtain ⟨i4, h4⟩ := integral_chargeVariation h00 ha
  have h5 : ∫ x, (F.energyDensity A x - F.energyDensity 0 x) ∂T.volume ≤ η := by
    obtain ⟨i5, h5⟩ := integral_chargeDensity_sub_eq_zero h00 hA
      (HasCompactSupport.of_compactSpace _)
    have h6 (x : M) : F.energyDensity A x - F.energyDensity 0 x - 2 * (F.chargeDensity A x -
        F.chargeDensity 0 x) = ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by
      rw [energyDensity_eq, energyDensity_eq]
      simp only [hF.selfDualCurvature_zero]
      simp
      ring
    have h7 := integral_sub i1 (i5.const_mul 2)
    rw [integral_const_mul, h5, mul_zero, sub_zero] at h7
    rw [← h7]
    exact (integral_congr_ae (ae_of_all _ h6)).trans_le hle
  refine (integral_mono (hi ((hcA.sub continuous_const).max continuous_const))
    ((((i1.add i2).add i4).add i3).const_mul 4) h).trans ?_
  rw [integral_const_mul, integral_add' ((i1.add i2).add i4) i3, integral_add' (i1.add i2) i4,
    integral_add' i1 i2, h4, integral_const_mul, integral_const_mul]
  have h6 := hg2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hf2 hC) _)
  have h7 := hg3.trans (mul_le_mul_of_nonneg_left hf2 (sq_nonneg _))
  have h8 : η * (2 * L) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  rw [hL] at h8
  linarith

end FurtherProofs.InstantonKnot.QuaternionBundle
