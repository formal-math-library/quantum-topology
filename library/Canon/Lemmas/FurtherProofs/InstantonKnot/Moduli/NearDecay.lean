/-
Exponential decay of solutions near a connection over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathWeights
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearSolution

/-!
# Solutions near a connection decay

Let the extended Hessian of a perturbed Chern-Simons function have no kernel at the connection `X`
on a closed three-manifold.  Over an end of the cylinder let the connection `A` be close to `X`, and
let the small form `a` solve the equation near `A`.  On the slices this is the equation
`da/dt + H a = 0` for the Hessian `H` at `X`, up to a small multiple of `a`.  So `a` decays
exponentially in the mean, and hence at each point.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.pair`: a one-form over a cylinder as
  a path of pairs.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.consForm_deriv_add_hessian`: the
  deformation operator over a cylinder.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_le_of_integral_le`: solutions are bounded by
  their norm in `L²`.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_exp_decay_of_isNearSolution`: the decay.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A a : ℝ × N → FormSpace}

/-- A one-form with imaginary values over a cylinder is a path of pairs over the slice. -/
def QuaternionBundle.IsConnection.pair (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
    pairsIn imaginary (valuesIn 3 imaginary) :=
  ⟨(consForm 3 ℍ[ℝ]).symm (a p), ha.2 p 0, fun i => ha.2 p i.succ⟩

omit [I.Boundaryless] in
theorem QuaternionBundle.IsConnection.norm_pair (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
    ‖ha.pair p‖ = ‖a p‖ :=
  (consForm 3 ℍ[ℝ]).symm.norm_map (a p)

theorem QuaternionBundle.IsConnection.isSmooth_pair (ha : F.cylinder.IsConnection a) :
    F.imaginaryPairs.cylinder.IsSmooth ha.pair := by
  have h := F.isParallel_imaginaryPair.isSmooth ha.isSmooth_imaginaryPart
  refine (funext fun p => Subtype.ext ?_ :
    (fun p => imaginaryPair (imaginaryPart (a p))) = ha.pair) ▸ h
  exact congrArg (consForm 3 ℍ[ℝ]).symm (toForm_imaginaryPart (ha.2 p))

variable [MeasurableSpace E] [BorelSpace E] [T2Space N] [CompactSpace N]

/-- **The deformation operator over a cylinder** at a connection of the slice. -/
theorem QuaternionBundle.IsConnection.consForm_deriv_add_hessian (ha : F.cylinder.IsConnection a)
    (hX : F.forms.IsSmooth X) (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 ha.pair p +
      F.hessian hX (ha.isSmooth_pair.path p.1) p.2).1 =
        F.cylinder.deformation (pathForm fun _ => X) a p := by
  have h := ha.1.isDiffAt p
  set v := F.imaginaryPairs.cylinder.deriv 0 ha.pair p
  have h0 : HasDerivAt (fun s => (ha.pair (s, p.2)).1) v.1 p.1 :=
    (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt p.1
      (MetricBundle.hasDerivAt_cylinder (ha.isSmooth_pair.isDiffAt p))
  have h1 : _root_.deriv (fun s => a (s, p.2) 0) p.1 = v.1.fst :=
    ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt p.1 h0).deriv
  have h2 (i : Fin 3) : _root_.deriv (fun s => a (s, p.2) i.succ) p.1 = v.1.snd i :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).comp (WithLp.sndL 2 ℝ ℍ[ℝ]
      (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))).hasFDerivAt.comp_hasDerivAt p.1 h0).deriv
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · refine (congrArg (v.1.fst + ·) (hessian_fst hX (ha.isSmooth_pair.path p.1) p.2)).trans ?_
    rw [deformation_apply_zero, Fin.sum_univ_succ]
    refine Eq.trans ?_ (congrArg (· + _) (MetricBundle.divergence_cylinder h)).symm
    show v.1.fst + (F.divergence (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) p.2 +
      ∑ i, ⁅X p.2 i, a p i.succ⁆) = _root_.deriv (fun s => a (s, p.2) 0) p.1 +
        F.divergence (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) p.2 +
          (⁅(0 : ℍ[ℝ]), a p 0⁆ + ∑ i, ⁅X p.2 i, a p i.succ⁆)
    rw [h1, Ring.lie_def 0, zero_mul, mul_zero, sub_zero, zero_add, add_assoc]
  · refine (congrArg (v.1.snd i + ·) (hessian_snd hX (ha.isSmooth_pair.path p.1) p.2 i)).trans ?_
    rw [deformation_apply_succ, PropertyP.selfDual, covExtDeriv, covExtDeriv, covExtDeriv,
      covForm_apply]
    refine Eq.trans ?_ (congrArg₂ (fun a b => a + _ - _ + (b + _ - _))
      (MetricBundle.extDeriv_cylinder_zero h i)
      (MetricBundle.extDeriv_cylinder_succ h (i + 1) (i + 2))).symm
    show v.1.snd i + (F.extDeriv (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) (i + 1) (i + 2)
        p.2 + ⁅X p.2 (i + 1), a p (i + 2).succ⁆ - ⁅X p.2 (i + 2), a p (i + 1).succ⁆ -
          (F.deriv i (fun y => a (p.1, y) 0) p.2 + ⁅X p.2 i, a p 0⁆)) =
      _root_.deriv (fun s => a (s, p.2) i.succ) p.1 - F.deriv i (fun y => a (p.1, y) 0) p.2 +
        ⁅(0 : ℍ[ℝ]), a p i.succ⁆ - ⁅X p.2 i, a p 0⁆ +
          (F.extDeriv (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) (i + 1) (i + 2) p.2 +
            ⁅X p.2 (i + 1), a p (i + 2).succ⁆ - ⁅X p.2 (i + 2), a p (i + 1).succ⁆)
    rw [h2, Ring.lie_def 0, zero_mul, mul_zero]
    abel

variable [MeasurableSpace N] [BorelSpace N] {S : SliceTerm F}

namespace SliceTerm.IsNearSolution

variable (h : S.IsNearSolution A a) (hA : F.cylinder.IsConnection A) (hX : F.IsConnection X)
include h

/-- **The equation on the slices** near the connection `X`. -/
theorem consForm_deriv_add_hessian (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 h.isConnection.pair p +
      S.hessian hX (h.isConnection.isSmooth_pair.path p.1) p.2).1 =
        -(formBracket (A p - headForm 3 ℍ[ℝ] (X p.2)) (a p) +
          (1 / 2 : ℝ) • formBracket (a p) (a p) +
            headForm 3 ℍ[ℝ] (S.toFun (timeSlice A p.1 + timeSlice a p.1) p.2 -
              S.toFun (timeSlice A p.1) p.2 - S.deriv X (timeSlice a p.1) p.2)) := by
  have h1 := h.isConnection.consForm_deriv_add_hessian hX.1 p
  have h2 := h.equation p
  have h3 : consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 h.isConnection.pair p +
      S.hessian hX (h.isConnection.isSmooth_pair.path p.1) p.2).1 =
        F.cylinder.deformation (pathForm fun _ => X) a p +
          headForm 3 ℍ[ℝ] (S.deriv X (timeSlice a p.1) p.2) := by
    rw [← h1]
    exact (congrArg (fun v => consForm 3 ℍ[ℝ] v) (add_assoc _ _ _).symm).trans
      (map_add (consForm 3 ℍ[ℝ]) _ _)
  rw [QuaternionBundle.deformation_eq] at h2
  rw [h3, QuaternionBundle.deformation_eq, map_sub formBracket, sub_apply,
    map_sub (headForm 3 ℍ[ℝ])]
  have h4 : S.toFun (timeSlice A p.1 + timeSlice a p.1) = S.toFun (timeSlice (A + a) p.1) := rfl
  have h5 : formBracket (pathForm (fun _ => X) p) (a p) =
    formBracket (headForm 3 ℍ[ℝ] (X p.2)) (a p) := rfl
  rw [h4, h5, eq_neg_iff_add_eq_zero, ← h2]
  abel

include hA in
/-- The error of the linear equation where `A` is close to `X` and `a` is small. -/
theorem enorm_deriv_add_hessian_le {t : ℝ} {ε : ℝ≥0}
    (hε : ∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ ε ∧ ‖a (t, y)‖ ≤ ε) (y : N) :
    ‖F.imaginaryPairs.cylinder.deriv 0 h.isConnection.pair (t, y) +
      S.hessian hX (h.isConnection.isSmooth_pair.path t) y‖ₑ ≤ (48 + 2 * S.bound : ℝ≥0) * ε *
        (‖a (t, y)‖ₑ + S.majorant.toFun (fun z => ‖a (t, z)‖ₑ) y) := by
  set M := S.majorant.toFun (fun z => ‖a (t, z)‖ₑ) y
  have hB : F.IsConnection (timeSlice A t) := hA.isConnectionPath_timeSlice.isConnection t
  have hb : F.IsConnection (timeSlice a t) :=
    h.isConnection.isConnectionPath_timeSlice.isConnection t
  have hm : S.majorant.toFun (fun z => ‖timeSlice a t z‖ₑ) y ≤ M :=
    S.majorant.mono (fun z => enorm_le_iff_norm_le.2 (norm_tailForm_le (a (t, z)))) y
  have hm' : M ≤ ε * S.bound := S.majorant_le (fun z => enorm_le_coe.2 (hε z).2) y
  have h1 : ‖S.toFun (timeSlice A t + timeSlice a t) y - S.toFun (timeSlice A t) y -
      S.deriv (timeSlice A t) (timeSlice a t) y‖ₑ ≤ ε * S.bound * M :=
    (S.enorm_toFun_add_sub_sub_le hB hb y).trans
      ((sq _).trans_le (mul_le_mul' (hm.trans hm') hm))
  have h2 : ‖S.deriv (timeSlice A t) (timeSlice a t) y - S.deriv X (timeSlice a t) y‖ₑ ≤
      ε * S.bound * M := by
    have h3 := S.enorm_deriv_sub_le y hX hb (hB.sub hX)
    rw [add_sub_cancel] at h3
    refine h3.trans (mul_le_mul' (S.majorant_le (fun z => enorm_le_coe.2 ?_) y) hm)
    exact (norm_tailForm_le (A (t, z) - headForm 3 ℍ[ℝ] (X z))).trans (hε z).1
  have h3 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (a (t, y)) +
      (1 / 2 : ℝ) • formBracket (a (t, y)) (a (t, y))‖ₑ ≤ (48 * ε : ℝ≥0) * ‖a (t, y)‖ₑ := by
    have h4 := mul_le_mul_of_nonneg_right (hε y).1 (norm_nonneg (a (t, y)))
    have h5 := mul_le_mul_of_nonneg_right (hε y).2 (norm_nonneg (a (t, y)))
    have h6 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (a (t, y)) +
        (1 / 2 : ℝ) • formBracket (a (t, y)) (a (t, y))‖ ≤ 48 * ε * ‖a (t, y)‖ := by
      refine (norm_add_le_of_le (norm_formBracket_le _ _) ((norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_left (norm_formBracket_le _ _) (norm_nonneg _)))).trans ?_
      rw [Real.norm_of_nonneg (by norm_num)]
      linarith
    have h7 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (a (t, y)) +
        (1 / 2 : ℝ) • formBracket (a (t, y)) (a (t, y))‖₊ ≤ 48 * ε * ‖a (t, y)‖₊ := h6
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h7
  have h4 := (enorm_add_le _ _).trans (add_le_add h1 h2)
  rw [sub_add_sub_cancel] at h4
  have h5 := (consForm 3 ℍ[ℝ]).norm_map (F.imaginaryPairs.cylinder.deriv 0 h.isConnection.pair
    (t, y) + S.hessian hX (h.isConnection.isSmooth_pair.path t) y).1
  rw [h.consForm_deriv_add_hessian hX (t, y), norm_neg] at h5
  refine (enorm_eq_iff_norm_eq.2 h5.symm).trans_le ((enorm_add_le _ _).trans
    ((add_le_add h3 ((enorm_eq_iff_norm_eq.2 (norm_headForm _)).trans_le h4)).trans ?_))
  push_cast
  calc _ = 48 * ε * ‖a (t, y)‖ₑ + 2 * S.bound * ε * M := by ring
    _ ≤ (48 + 2 * S.bound) * ε * ‖a (t, y)‖ₑ + (48 + 2 * S.bound) * ε * M := by
      gcongr
      exacts [le_self_add, le_add_self]
    _ = _ := by ring

end SliceTerm.IsNearSolution

/-- Bounds by the averages of a slice term hold in `L²`. -/
theorem SliceTerm.norm_le_of_enorm_le (S : SliceTerm F) {v u : SmoothSection F.imaginaryPairs}
    {K : ℝ≥0} (h : ∀ x, ‖v x‖ₑ ≤ K * (‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x)) :
    ‖v‖ ≤ K * (1 + S.majorant.bound) * ‖u‖ := by
  have hu : Measurable fun y => ‖u y‖ₑ := by
    simpa only [← ofReal_norm] using u.isSmooth.continuous_norm.measurable.ennreal_ofReal
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := T.volume) (c := K) (f := v)
    (g := fun x => ‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x) (.of_forall fun x => by
      rw [enorm_eq_self]
      exact h x) 2
  have h2 := (eLpNorm_enorm u).trans u.eLpNorm_eq
  have h3 := (eLpNorm_add_le hu.aestronglyMeasurable (S.majorant.measurable hu).aestronglyMeasurable
    one_le_two).trans (add_le_add h2.le ((S.majorant.eLpNorm_le hu one_le_two).trans_eq
      (congrArg _ h2)))
  have h4 := v.eLpNorm_eq.symm.trans_le (h1.trans (mul_le_mul_right h3 _))
  simp only [enorm_eq_nnnorm] at h4
  have h5 : ‖v‖₊ ≤ K * (‖u‖₊ + S.majorant.bound * ‖u‖₊) := by exact_mod_cast h4
  exact (h5.trans_eq (by ring) : ‖v‖₊ ≤ K * (1 + S.majorant.bound) * ‖u‖₊)

/-- The deformation operator on a solution in the supremum norm. -/
theorem SliceTerm.IsNearSolution.norm_deformation_le (h : S.IsNearSolution A a)
    (hA : F.cylinder.IsConnection A) (hX : F.IsConnection X) {t : ℝ} {m : ℝ≥0}
    (h1 : ∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ 1 ∧ ‖a (t, y)‖ ≤ 1)
    (hm : ∀ y, ‖a (t, y)‖ ≤ m) (y : N) : ‖F.cylinder.deformation (pathForm fun _ => X) a (t, y)‖ ≤
      ((48 + 2 * S.bound) * (1 + S.bound) + S.bound) * m := by
  have ha := h.isConnection
  set u := ha.isSmooth_pair.path t
  have h2 : ‖F.imaginaryPairs.cylinder.deriv 0 ha.pair (t, y) + S.hessian hX u y‖₊ ≤
      (48 + 2 * S.bound) * (m + m * S.bound) := by
    have h3 := (h.enorm_deriv_add_hessian_le hA hX (ε := 1) (by simpa using h1) y).trans
      (mul_le_mul_right (add_le_add (enorm_le_coe.2 (hm y))
        (S.majorant_le (fun z => enorm_le_coe.2 (hm z)) y)) _)
    simp only [enorm_eq_nnnorm] at h3
    rw [← mul_one (48 + 2 * S.bound)]
    exact_mod_cast h3
  have h3 : ‖S.deriv X (timeSlice a t) y‖ ≤ S.bound * m :=
    S.norm_deriv_le hX (ha.isConnectionPath_timeSlice.isConnection t)
      (fun z => (norm_tailForm_le (a (t, z))).trans (hm z)) y
  rw [← ha.consForm_deriv_add_hessian hX.1, LinearIsometryEquiv.norm_map]
  have h4 : (F.imaginaryPairs.cylinder.deriv 0 ha.pair (t, y) + F.hessian hX.1 u y).1 =
      (F.imaginaryPairs.cylinder.deriv 0 ha.pair (t, y) + S.hessian hX u y).1 -
        WithLp.toLp 2 (0, S.deriv X (timeSlice a t) y) := eq_sub_of_add_eq (add_assoc _ _ _)
  have h5 : ‖(F.imaginaryPairs.cylinder.deriv 0 ha.pair (t, y) + S.hessian hX u y).1‖ ≤
    ((48 + 2 * S.bound) * (m + m * S.bound) : ℝ≥0) := h2
  have h6 := (congrArg norm h4).trans_le (norm_sub_le_of_le h5
    ((WithLp.norm_toLp_snd 2 _ _ _).trans_le h3))
  push_cast at h6
  exact h6.trans_eq (by ring)

/-- **Solutions are bounded by their norm in `L²`** over a strip. -/
theorem SliceTerm.exists_norm_le_of_integral_le (S : SliceTerm F) (hX : F.IsConnection X) : ∃ C > 0,
    ∀ (A a : ℝ × N → FormSpace) (t e : ℝ), F.cylinder.IsConnection A → S.IsNearSolution A a →
      (∀ p : ℝ × N, |p.1 - t| < 1 → ‖A p - headForm 3 ℍ[ℝ] (X p.2)‖ ≤ 1 ∧ ‖a p‖ ≤ 1) → 0 ≤ e →
        ∫ p in Ioo (t - 1) (t + 1) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume ≤ e ^ 2 →
          ∀ y, ‖a (t, y)‖ ≤ C * e := by
  obtain ⟨C₀, hC₀, hstrip⟩ := MetricBundle.exists_norm_le_strip T ℍ[ℝ]
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖F.starCurvature X x‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
      (QuaternionBundle.isConnection_starCurvature hX).1.continuous_norm.continuousOn
    exact ⟨|K|, abs_nonneg K, fun x =>
      (by simpa using hK x (mem_univ x) : _ ≤ K).trans (le_abs_self K)⟩
  set b : ℝ := (S.bound : ℝ)
  have hb : 0 ≤ b := S.bound.2
  set K₁ : ℝ := 1 + ((48 + 2 * b) * (1 + b) + b)
  have hK₁ : 1 ≤ K₁ := le_add_of_nonneg_right (by positivity)
  obtain ⟨ε, hε, C, hC, h⟩ := exists_le_of_strip (N := N) (C := C₀ * (1 + 2 * K) * K₁)
    (by positivity)
  refine ⟨C + ε⁻¹, by positivity, fun A a t e hA ha h1 he hint y => ?_⟩
  rcases le_or_gt e ε with heε | heε
  swap
  · have h2 := (h1 (t, y) (by simp)).2
    have h3 : 1 ≤ ε⁻¹ * e := by
      rw [← inv_mul_cancel₀ hε.ne']
      gcongr
    rw [add_mul]
    exact h2.trans (h3.trans (le_add_of_nonneg_left (by positivity)))
  refine (h (fun p => ‖a p‖) t e ha.isConnection.1.continuous_norm (fun p => norm_nonneg _) he heε
    (fun s r m y hr hsr hm => ?_) t y (by simp)).trans ?_
  swap
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hr1 : r ≤ 1 := by linarith [abs_nonneg (s - t)]
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (s, y) (by simpa))
  have h2 := hstrip (F.cylinder.recentre hX.path.isConnection_pathForm.1).toMetricBundle a s r
    (2 * K) (K₁ * m) ha.isConnection.1 hr hr1 (fun p hp => ⟨fun i j => ?_, ?_, ?_⟩) y
  · have h3 : Continuous fun p => ‖a p‖ ^ 2 := ha.isConnection.1.continuous_norm.pow 2
    have hsr' := abs_le.1 (show |s - t| ≤ 1 - r by linarith)
    have h4 : √(∫ p in Ioo (s - r) (s + r) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume) ≤ e := by
      refine Real.sqrt_le_iff.2 ⟨he, (setIntegral_mono_set ?_ (ae_of_all _ fun p => sq_nonneg _)
        (.of_forall (prod_mono_left (Ioo_subset_Ioo ?_ ?_)))).trans hint⟩
      · exact (h3.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
          (prod_mono_left Ioo_subset_Icc_self)
      all_goals linarith
    have h5 : r ^ 2 ≤ r := by nlinarith
    have h6 : 1 ≤ (1 + 2 * K) * K₁ := one_le_mul_of_one_le_of_one_le (by linarith) hK₁
    calc ‖a (s, y)‖ ≤ C₀ * ((r + r * (2 * K)) * (K₁ * m) + (r ^ 2)⁻¹ * e) := by
          refine h2.trans ?_
          gcongr
      _ = C₀ * ((1 + 2 * K) * K₁ * (r * m) + 1 * ((r ^ 2)⁻¹ * e)) := by ring
      _ ≤ C₀ * ((1 + 2 * K) * K₁ * ((r + r ^ 2 * m) * m) +
          (1 + 2 * K) * K₁ * ((r ^ 2)⁻¹ * e)) := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · have h3 := hX.path.norm_curvature_le p.1 p.2 i j
    rw [show pathVelocity (fun _ => X) p.1 p.2 = 0 from deriv_const _ _, norm_zero, zero_add] at h3
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    rw [QuaternionBundle.curvatureMap_recentre, Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul, mul_assoc]
    gcongr
    exact h3.trans (hK p.2)
  · exact (hm p hp).trans (le_mul_of_one_le_left hm0 hK₁)
  · rw [QuaternionBundle.sum_valueSymbol_recentre]
    lift m to ℝ≥0 using hm0
    have hp1 : |p.1 - t| < 1 := by linarith [abs_sub_le p.1 s t]
    refine (ha.norm_deformation_le hA hX (t := p.1) (fun z => h1 (p.1, z) hp1)
      (fun z => hm (p.1, z) hp) p.2).trans ?_
    gcongr
    exact le_add_of_nonneg_left zero_le_one

/-- The square of a one-form over a cylinder as an integral over the line. -/
theorem QuaternionBundle.IsConnection.setIntegral_norm_sq (ha : F.cylinder.IsConnection a)
    (h : MemLp a 2 T.cylinder.volume) :
    Integrable (fun t => ‖ha.isSmooth_pair.path t‖ ^ 2) ∧ ∀ s : Set ℝ,
      ∫ p in s ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume = ∫ t in s, ‖ha.isSmooth_pair.path t‖ ^ 2 := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have h1 (t : ℝ) : ‖ha.isSmooth_pair.path t‖ ^ 2 = ∫ y, ‖a (t, y)‖ ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (.of_forall fun y => congrArg (· ^ 2) (ha.norm_pair (t, y)))
  have h2 := h.integrable_norm_pow two_ne_zero
  rw [T.volume_cylinder] at h2 ⊢
  refine ⟨by simpa only [h1] using h2.integral_prod_left, fun s => ?_⟩
  simp only [h1]
  rw [setIntegral_prod _ h2.integrableOn, Measure.restrict_univ]

/-- The error of the linear equation in `L²`. -/
theorem SliceTerm.IsNearSolution.norm_path_le (h : S.IsNearSolution A a)
    (hA : F.cylinder.IsConnection A) (hX : F.IsConnection X) {t : ℝ} {ε : ℝ≥0}
    (hε : ∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ ε ∧ ‖a (t, y)‖ ≤ ε) :
    ‖h.isConnection.isSmooth_pair.cylinder_deriv_zero.path t +
      S.hessian hX (h.isConnection.isSmooth_pair.path t)‖ ≤ (48 + 2 * S.bound) * ε *
        (1 + S.majorant.bound) * ‖h.isConnection.isSmooth_pair.path t‖ := by
  have h1 := S.norm_le_of_enorm_le (K := (48 + 2 * S.bound) * ε)
    (v := h.isConnection.isSmooth_pair.cylinder_deriv_zero.path t +
      S.hessian hX (h.isConnection.isSmooth_pair.path t)) (u := h.isConnection.isSmooth_pair.path t)
    fun y => by
      have h2 (z : N) : ‖h.isConnection.isSmooth_pair.path t z‖ₑ = ‖a (t, z)‖ₑ :=
        enorm_eq_iff_norm_eq.2 (h.isConnection.norm_pair (t, z))
      simp only [h2]
      rw [ENNReal.coe_mul]
      exact h.enorm_deriv_add_hessian_le hA hX hε y
  exact_mod_cast h1

/-- The decay at one end of the cylinder. -/
private theorem SliceTerm.exists_exp_decay_at (S : SliceTerm F) (hX : F.IsConnection X) {c : ℝ}
    (hc : 0 < c) (hgap : ∀ u, c * ‖u‖ ≤ ‖S.hessian hX u‖) {ε : ℝ≥0} (hε1 : (ε : ℝ) ≤ 1)
    (hε : (48 + 2 * S.bound) * ε * (1 + S.majorant.bound) ≤ c / 4) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ C : ℝ, ∀ (A a : ℝ × N → FormSpace) (R : ℝ), F.cylinder.IsConnection A →
      S.IsNearSolution A a → (∀ p : ℝ × N, R < σ * p.1 →
        ‖A p - headForm 3 ℍ[ℝ] (X p.2)‖ ≤ ε ∧ ‖a p‖ ≤ ε) → eLpNorm a 2 T.cylinder.volume ≤ 1 →
          ∀ p : ℝ × N, R < σ * p.1 → ‖a p‖ ≤ C * Real.exp (-(c / 4) * (σ * p.1 - R)) := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hn : IsNormalPair (σ • S.hessian hX) (σ • S.hessian hX) c := by
    refine isNormalPair_of_isSymmetric ?_ fun v => ?_
    · intro v w
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        S.isSymmetric_hessian hX]
    · rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      exact hgap v
  obtain ⟨C₁, h1⟩ := hn.exists_integral_le_exp hc
  obtain ⟨C₂, hC₂, h2⟩ := S.exists_norm_le_of_integral_le hX
  refine ⟨C₂ * √|C₁| * Real.exp (c / 4) + Real.exp (c / 2), fun A a R hA ha hAX h3 p hp => ?_⟩
  rcases le_or_gt (σ * p.1) (R + 2) with h4 | h4
  · have h5 : 1 ≤ Real.exp (c / 2) * Real.exp (-(c / 4) * (σ * p.1 - R)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    rw [add_mul]
    exact ((hAX p hp).2.trans (hε1.trans h5)).trans (le_add_of_nonneg_left (by positivity))
  have hu := ha.isConnection.isSmooth_pair
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ2
  have hmp : MeasurePreserving (fun s : ℝ => σ * s) volume volume :=
    ⟨measurable_const_mul σ, by
      rw [Real.map_volume_mul_left hσ0, abs_inv, hσ, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hme : MeasurableEmbedding fun s : ℝ => σ * s := measurableEmbedding_mulLeft₀ hσ0
  have hm : MemLp a 2 T.cylinder.volume :=
    ⟨ha.isConnection.1.stronglyMeasurable.aestronglyMeasurable, h3.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hi, hint⟩ := ha.isConnection.setIntegral_norm_sq hm
  have hi' : Integrable fun s => ‖hu.path (σ * s)‖ ^ 2 := (hmp.integrable_comp_emb hme).2 hi
  have hH : F.imaginaryPairs.cylinder.IsSmooth fun p => S.hessian hX (hu.path p.1) p.2 :=
    (QuaternionBundle.isSmooth_hessian_path hX.1 hu).add (S.isSmooth_hessianTerm_path hX hu)
  have hHc : Continuous fun s => (σ • S.hessian hX) (hu.path (σ * s)) :=
    (hH.continuous_path.comp (continuous_const_mul σ)).const_smul σ
  have h5 := h1 (fun s => hu.path (σ * s)) (fun s => σ • hu.cylinder_deriv_zero.path (σ * s)) R
    (fun s => (hu.hasDerivAt_path (σ * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul σ))
    ((hu.cylinder_deriv_zero.continuous_path.comp (continuous_const_mul σ)).const_smul σ) hHc hHc
    (fun s hs => ?_) hi'.integrableOn (σ * p.1 - 1) (by linarith)
  swap
  · rw [LinearMap.smul_apply, ← smul_add, norm_smul, Real.norm_eq_abs, hσ, one_mul]
    refine (ha.norm_path_le hA hX fun y => hAX (σ * s, y) ?_).trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
    rwa [← mul_assoc, hσ2, one_mul]
  have h6 : ∫ t, ‖hu.path t‖ ^ 2 ≤ 1 := by
    have h7 := hint univ
    rw [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ,
      ← PropertyP.norm_sq_eq_integral hm.coeFn_toLp, Lp.norm_toLp] at h7
    rw [← h7]
    exact pow_le_one₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h3))
  have h7 : ∫ s in Ioi R, ‖hu.path (σ * s)‖ ^ 2 ≤ 1 :=
    (setIntegral_le_integral hi' (.of_forall fun s => sq_nonneg _)).trans
      ((hmp.integral_comp hme fun t => ‖hu.path t‖ ^ 2).trans_le h6)
  have hq {t : ℝ} (ht : |t - p.1| < 1) : σ * p.1 - 1 < σ * t := by
    have h8 := (abs_lt.1 ((abs_mul σ (t - p.1)).trans_lt (by rwa [hσ, one_mul]))).1
    linarith
  have h8 := h2 A a p.1 (√|C₁| * Real.exp (-(c / 4) * (σ * p.1 - 1 - R))) hA ha (fun q hq' => ?_)
    (by positivity) ?_ p.2
  · refine h8.trans ?_
    have h9 : Real.exp (-(c / 4) * (σ * p.1 - 1 - R)) =
        Real.exp (c / 4) * Real.exp (-(c / 4) * (σ * p.1 - R)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h9, add_mul, ← mul_assoc, ← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have h9 := hAX q (by linarith [hq hq'])
    exact ⟨h9.1.trans hε1, h9.2.trans hε1⟩
  · rw [hint, ← hmp.setIntegral_preimage_emb hme]
    refine (setIntegral_mono_set hi'.integrableOn (.of_forall fun s => sq_nonneg _)
      (LE.le.eventuallyLE fun s hs => ?_)).trans (h5.trans ?_)
    · have h9 := hq (t := σ * s) (by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2])
      rwa [← mul_assoc, hσ2, one_mul] at h9
    · rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← Real.exp_nat_mul]
      have h9 : ((2 : ℕ) : ℝ) * (-(c / 4) * (σ * p.1 - 1 - R)) = -(c / 2) * (σ * p.1 - 1 - R) := by
        push_cast
        ring
      rw [h9]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁)
        (Real.exp_pos _).le) (integral_nonneg fun s => sq_nonneg _)).trans ?_
      exact mul_le_of_le_one_right (by positivity) h7

/-- **Solutions near a connection decay exponentially**, if its extended Hessian has no kernel. -/
theorem SliceTerm.exists_exp_decay_of_isNearSolution (S : SliceTerm F) (hX : F.IsConnection X)
    (hker : ∀ v, S.hessian hX v = 0 → v = 0) :
    ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, ∀ (A a : ℝ × N → FormSpace) (σ R : ℝ), |σ| = 1 →
      F.cylinder.IsConnection A → S.IsNearSolution A a →
      (∀ p : ℝ × N, R < σ * p.1 → ‖A p - headForm 3 ℍ[ℝ] (X p.2)‖ ≤ η ∧ ‖a p‖ ≤ η) →
      eLpNorm a 2 T.cylinder.volume ≤ 1 → ∀ p : ℝ × N, R < σ * p.1 →
        ‖a p‖ ≤ C * Real.exp (-δ * (σ * p.1 - R)) := by
  obtain ⟨-, c, hc, hgap⟩ := (S.solvableOperator_hessian hX).exists_gap hker
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (48 + 2 * S.bound) * ε * (1 + S.majorant.bound) ≤ c / 4 := by
    set K : ℝ := (48 + 2 * S.bound) * (1 + S.majorant.bound)
    have hK : 0 < K := by positivity
    refine ⟨min 1 (c / 4 / K), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    rw [mul_right_comm, ← le_div_iff₀' hK]
    exact min_le_right _ _
  lift ε to ℝ≥0 using hε0.le
  obtain ⟨C₁, h1⟩ := S.exists_exp_decay_at hX hc hgap hε1 hε abs_one
  obtain ⟨C₂, h2⟩ := S.exists_exp_decay_at hX hc hgap hε1 hε (σ := -1) (by simp)
  refine ⟨ε, hε0, c / 4, by positivity, max C₁ C₂, fun A a σ R hσ hA ha hAX h3 p hp => ?_⟩
  obtain rfl | rfl := eq_or_eq_neg_of_abs_eq hσ
  · exact (h1 A a R hA ha hAX h3 p hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (h2 A a R hA ha hAX h3 p hp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end FurtherProofs.InstantonKnot
