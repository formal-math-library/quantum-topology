/-
The operators of a bundle which is a quotient of a trivial one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Cover

/-!
# Connections on quotients of trivial bundles

The covariant derivatives, the curvature and the gauge transformations of a quotient of a trivial
bundle are those of twisted functions on the covering.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.pull_mem_gaugeGroup_iff`,
  `FurtherProofs.InstantonKnot.TwistedCover.isGaugeEquivalent_pullForm_iff`: gauge
  transformations.
* `FurtherProofs.InstantonKnot.TwistedCover.curvature_pullForm`: the curvature in dimension three.
* `FurtherProofs.InstantonKnot.TwistedCover.covDeriv_pull`,
  `FurtherProofs.InstantonKnot.TwistedCover.covDivergence_pullForm`,
  `FurtherProofs.InstantonKnot.TwistedCover.covExtDeriv_pullForm`: covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.TwistedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {G : Type*} [Group G] [MulAction G N]

section

variable {n : ℕ} {T : MetricFrame I M n} {e : Fin n → (x : N) → TangentSpace I' x}
  {F : QuaternionBundle T} {he : IsLocalFrameOn I' E' ∞ e univ} {q : G → ℍ[ℝ]}
  (C : TwistedCover F he q) {u φ : M → ℍ[ℝ]} {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : N}

/-- **Covariant derivatives.** -/
theorem frameDeriv_pull (hφ : F.IsDiffAt φ (C.toFun x)) (i : Fin n) :
    frameDeriv e i (C.pull φ) x =
      (C.fibre x).symm (∑ l, C.turn x i l • F.deriv l φ (C.toFun x)) := by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  have h1 := h.deriv_comp i hx (φ := φ) (by rwa [hj])
  rw [hj] at h1
  refine (MetricBundle.deriv_trivial (T := MetricFrame.ofFrame he) i _ x).symm.trans (h1.trans ?_)
  simp [Ring.lie_def]

theorem norm_pull (φ : M → ℍ[ℝ]) (x : N) : ‖C.pull φ x‖ = ‖φ (C.toFun x)‖ :=
  (C.fibre x).symm.norm_map _

/-- **Gauge transformations.** -/
theorem pull_mem_gaugeGroup_iff : C.pull u ∈ PropertyP.gaugeGroup I' q ↔ u ∈ F.gaugeGroup := by
  have h1 : (∀ x, ‖u x‖ = 1) ↔ ∀ x, ‖C.pull u x‖ = 1 := by
    simp only [C.surjective.forall, norm_pull]
  have h2 (g : G) (x : N) : C.pull u (g • x) * q g = q g * C.pull u x := by
    have hq : q g ≠ 0 := norm_ne_zero_iff.1 (by simp [C.isTwist.norm_eq_one g])
    rw [C.isTwisted_pull u g x, inv_mul_cancel_right₀ hq]
  exact ⟨fun h => ⟨C.contMDiff_pull_iff.1 h.1, h1.2 h.2.1⟩,
    fun h => ⟨C.contMDiff_pull_iff.2 h.1, h1.1 h.2, h2⟩⟩

/-- **Gauge transforms.** -/
theorem pullForm_gaugeTransform (hu : F.IsSmooth u) (h0 : ∀ x, u x ≠ 0) :
    C.pullForm (F.gaugeTransform u A) =
      PropertyP.gaugeTransform e (C.pull u) (C.pullForm A) := by
  funext i x
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  have h1 := h.gaugeTransform_eq (A := A) hx (hu.isDiffAt _) (h0 _)
  simp only [hj, Pi.zero_apply, add_zero] at h1
  have h2 := congrArg (fun b : PiLp 2 fun _ : Fin n => ℍ[ℝ] => b i) h1
  refine h2.symm.trans ?_
  exact congrArg (fun v => (C.pull u x)⁻¹ * C.pullForm A i x * C.pull u x + (C.pull u x)⁻¹ * v)
    (MetricBundle.deriv_trivial (T := MetricFrame.ofFrame he) i _ x)

/-- **Gauge equivalent connections.** -/
theorem isGaugeEquivalent_pullForm_iff : PropertyP.IsGaugeEquivalent e q (C.pullForm A)
    (C.pullForm a) ↔ F.IsGaugeEquivalent A a := by
  constructor
  · rintro ⟨v, hv, h⟩
    have hv' : PropertyP.IsTwisted q v := fun g x => by
      have hq : q g ≠ 0 := norm_ne_zero_iff.1 (by simp [C.isTwist.norm_eq_one g])
      rw [← hv.2.2 g x, mul_inv_cancel_right₀ hq]
    rw [← C.pull_push hv'] at hv h
    have hu := C.pull_mem_gaugeGroup_iff.1 hv
    exact ⟨_, hu, C.pullForm_injective ((C.pullForm_gaugeTransform hu.1
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu)).trans h)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, C.pull_mem_gaugeGroup_iff.2 hu, (C.pullForm_gaugeTransform hu.1
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu)).symm⟩

/-- Covariant derivatives of sections. -/
theorem covDeriv_pull (hφ : F.IsDiffAt φ (C.toFun x)) (i : Fin n) :
    PropertyP.covDeriv e (C.pullForm A) (C.pull φ) i x = C.pullForm (F.covForm A φ) i x := by
  rw [PropertyP.covDeriv, C.frameDeriv_pull hφ, pullForm_apply, pullForm_apply, pull]
  simp only [QuaternionBundle.covForm_apply, smul_add, Finset.sum_add_distrib, map_add]
  congr 1
  simp only [Ring.lie_def, ← C.fibre_symm_mul, ← map_sub, Finset.sum_mul, Finset.mul_sum,
    smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]

/-- The bracket of two one-forms on the covering. -/
theorem lie_pullForm (A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) (i k : Fin n) :
    ⁅C.pullForm A i x, C.pullForm a k x⁆ = (C.fibre x).symm (∑ l, ∑ m,
      (C.turn x i l * C.turn x k m) • ⁅A (C.toFun x) l, a (C.toFun x) m⁆) := by
  rw [pullForm_apply, pullForm_apply, Ring.lie_def, ← C.fibre_symm_mul, ← C.fibre_symm_mul,
    ← map_sub]
  congr 1
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum,
    smul_mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The sum of the brackets of the components of two one-forms. -/
theorem sum_lie_pullForm (A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) :
    ∑ i, ⁅C.pullForm A i x, C.pullForm a i x⁆ =
      (C.fibre x).symm (∑ i, ⁅A (C.toFun x) i, a (C.toFun x) i⁆) := by
  have h1 (i l : Fin n) : ∑ k, C.turn x k i * C.turn x k l = if i = l then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem x)).1) i) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [lie_pullForm]
  rw [← map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h1]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N]

/-- **Divergences.** -/
theorem covDivergence_pullForm (ha : F.forms.IsSmoothAt a (C.toFun x)) :
    PropertyP.covDivergence he (C.pullForm A) (C.pullForm a) x =
      C.pull (F.covDivergence A a) x := by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  have h1 := h.divergence_eq (fun x _ => C.turn_mem x) hx (a := a) (by rw [hj]; exact ha.isDiffAt)
  simp only [hj, Pi.zero_apply, PiLp.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self,
    Finset.sum_const_zero, sub_zero] at h1
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h2 := (h.isSmoothAt_form hx (a := a) (by rwa [hj])).isDiffAt
  rw [hj] at h2
  have h3 : ∑ i, (frameDeriv e i (C.pullForm a i) x + frameDivergence he i x • C.pullForm a i x) =
      (C.fibre x).symm (F.divergence a (C.toFun x)) := by
    rw [← h1]
    exact (divergence_ofFrame he h2).symm
  rw [PropertyP.covDivergence, Finset.sum_add_distrib, sum_lie_pullForm, h3, ← map_add, pull,
    QuaternionBundle.covDivergence]

variable [BoundarylessManifold I M] [BoundarylessManifold I' N]

/-- The curvature on the covering. -/
theorem curvature_pullForm_eq_sum (hA : F.forms.IsSmoothAt A (C.toFun x)) (i k : Fin n) :
    PropertyP.curvature he (C.pullForm A) i k x = (C.fibre x).symm (∑ l, ∑ m,
      (C.turn x i l * C.turn x k m) • F.curvature A l m (C.toFun x)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  have h1 := h.curvature_eq (fun x _ => C.turn_mem x) hx (A := A)
    (by rw [hj]; exact hA.isDiffAt) i k
  have h2 := (h.isSmoothAt_form hx (a := A) (by rwa [hj])).isDiffAt
  simp only [hj, Pi.zero_apply, add_zero] at h1 h2
  exact (curvature_ofFrame he h2 i k).symm.trans h1

/-- The covariant exterior derivative on the covering. -/
theorem covExtDeriv_pullForm_eq_sum (hA : F.forms.IsSmoothAt A (C.toFun x))
    (ha : F.forms.IsSmoothAt a (C.toFun x)) (i k : Fin n) :
    PropertyP.covExtDeriv he (C.pullForm A) (C.pullForm a) i k x = (C.fibre x).symm (∑ l, ∑ m,
      (C.turn x i l * C.turn x k m) • F.covExtDeriv A a l m (C.toFun x)) := by
  have hA' (i : Fin n) := (C.contMDiffAt_pullForm_iff.2 hA i).mdifferentiableAt (by simp)
  have ha' (i : Fin n) := (C.contMDiffAt_pullForm_iff.2 ha i).mdifferentiableAt (by simp)
  have h1 := PropertyP.curvature_add he hA' ha' i k
  have h2 : C.pullForm A + C.pullForm a = C.pullForm fun y => A y + a y := by
    funext i y
    simp [pullForm_apply, smul_add, Finset.sum_add_distrib]
  rw [h2, C.curvature_pullForm_eq_sum (hA.add ha), C.curvature_pullForm_eq_sum hA,
    lie_pullForm] at h1
  simp only [QuaternionBundle.curvature_add hA.isDiffAt ha.isDiffAt, smul_add,
    Finset.sum_add_distrib, map_add] at h1
  exact (add_left_cancel (add_right_cancel h1)).symm

end

/-- Two-forms and one-forms under a rotation of three-space. -/
theorem sum_mul_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {f : Fin 3 → Fin 3 → V} (hf : ∀ i j, f i j = -f j i) (i : Fin 3) :
    ∑ l, ∑ m, (R (i + 1) l * R (i + 2) m) • f l m = ∑ l, R i l • f (l + 1) (l + 2) := by
  have h0 (i : Fin 3) : f i i = 0 := by
    have h := hf i i
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  simp only [Fin.sum_univ_three, eq_mul_sub_mul_of_mem hR i, h0, hf 1 0, hf 2 1, hf 0 2,
    Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  module

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [BoundarylessManifold I M]
  [BoundarylessManifold I' N] {T : MetricFrame I M 3} {e : Fin 3 → (x : N) → TangentSpace I' x}
  {F : QuaternionBundle T} {he : IsLocalFrameOn I' E' ∞ e univ} {q : G → ℍ[ℝ]}
  (C : TwistedCover F he q) {A a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : N}

/-- **The curvature** in dimension three. -/
theorem curvature_pullForm (hA : F.forms.IsSmoothAt A (C.toFun x)) (i : Fin 3) :
    PropertyP.curvature he (C.pullForm A) (i + 1) (i + 2) x =
      C.pullForm (F.starCurvature A) i x := by
  rw [C.curvature_pullForm_eq_sum hA, pullForm_apply,
    sum_mul_smul_eq (C.turn_mem x) fun i j => F.curvature_swap A i j _]
  rfl

/-- **The covariant exterior derivative** in dimension three. -/
theorem covExtDeriv_pullForm (hA : F.forms.IsSmoothAt A (C.toFun x))
    (ha : F.forms.IsSmoothAt a (C.toFun x)) (i : Fin 3) :
    PropertyP.covExtDeriv he (C.pullForm A) (C.pullForm a) (i + 1) (i + 2) x =
      C.pullForm (fun y => WithLp.toLp 2 fun i => F.covExtDeriv A a (i + 1) (i + 2) y) i x := by
  rw [C.covExtDeriv_pullForm_eq_sum hA ha, pullForm_apply, sum_mul_smul_eq (C.turn_mem x)]
  intro i j
  simp only [QuaternionBundle.covExtDeriv, MetricBundle.extDeriv]
  abel

end FurtherProofs.InstantonKnot.TwistedCover
