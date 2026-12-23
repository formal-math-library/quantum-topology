/-
The integral of the product of a closed form with the pairing of two tangent vectors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IntegralForm

/-!
# The pairing of tangent vectors through a closed form

A closed form `β` of degree `n - 2` on a manifold of dimension `n` pairs two tangent vectors `b` and
`c` at a connection: the value is the integral of `β ∧ ⟪b ∧ c⟫`.  This is a closed two-form on the
space of connections.

## Main definitions

* `FurtherProofs.InstantonKnot.pairForm T β`: the two-form.
* `FurtherProofs.InstantonKnot.pairPrimitive T β`: a one-form with twice this exterior derivative.

## Main results

* `FurtherProofs.InstantonKnot.pairForm_apply`: its values.
* `FurtherProofs.InstantonKnot.isExtDeriv_pairForm`: it is closed.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value at `x` of the component `i` of a one-form. -/
def componentAt {M : Type*} {n : ℕ} (x : M) (i : Fin n) :
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ LinearMap.proj x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

variable {n : ℕ} (T : MetricFrame I M n)
  (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)

/-- The integral of the product of `β` with `⟪b ∧ c⟫`. -/
def pairForm : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 :=
  .integral T.volume fun x _ => alternate <| (1 / 2 : ℝ) • ∑ i, ∑ j,
    β x i j • (innerₗ ℍ[ℝ]).compl₁₂ (componentAt x i) (componentAt x j)

/-- The pairing of a connection with a tangent vector. -/
def pairPrimitive : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1 :=
  .ofLinear fun A => linearIntegral T.volume ∘ₗ
    LinearMap.pi fun x => ∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (A x i) ∘ₗ componentAt x j

variable {T β} {F : QuaternionBundle T} {b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  [BoundarylessManifold I M] [T2Space M]

/-- The pairing of two one-forms. -/
theorem integrable_pair (hβ : IsClosedBivector T β) (hb : F.forms.IsSmooth b)
    (hc : F.forms.IsSmooth c) :
    Integrable (fun x => ∑ i, ∑ j, β x i j * ⟪b x i, c x j⟫) T.volume := by
  have h := hβ.integrable (F.isParallelPairing_innerForm.flip.forms.isSmooth hc hb)
  exact h

omit [MeasurableSpace E] [MeasurableSpace M] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] in
theorem sum_pair_swap (hβ : IsClosedBivector T β) (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    ∑ i, ∑ j, β x i j * ⟪c x i, b x j⟫ = -∑ i, ∑ j, β x i j * ⟪b x i, c x j⟫ := by
  rw [← hβ.sum_mul_swap x fun i j => ⟪b x i, c x j⟫]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (real_inner_comm _ _)

theorem pairForm_apply (hβ : IsClosedBivector T β) (hb : F.forms.IsSmooth b)
    (hc : F.forms.IsSmooth c) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : pairForm T β A ![b, c] =
      ∫ x, ∑ i, ∑ j, β x i j * ⟪b x i, c x j⟫ ∂T.volume := by
  have h1 (x : M) : (alternate <| (1 / 2 : ℝ) • ∑ i, ∑ j,
      β x i j • (innerₗ ℍ[ℝ]).compl₁₂ (componentAt x i) (componentAt x j)) ![b, c] =
        ∑ i, ∑ j, β x i j * ⟪b x i, c x j⟫ := by
    have h2 (v w : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ((1 / 2 : ℝ) • ∑ i, ∑ j,
        β x i j • (innerₗ ℍ[ℝ]).compl₁₂ (componentAt x i) (componentAt x j)) v w =
          (1 / 2) * ∑ i, ∑ j, β x i j * ⟪v x i, w x j⟫ := by
      simp [componentAt]
    rw [alternate_apply, h2, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sum_pair_swap hβ b c]
    ring
  have h := integrable_pair hβ hb hc
  rw [← funext h1] at h
  exact (SectionForm.integral_apply h).trans (integral_congr_ae (ae_of_all _ h1))

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {B C : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

theorem contDiffOn_integral_pair (hβ : IsClosedBivector T β) (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hC : F.forms.IsSmoothFamily U C) : ContDiffOn ℝ ∞
      (fun p => ∫ x, ∑ i, ∑ j, β x i j * ⟪B p x i, C p x j⟫ ∂T.volume) U := by
  have h := (F.isParallelPairing_innerForm.flip.forms.isSmoothFamily hC
    hB).contDiffOn_integral_inner hU hβ.isSmooth hβ.hasCompactSupport
  simp only [inner_eq_sum_mul] at h
  exact h

theorem fderiv_integral_pair (hβ : IsClosedBivector T β) (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hC : F.forms.IsSmoothFamily U C) {p : P} (hp : p ∈ U)
    (v : P) : fderiv ℝ (fun q => ∫ x, ∑ i, ∑ j, β x i j * ⟪B q x i, C q x j⟫ ∂T.volume) p v =
      ∫ x, ∑ i, ∑ j, β x i j * ⟪fderiv ℝ (fun q => B q x) p v i, C p x j⟫ ∂T.volume +
        ∫ x, ∑ i, ∑ j, β x i j * ⟪B p x i, fderiv ℝ (fun q => C q x) p v j⟫ ∂T.volume := by
  have hq := F.isParallelPairing_innerForm.flip.forms
  have h := (hq.isSmoothFamily hC hB).fderiv_integral_inner hU hβ.isSmooth hβ.hasCompactSupport
    hp v
  have h1 (x : M) := hC.fderiv_pairing hU hB hp (mapForm n ∘ₗ (innerForm n ℍ[ℝ]).flip) v x
  simp only [h1, inner_add_right, inner_eq_sum_mul] at h
  refine h.trans ((integral_add ?_ ?_).trans (add_comm _ _))
  · exact integrable_pair hβ (hB.isSmooth hp) ((hC.fderiv hU v).isSmooth hp)
  · exact integrable_pair hβ ((hB.fderiv hU v).isSmooth hp) (hC.isSmooth hp)

end Family

theorem pairPrimitive_apply (hβ : IsClosedBivector T β) (hb : F.forms.IsSmooth b)
    (hc : F.forms.IsSmooth c) (v : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hv : v 0 = c) :
    pairPrimitive T β b v = ∫ x, ∑ i, ∑ j, β x i j * ⟪b x i, c x j⟫ ∂T.volume := by
  refine Eq.trans (congrArg (linearIntegral T.volume) (funext fun x => ?_))
    (linearIntegral_apply (integrable_pair hβ hb hc))
  rw [← hv]
  simp [componentAt]

/-- The exterior derivative of the pairing of a connection with a tangent vector. -/
theorem isExtDeriv_pairPrimitive [I.Boundaryless] (hβ : IsClosedBivector T β) :
    F.forms.IsExtDeriv univ (pairPrimitive T β) ((2 : ℝ) • pairForm T β) := by
  refine MetricBundle.isExtDeriv_ofLinear fun {P _ _ _ U B} hU hB _ => ?_
  have hd (w : P) := hB.fderiv hU w
  refine ⟨_, fun w p hp => pairPrimitive_apply hβ (hB.isSmooth hp) ((hd w).isSmooth hp)
    (fun _ => variation B p w) rfl, fun w => contDiffOn_integral_pair hβ hU hB (hd w),
    fun p hp v w => ?_⟩
  have h2 (x : M) := hB.fderiv_comm hU hp v w x
  have h3 : ((2 : ℝ) • pairForm T β) (B p) ![variation B p v, variation B p w] = 2 * _ :=
    congrArg (2 * ·) (pairForm_apply hβ ((hd v).isSmooth hp) ((hd w).isSmooth hp) (B p))
  rw [fderiv_integral_pair hβ hU hB (hd w) hp, fderiv_integral_pair hβ hU hB (hd v) hp, h3]
  simp only [h2, fun x => sum_pair_swap hβ (fun x => fderiv ℝ (fun q => B q x) p v)
    (fun x => fderiv ℝ (fun q => B q x) p w) x, integral_neg]
  ring

/-- The integral of `β ∧ ⟪b ∧ c⟫` is closed. -/
theorem isExtDeriv_pairForm [I.Boundaryless] (hβ : IsClosedBivector T β) :
    F.forms.IsExtDeriv univ (pairForm T β) 0 := by
  simpa [smul_smul] using (isExtDeriv_pairPrimitive hβ).closed.const_smul (1 / 2 : ℝ)

end FurtherProofs.InstantonKnot
