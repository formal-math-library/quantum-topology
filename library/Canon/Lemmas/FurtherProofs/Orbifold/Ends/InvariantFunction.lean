/-
Bounded functions of the connections over orbifolds of dimension three.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform

/-!
# Bounded functions of connections

Let the gradient of a function of the connections over an orbifold of dimension three be compatible
with the gauge transformations.  Then a gauge transformation changes the function by the same number
at all connections, so that its powers change it by the multiples of this number.  So the function
is invariant if it is bounded.

## Main result

* `FurtherProofs.Orbifold.SliceField.apply_gaugeTransform`
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm conjForm_smul)

noncomputable section

namespace FurtherProofs.Orbifold.SliceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (P : SliceField F)
  {φ : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℝ} {C : ℝ} {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {u : N → ℍ[ℝ]}

omit [T2Space N] in
/-- The field at a gauge transform. -/
private theorem toFun_gaugeTransform (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    P.toFun (F.gaugeTransform u A) = conjForm u (P.toFun A) := by
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu
  funext x
  have h1 := P.enorm_mul_sub_le x hA (hA.gaugeTransform hu) hu.1
  have h2 (y : N) : (WithLp.toLp 2 fun i => F.deriv i u y + A y i * u y -
      u y * F.gaugeTransform u A y i : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = 0 := PiLp.ext fun i => by
    rw [PiLp.toLp_apply, QuaternionBundle.gaugeTransform_apply, mul_add, mul_assoc,
      mul_inv_cancel_left₀ (h0 y), mul_inv_cancel_left₀ (h0 y), add_comm, sub_self, PiLp.zero_apply]
  have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  simp only [h2, enorm_zero, h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  refine PiLp.ext fun i => ?_
  have h4 := sub_eq_zero.1 (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1)
  show _ = (u x)⁻¹ * P.toFun A x i * u x
  rw [mul_assoc, ← h4, inv_mul_cancel_left₀ (h0 x)]

/-- **Bounded functions** whose gradient is a slice field are invariant. -/
theorem apply_gaugeTransform (hC : ∀ {A}, F.IsConnection A → |φ A| ≤ C)
    (hφ : ∀ {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ), F.IsConnectionPath A →
      HasDerivAt (fun s => φ (A s)) (∫ x, ⟪P.toFun (A t) x, _root_.deriv (fun s => A s x) t⟫
        ∂T.volume) t) (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    φ (F.gaugeTransform u A) = φ A := by
  have h1 {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.IsConnection B) :
      φ (F.gaugeTransform u B) - φ B = φ (F.gaugeTransform u A) - φ A := by
    have ha := hB.sub hA
    have h2 (s : ℝ) : F.gaugeTransform u A + s • conjForm u (B - A) =
        F.gaugeTransform u (A + s • (B - A)) := by
      rw [QuaternionBundle.gaugeTransform_add, conjForm_smul]
    have h3 (s : ℝ) : HasDerivAt (fun s : ℝ =>
        φ (F.gaugeTransform u A + s • conjForm u (B - A)) - φ (A + s • (B - A))) 0 s := by
      refine ((hφ s ((hA.gaugeTransform hu).line (ha.conjForm hu))).sub (hφ s
        (hA.line ha))).congr_deriv (sub_eq_zero.2 (integral_congr_ae (ae_of_all _ fun x => ?_)))
      have h4 (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
          _root_.deriv (fun s : ℝ => (A + s • a) x) s = a x := by
        simpa using (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv
      simp only [h4]
      rw [h2, P.toFun_gaugeTransform ((hA.line ha).isConnection s) hu, PiLp.inner_apply,
        PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => PropertyP.inner_conj (hu.2 x) _ _
    have h4 := h2 1
    rw [one_smul, one_smul, add_sub_cancel] at h4
    simpa [h4] using is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt)
      (fun s => (h3 s).deriv) 1 0
  have h2 (n : ℕ) : F.IsConnection ((F.gaugeTransform u)^[n] A) ∧
      φ ((F.gaugeTransform u)^[n] A) - φ A = n * (φ (F.gaugeTransform u A) - φ A) := by
    induction n with
    | zero => exact ⟨hA, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_one_mul, ← ih.2, ← h1 ih.1]
      exact ⟨ih.1.gaugeTransform hu, by ring⟩
  by_contra h3
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / |φ (F.gaugeTransform u A) - φ A|)
  rw [div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 h3))] at hn
  have h4 := congrArg abs (h2 n).2
  rw [abs_mul, Nat.abs_cast] at h4
  linarith [abs_sub (φ ((F.gaugeTransform u)^[n] A)) (φ A), hC hA, hC (h2 n).1]

end FurtherProofs.Orbifold.SliceField
