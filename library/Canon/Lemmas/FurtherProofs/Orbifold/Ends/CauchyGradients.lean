/-
The gradients of a perturbed Chern-Simons function along convergent sequences of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.CauchySections
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Gradients along convergent sequences

The gradient of a perturbed Chern-Simons function over a closed orbifold is continuous for the
topology of uniform convergence of connections with their first derivatives.  So if the gradients
along a Cauchy sequence tend to zero in `L²`, then they tend to zero uniformly.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_norm_gradient_sub_le`
* `FurtherProofs.Orbifold.SliceTerm.eventually_norm_gradient_le`
-/

open scoped ENNReal NNReal Topology Quaternion
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- One-forms with bounded components. -/
private theorem norm_le_two_mul {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {c : ℝ} (h : ∀ i, ‖v i‖ ≤ c) :
    ‖v‖ ≤ 2 * c := by
  have h0 : 0 ≤ c := (norm_nonneg _).trans (h 0)
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (by linarith)]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_
  simp
  nlinarith [sq_nonneg c]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The curvature varies by the first derivatives. -/
private theorem norm_curvature_sub_le {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (hb : F.IsConnection b) {δ K : ℝ} (hδ : 0 ≤ δ) {x : N} (hK : ‖A x‖ ≤ K)
    (h : F.forms.orderSize 1 b x ≤ ENNReal.ofReal δ) (i j : Fin 3) :
    ‖F.curvature (fun y => A y + b y) i j x - F.curvature A i j x‖ ≤
      (2 + 4 * K + 2 * δ) * δ := by
  have h1 : ‖b x‖ ≤ δ := by
    have h2 := (F.forms.enorm_le_orderSize 1 b x).trans h
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ] at h2
  have h2 (i j : Fin 3) : ‖F.forms.deriv i b x j‖ ≤ δ := by
    have h3 : ‖F.forms.gradient b x‖ₑ ≤ ENNReal.ofReal δ := le_add_self.trans h
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ] at h3
    exact (PiLp.norm_apply_le (F.forms.gradient b x i) j).trans
      ((PiLp.norm_apply_le (F.forms.gradient b x) i).trans h3)
  have h6 (i : Fin 3) := (PiLp.norm_apply_le (b x) i).trans h1
  have h7 (i : Fin 3) := (PiLp.norm_apply_le (A x) i).trans hK
  have h9 (i j : Fin 3) : ‖⁅A x i, b x j⁆‖ ≤ 2 * (K * δ) :=
    (PropertyP.Local.norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (h7 i) (h6 j)
      (norm_nonneg _) ((norm_nonneg _).trans hK)) two_pos.le)
  have h10 : ‖⁅b x i, b x j⁆‖ ≤ 2 * (δ * δ) :=
    (PropertyP.Local.norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (h6 i) (h6 j)
      (norm_nonneg _) hδ) two_pos.le)
  rw [QuaternionBundle.curvature_add (hA.1.isDiffAt x) (hb.1.isDiffAt x) i j, add_assoc,
    add_sub_cancel_left, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv]
  have h11 := norm_sub_le_of_le (h2 i j) (h2 j i)
  have h12 := norm_sub_le_of_le (norm_add_le_of_le h11 (h9 i j)) (h9 j i)
  refine (norm_add_le_of_le h12 h10).trans_eq ?_
  ring

/-- The gradient varies by the first derivatives. -/
private theorem norm_gradient_sub_le (hA : F.IsConnection A) (hB : F.IsConnection B) {δ K : ℝ}
    (hδ : 0 ≤ δ) (hK : ∀ x, ‖A x‖ ≤ K)
    (h : ∀ x, F.forms.orderSize 1 (B - A) x ≤ ENNReal.ofReal δ) (x : N) :
    ‖S.gradient B x - S.gradient A x‖ ≤ (2 * (2 + 4 * K + 2 * δ) + S.bound) * δ := by
  have h1 (x : N) : ‖B x - A x‖ ≤ δ := by
    have h2 := (F.forms.enorm_le_orderSize 1 (B - A) x).trans (h x)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ] at h2
  have h2 (i : Fin 3) : (S.gradient B x - S.gradient A x - (S.toFun B x - S.toFun A x)) i =
      F.curvature B (i + 1) (i + 2) x - F.curvature A (i + 1) (i + 2) x := by
    simp only [PiLp.sub_apply, gradient_apply]
    abel
  have h3 : ‖S.gradient B x - S.gradient A x - (S.toFun B x - S.toFun A x)‖ ≤
      2 * ((2 + 4 * K + 2 * δ) * δ) := norm_le_two_mul fun i => by
    have h3 := norm_curvature_sub_le hA (hB.sub hA) hδ (hK x) (h x) (i + 1) (i + 2)
    rwa [h2, ← add_sub_cancel A B]
  have h4 := norm_add_le_of_le h3 (S.norm_toFun_sub_le hB hA hδ h1 x)
  rw [sub_add_cancel] at h4
  exact h4.trans_eq (by ring)

/-- **The gradient is continuous** for uniform convergence with the first derivatives. -/
theorem exists_norm_gradient_sub_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ A B,
    F.IsConnection A → F.IsConnection B → (∀ x, ‖A x‖ ≤ K) →
      (∀ x, F.forms.orderSize 1 (B - A) x ≤ ENNReal.ofReal δ) →
        ∀ x, ‖S.gradient B x - S.gradient A x‖ ≤ ε := by
  set C := 2 * (2 + 4 * |K| + 2) + (S.bound : ℝ)
  have hC : 0 < C := by positivity
  have hδ : 0 < min 1 (ε / C) := lt_min one_pos (by positivity)
  refine ⟨_, hδ, fun A B hA hB hK h x => (S.norm_gradient_sub_le hA hB hδ.le
    (fun x => (hK x).trans (le_abs_self _)) h x).trans ?_⟩
  have h2 : 2 * (2 + 4 * |K| + 2 * min 1 (ε / C)) + S.bound ≤ C := by
    linarith [min_le_left 1 (ε / C)]
  exact (mul_le_mul h2 (min_le_right _ _) hδ.le hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')

variable [CompactSpace N] {a : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (ha : ∀ n, F.IsConnection (a n)) (h : ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
    F.forms.orderSize 1 (a p.1 - a p.2) x ≤ ENNReal.ofReal ε)
include ha h

/-- The gradients along a Cauchy sequence. -/
private theorem eventually_norm_gradient_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
    ‖S.gradient (a p.1) x - S.gradient (a p.2) x‖ ≤ ε := by
  obtain ⟨⟨n, m⟩, hnm⟩ := eventually_atTop.1 (h 1 one_pos)
  obtain ⟨K, hK⟩ := (isCompact_range (ha n).1.continuous_norm).bddAbove
  have h1 (i : ℕ) (hi : m ≤ i) (x : N) : ‖a i x‖ ≤ K + 1 := by
    have h2 := (F.forms.enorm_le_orderSize 1 (a n - a i) x).trans (hnm (n, i) ⟨le_rfl, hi⟩ x)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
    have h3 := (norm_sub_norm_le (a i x) (a n x)).trans_eq (norm_sub_rev _ _)
    have h4 : ‖a n x‖ ≤ K := hK (mem_range_self x)
    linarith [show ‖a n x - a i x‖ ≤ 1 from h2]
  obtain ⟨δ, hδ, hS⟩ := S.exists_norm_gradient_sub_le (K + 1) hε
  filter_upwards [h _ hδ, eventually_ge_atTop (0, m)] with p hp hp2
  exact hS _ _ (ha p.2) (ha p.1) (h1 _ hp2.2) hp

/-- **Gradients which tend to zero in square mean** tend to zero uniformly. -/
theorem eventually_norm_gradient_le
    (h0 : Tendsto (fun n => ∫⁻ x, ‖S.gradient (a n) x‖ₑ ^ 2 ∂T.volume) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, ‖S.gradient (a n) x‖ ≤ ε :=
  MetricBundle.eventually_norm_le (F := F.forms) (fun n => (S.isConnection_gradient (ha n)).1)
    (fun _ => S.eventually_norm_gradient_sub_le ha h) h0 hε

end FurtherProofs.Orbifold.SliceTerm
