/-
Products of sections over a cylinder with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize

/-!
# Functions of the time as weights

Over a cylinder the direction of the line is parallel.  So the derivatives of the product of a
section with a function of the time are bounded by those of the section, if the derivatives of the
function are bounded.

## Main definition

* `FurtherProofs.InstantonKnot.timeForm`: a vector as a form in the direction of the line.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_timeForm`: it is parallel.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_orderSize_smul_le`: the derivatives of the
  product.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

/-- A vector as a form in the direction of the line. -/
def timeForm (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V →ₗ[ℝ] PiLp 2 fun _ : Fin (n + 1) => V where
  toFun v := toLp 2 fun i => if i = 0 then v else 0
  map_add' v w := PiLp.ext fun i => by
    rw [PiLp.add_apply]
    dsimp only
    split_ifs <;> simp
  map_smul' c v := PiLp.ext fun i => by
    rw [PiLp.smul_apply]
    dsimp only
    split_ifs <;> simp

theorem timeForm_apply {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V)
    (i : Fin (n + 1)) : timeForm n V v i = if i = 0 then v else 0 := rfl

theorem norm_timeForm {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ‖timeForm n V v‖ = ‖v‖ := by
  rw [← PiLp.norm_single 2 (fun _ : Fin (n + 1) => V) 0 v]
  exact congrArg norm (PiLp.ext fun i => (PiLp.single_apply _ _ _ _ _).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The direction of the line is parallel.** -/
theorem MetricBundle.isParallel_timeForm (F : MetricBundle T.cylinder V) :
    IsParallel F F.forms (timeForm n V) where
  turn {k p} _ v := PiLp.ext fun i => by
    rw [forms_turn_apply, Finset.sum_eq_single 0 (fun j _ hj => by
      rw [timeForm_apply, if_neg hj, map_zero, smul_zero]) (by simp), timeForm_apply, if_pos rfl,
      timeForm_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact one_smul ℝ _
    · exact zero_smul ℝ _
  form {k p} hk i v := PiLp.ext fun j => by
    rw [forms_form_apply, Finset.sum_eq_single 0 (fun m _ hm => by
      rw [timeForm_apply, if_neg hm, smul_zero]) (by simp), T.cylinder_connection_right_zero hk,
      zero_smul, sub_zero, timeForm_apply, timeForm_apply]
    split_ifs
    · rfl
    · exact map_zero _

/-- **The derivatives of the product** of a section with a function of the time. -/
theorem MetricFrame.exists_orderSize_smul_le (T : MetricFrame I N n) (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ k, ∃ C, ∀ t, |iteratedDeriv k φ t| ≤ C) :
    ∃ C : ℝ≥0, ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (F : MetricBundle T.cylinder V) (f : ℝ × N → V), F.IsSmooth f →
        ∀ p, F.orderSize m (fun q => φ q.1 • f q) p ≤ C * F.orderSize m f p := by
  have h0 {ψ : ℝ → ℝ} (hψ : ∃ C, ∀ t, |iteratedDeriv 0 ψ t| ≤ C) :
      ∃ C : ℝ≥0, ∀ t, ‖ψ t‖ₑ ≤ C := by
    obtain ⟨C, hC⟩ := hψ
    refine ⟨C.toNNReal, fun t => ?_⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC t)
  obtain ⟨C₀, hC₀⟩ := h0 (hφ' 0)
  induction m generalizing φ C₀ with
  | zero =>
    refine ⟨C₀, fun V _ _ _ F f _ p => ?_⟩
    rw [MetricBundle.orderSize_zero, MetricBundle.orderSize_zero, enorm_smul]
    exact mul_le_mul' (hC₀ p.1) le_rfl
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have hd' (k : ℕ) : ∃ C, ∀ t, |iteratedDeriv k (deriv φ) t| ≤ C := by
      simpa only [iteratedDeriv_succ'] using hφ' (k + 1)
    obtain ⟨D₀, hD₀⟩ := h0 (hd' 0)
    obtain ⟨C, hC⟩ := ih hφ hφ' C₀ hC₀
    obtain ⟨D, hD⟩ := ih hd hd' D₀ hD₀
    refine ⟨C₀ + (C + D), fun V _ _ _ F f hf p => ?_⟩
    have h2 (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun q : ℝ × N => ψ q.1 :=
      hψ.contMDiff.comp contMDiff_fst
    have h1 : F.gradient (fun q => φ q.1 • f q) = fun q => φ q.1 • F.gradient f q +
        deriv φ q.1 • timeForm n V (f q) := funext fun q => by
      have h3 := (h2 φ hφ).mdifferentiableAt (x := q) (by simp)
      rw [MetricBundle.gradient_smul h3 (hf.isDiffAt q)]
      refine congrArg _ (PiLp.ext fun i => ?_)
      rw [MetricFrame.tensorDeriv_apply, PiLp.smul_apply, timeForm_apply]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact congrArg (· • f q) (frameDeriv_cylinderFrame_zero h3)
      · have h4 : frameDeriv T.frame i (fun _ => φ q.1) q.2 = 0 := frameDeriv_fun_const _ _ _ _
        refine (congrArg (· • f q) ((frameDeriv_cylinderFrame_succ h3 i).trans h4)).trans ?_
        simp
    have hg := MetricBundle.isSmooth_gradient hf
    have ht : F.forms.IsSmooth fun q => timeForm n V (f q) := F.isParallel_timeForm.isSmooth hf
    have h4 := (hD _ F.forms _ ht p).trans (mul_le_mul' le_rfl
      ((F.isParallel_timeForm.orderSize_le (fun v => (norm_timeForm v).le) m hf p).trans
        (MetricBundle.orderSize_le_orderSize (Nat.le_succ m))))
    rw [ENNReal.coe_add, ENNReal.coe_add, add_mul, add_mul, MetricBundle.orderSize_succ, h1,
      enorm_smul]
    refine add_le_add (mul_le_mul' (hC₀ p.1) (F.enorm_le_orderSize _ f p))
      ((MetricBundle.orderSize_add_le m (hg.smul (h2 φ hφ)) (ht.smul (h2 _ hd)) p).trans
        (add_le_add ((hC _ F.forms _ hg p).trans (mul_le_mul' le_rfl le_add_self)) h4))

end FurtherProofs.InstantonKnot
