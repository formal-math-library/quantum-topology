/-
Solutions of the perturbed equation of anti-self-duality with little energy on parts of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderLine
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.RegularSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# Regular flat connections are quiet

On a closed connected three-manifold let a slice term be the gradient of a perturbation of the
Chern-Simons function on the twisted connections.  If its critical points are flat and regular and
fall into finitely many classes, then they are a quiet system: a solution on a part of the cylinder
with little energy is exponentially close to one of them.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.isQuietSystem`: regular flat connections are quiet.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] {P : PerturbationFamily f} {π : P.Element}
  {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {x : κ → Form N}

/-- The energy of the gradient line. -/
theorem integral_l2Inner_velocity_eq {B : Fin 4 → ℝ × N → ℍ[ℝ]} {C : ℝ → Form N} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, ∀ i y, ‖formVelocity C (-t) i y‖ =
      ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖) :
    ∫ t in Icc (-b) (-a), l2Inner f (formVelocity C t) (formVelocity C t) =
      ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ
        (t, y)‖ ^ 2 ∂frameVolume f.toFun := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_comp_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
  rw [real_inner_self_eq_norm_sq, h t ht]

/-- The slice of a solution which is a gradient line `C` in the gauge `u`, where the transform of
the line by `v` is close to a critical point at which the perturbation vanishes. -/
theorem exists_isQuietSlice_of_line [T2Space N] [CompactSpace N] (π : P.Element)
    (ht : IsTwist f.toFun q) :
    ∃ D : ℝ, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (C : ℝ → Form N) (u : ℝ → N → ℍ[ℝ]) (v : N → ℍ[ℝ])
      (x : Form N) (t r c : ℝ), IsConnection (𝓡 3) q (timeSlice B t) → u t ∈ gaugeGroup (𝓡 3) q →
      v ∈ gaugeGroup (𝓡 3) q → IsConnection (𝓡 3) q x → P.gradient π x = 0 → 0 < r → |c| ≤ 1 →
      (∀ i y, selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) B i (t, y) +
        c • P.gradient π (timeSlice B t) i y = 0) →
      (∀ y, HasDerivAt (fun s => u s y) (-B 0 (t, y) * u t y) t) →
      C (-t) = gaugeTransform f.toFun (u t) (timeSlice B t) →
      (∀ i y, ‖formVelocity C (-t) i y‖ =
        ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖) →
      (∀ i y, ‖formVelocity C (-t) i y‖ ≤ r ∧
        ‖gaugeTransform f.toFun v (C (-t)) i y - x i y‖ ≤ r) →
      IsQuietSlice f.isFrame B (fun t => u t * v) x t (D * r) := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_gradient_sub_le_sup P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hKn : 0 ≤ K * P.norm π := by positivity
  refine ⟨3 * (1 + K * P.norm π), fun B C u v x t r c hB hu hv hx hx0 hr hc h0 hd hC hCv hCr => ?_⟩
  have hrD : r ≤ 3 * (1 + K * P.norm π) * r := le_mul_of_one_le_left hr.le (by linarith)
  have hw : u t * v ∈ gaugeGroup (𝓡 3) q := mul_mem hu hv
  have hq : ∀ i y, ‖gaugeTransform f.toFun (u t * v) (timeSlice B t) i y - x i y‖ ≤ r :=
    fun i y => by
      rw [gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
        (ne_zero_of_mem_gaugeGroup hu), ← hC]
      exact (hCr i y).2
  refine ⟨fun y => ?_, fun i y => (hq i y).trans hrD, fun y => ?_⟩
  · rw [Pi.mul_apply, ← mul_assoc]
    exact (hd y).mul_const (v y)
  have h1 : ∀ i, ‖P.gradient π (timeSlice B t) i y‖ ≤ K * P.norm π * r := fun i => by
    have hB' := hB.gaugeTransform ht f.isFrame hw
    have h2 := hKb π x (gaugeTransform f.toFun (u t * v) (timeSlice B t) - x) r hx.closed
      (fun i => ⟨(hB' i).1.sub (hx i).1, fun y => by simp [(hB' i).2.1 y, (hx i).2.1 y]⟩) hr hq i y
    have h3 := congrFun (congrFun (P.gradient_gaugeTransform π (mem_closed_gaugeGroup hw)
      hB.closed) i) y
    rw [add_sub_cancel, hx0, Pi.zero_apply, Pi.zero_apply, sub_zero] at h2
    refine le_of_eq_of_le ?_ h2
    refine Eq.trans ?_ (congrArg norm h3).symm
    rw [norm_mul, norm_mul, norm_star, hw.2.1, one_mul, mul_one]
  have h2 : ∀ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ
      (t, y)‖ ≤ r := fun i => (hCv i y).symm.trans_le (hCr i y).1
  have h3 : ∀ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ
      (i + 2).succ (t, y)‖ ≤ r + K * P.norm π * r := fun i => by
    have h3 := h0 i y
    rw [selfDualCurvature, selfDual, add_right_comm, add_eq_zero_iff_eq_neg'] at h3
    rw [h3, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add (h2 i) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h1 i)
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_card_nsmul _ _
    (r ^ 2 + (r + K * P.norm π * r) ^ 2) fun i _ => add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (h2 i) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2)).trans ?_⟩
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h4 : r ^ 2 ≤ (r + K * P.norm π * r) ^ 2 :=
    pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (by positivity)) 2
  nlinarith [h4]

variable {S : SliceTerm f.isFrame q}
  (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A)
include hS

variable [T2Space N] [CompactSpace N]

/-- If gradient lines with little energy are close to critical points at the times in `T' a`, then
so are solutions with little energy at the times in `T a`. -/
private theorem exists_near_of_lines (ht : IsTwist f.toFun q) (hx : ∀ k, IsConnection (𝓡 3) q (x k))
    (hx0 : ∀ k, S.toFun (x k) = 0) {α : Type*} {T T' : α → Set ℝ} {d : α → ℝ → ℝ}
    (hT : ∀ a, IsClosed (T a)) (hT' : ∀ a, T' a ⊆ T a)
    (H : ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ C, IsConnectionPath (𝓡 3) q C → ∀ a,
      (∀ t ∈ T a, formVelocity C (-t) = InstantonFloer.Closed.vectorField P π (C (-t))) →
      (∀ b c, b ≤ c → Icc b c ⊆ T a →
        ∫ t in Icc (-c) (-b), l2Inner f (formVelocity C t) (formVelocity C t) ≤ ε) →
      ∃ k, ∃ v ∈ gaugeGroup (𝓡 3) q, ∀ t ∈ T' a, ∀ i y,
        ‖formVelocity C (-t) i y‖ ≤ K * Real.exp (-δ * d a t) ∧
        ‖gaugeTransform f.toFun v (C (-t)) i y - x k i y‖ ≤ K * Real.exp (-δ * d a t)) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ B a, S.IsSlowSolution (T a) B ε → ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup (𝓡 3) q) ∧
      ∀ t ∈ T' a, IsQuietSlice f.isFrame B w (x k) t (K * Real.exp (-δ * d a t)) := by
  obtain ⟨D, hD⟩ := exists_isQuietSlice_of_line π ht
  obtain ⟨ε, hε, δ, hδ, K, hK, H⟩ := H
  refine ⟨ε, hε, δ, hδ, D * (K + 1), fun B a hB => ?_⟩
  obtain ⟨O, hO, haO, hBO⟩ := hB.exists_isConnectionOver
  have hcon : ∀ t ∈ T a, IsConnection (𝓡 3) q (timeSlice B t) := fun t ht =>
    (hBO.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => haO ht).isConnection 0
  obtain ⟨u, C, hu, hug, hC, h1⟩ := hBO.exists_gradientLine (P := P) (π := π) ht hO (hT a) haO
    fun t hts i y => by
      show _ + P.gradient π (timeSlice B t) i y = 0
      rw [hS _ (hcon t hts)]
      exact hB.eq_zero t i y hts
  obtain ⟨k, v, hv, hk⟩ := H C hC a (fun t hta => (h1 t hta).2.2.1) fun b c hbc hbcT =>
    (integral_l2Inner_velocity_eq hbc fun t ht => (h1 t (hbcT ht)).2.2.2).trans_le
      (hB.integral_le b c hbc hbcT)
  have hw : IsSmoothFamily fun t => u t * v := isSmoothFamily_mul hu (hv.1.comp contMDiff_snd)
  refine ⟨k, fun t => u t * v, hw, fun t => mul_mem (hug t) hv, fun t hta => ?_⟩
  have hts := hT' a hta
  obtain ⟨h2, h3, -, h4⟩ := h1 t hts
  rw [mul_assoc]
  refine hD B C u v (x k) t _ 1 (hcon t hts) (hug t) hv (hx k) ((hS _ (hx k)).trans (hx0 k))
    (by positivity) (by simp) (fun i y => ?_) h2 h3 h4 fun i y => ?_
  · rw [one_smul, hS _ (hcon t hts)]
    exact hB.eq_zero t i y hts
  · have h6 : K * Real.exp (-δ * d a t) ≤ (K + 1) * Real.exp (-δ * d a t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact ⟨(hk t hta i y).1.trans h6, (hk t hta i y).2.trans h6⟩

variable [ConnectedSpace N] [Finite G] [Finite κ]

/-- **Regular flat connections are quiet** if they represent all critical points of the term. -/
theorem SliceTerm.isQuietSystem (ht : IsTwist f.toFun q) (hx : ∀ k, S.IsCritical (x k))
    (hx0 : ∀ k, S.toFun (x k) = 0) (hreg : ∀ k, S.IsRegular (x k))
    (hall : ∀ A, S.IsCritical A → ∃ k, ∃ u ∈ gaugeGroup (𝓡 3) q,
      gaugeTransform f.toFun u A = x k) : S.IsQuietSystem x := by
  have h := isRegularSystem hS hx hreg hall
  have hint : ∀ {F : ℝ → ℝ} {a b ε : ℝ}, 0 < ε → (a ≤ b → ∫ t in Icc a b, F t ≤ ε) →
      ∫ t in Icc a b, F t ≤ ε := fun {F a b ε} hε h => (le_total a b).elim h fun hab => by
    rw [setIntegral_measure_zero _ (by
      rw [Real.volume_Icc, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hab)])]
    exact hε.le
  refine ⟨hx, hx0, fun k φ hφ h0 => ?_, ?_, ?_, ?_⟩
  · have h0' : IsConnection (𝓡 3) q (0 : Form N) := fun i => ⟨contMDiff_const, fun _ => rfl,
      fun g y => by simp⟩
    have hz : ∀ i (y : N), frameDeriv f.toFun i (0 : N → ℍ[ℝ]) y = 0 := fun i y =>
      frameDeriv_fun_const ..
    have h1 := S.deriv_smul 0 (hx k).1 h0'
    rw [smul_zero, zero_smul] at h1
    refine (hreg k φ 0 hφ.contMDiff hφ.re_eq_zero hφ.isTwisted h0' (fun y => ?_) fun i y => ?_).1
    · simp [covDivergence, hz, Ring.lie_def]
    · simp [covExtDeriv, extDeriv, hz, Ring.lie_def, h1, h0 i y]
  · obtain ⟨ε, hε, δ, hδ, K, H⟩ := exists_near_of_lines hS ht (fun k => (hx k).1) hx0
      (α := {p : ℝ × ℝ // p.1 + 2 ≤ p.2}) (T := fun p => Icc p.1.1 p.1.2)
      (T' := fun p => Icc (p.1.1 + 1) (p.1.2 - 1)) (d := fun p t => min (t - p.1.1) (p.1.2 - t))
      (fun _ => isClosed_Icc) (fun p => Icc_subset_Icc (by linarith) (by linarith)) (by
        obtain ⟨ε, hε, δ, hδ, K, hK, H⟩ := h.exists_near_segment ht
        refine ⟨ε, hε, δ, hδ, K, hK, fun C hC p hflow hE => ?_⟩
        obtain ⟨k, v, hv, hk⟩ := H C hC (-p.1.2) (-p.1.1) (by linarith [p.2])
          (fun t ht => neg_neg t ▸ hflow (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
          (hE _ _ (by linarith [p.2]) subset_rfl)
        refine ⟨k, v, hv, fun t ht i y => ?_⟩
        have h1 := hk (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ i y
        rwa [neg_sub_neg, neg_sub_neg, min_comm] at h1)
    exact ⟨ε, hε, δ, hδ, K, fun B a b hab => H B ⟨(a, b), hab⟩⟩
  · refine exists_near_of_lines hS ht (fun k => (hx k).1) hx0 (T := Ici)
      (T' := fun a => Ici (a + 1)) (d := fun a t => t - a) (fun _ => isClosed_Ici)
      (fun a => Ici_subset_Ici.2 (by linarith)) ?_
    obtain ⟨ε, hε, δ, hδ, K, hK, H⟩ := h.exists_near_atBot ht
    refine ⟨ε, hε, δ, hδ, K, hK, fun C hC a hflow hE => ?_⟩
    obtain ⟨k, v, hv, hk⟩ := H C hC (-a)
      (fun t ht => neg_neg t ▸ hflow (-t) (mem_Ici.2 (by linarith))) fun b => hint hε fun hb => by
        simpa using hE a (-b) (by linarith) Icc_subset_Ici_self
    refine ⟨k, v, hv, fun t ht i y => ?_⟩
    have h1 := hk (-t) (by linarith [show a + 1 ≤ t from ht]) i y
    rwa [neg_sub_neg] at h1
  · refine exists_near_of_lines hS ht (fun k => (hx k).1) hx0 (T := Iic)
      (T' := fun b => Iic (b - 1)) (d := fun b t => b - t) (fun _ => isClosed_Iic)
      (fun a => Iic_subset_Iic.2 (by linarith)) ?_
    obtain ⟨ε, hε, δ, hδ, K, hK, H⟩ := h.exists_near_atTop ht
    refine ⟨ε, hε, δ, hδ, K, hK, fun C hC b hflow hE => ?_⟩
    obtain ⟨k, v, hv, hk⟩ := H C hC (-b)
      (fun t ht => neg_neg t ▸ hflow (-t) (mem_Iic.2 (by linarith))) fun a => hint hε fun ha => by
        simpa using hE (-a) b (by linarith) Icc_subset_Iic_self
    refine ⟨k, v, hv, fun t ht i y => ?_⟩
    have h1 := hk (-t) (by linarith [show t ≤ b - 1 from ht]) i y
    rwa [neg_sub_neg] at h1

end FurtherProofs.PropertyP
