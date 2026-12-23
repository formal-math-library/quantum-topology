/-
Frames with bounded derivatives in the bundles with bounded curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.BoundedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Frames with bounded derivatives

A bundle of quaternion algebras with bounded curvature has frames near each point whose covariant
derivatives are bounded.  The neighbourhood depends on the bound, but not on the bundle.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_forall_norm_deriv_le`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official (conjugation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace QuaternionBundle

variable (F : QuaternionBundle T) {k : T.Index} {x : M}

/-- Sections which are constant in a gauge. -/
private theorem read_turn_symm (q : ℍ[ℝ]) : F.read k (fun y => (F.turn k y).symm q) = fun _ => q :=
  funext fun y => (F.turn k y).apply_symm_apply q

private theorem isSmoothAt_turn_symm (hx : x ∈ T.source k) (q : ℍ[ℝ]) :
    F.IsSmoothAt (fun y => (F.turn k y).symm q) x :=
  (MetricBundle.isSmoothAt_iff hx).2 (F.read_turn_symm q ▸ contMDiffAt_const)

/-- The covariant derivatives of sections which are constant in a gauge. -/
private theorem deriv_turn_symm [CompleteSpace E] (hx : x ∈ T.source k) (q : ℍ[ℝ]) (i : Fin n) :
    F.deriv i (fun y => (F.turn k y).symm q) x =
      -⁅F.ofLocalForm k 0 x i, (F.turn k x).symm q⁆ := by
  have h3 : F.ofLocalForm k 0 x =
      WithLp.toLp 2 fun j => -(F.turn k x).symm (F.potential k j x) := by
    refine (F.forms.turn k x).injective (PiLp.ext fun i => ?_)
    rw [ofLocalForm, dif_pos (show x ∈ T.piece k from hx), LinearIsometryEquiv.apply_symm_apply,
      MetricBundle.forms_turn_apply]
    simp
  refine (F.turn k x).injective ?_
  rw [MetricBundle.turn_deriv hx (F.isSmoothAt_turn_symm hx q).isDiffAt, F.read_turn_symm,
    frameDeriv_fun_const, zero_add, F.form_apply, h3]
  simp only [Ring.lie_def, map_neg, map_sub, F.turn_mul, LinearIsometryEquiv.apply_symm_apply]
  noncomm_ring

/-- The covariant derivatives of sections which are conjugated with a section of norm one. -/
private theorem deriv_conj {u f : M → ℍ[ℝ]} (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0)
    (hf : F.IsSmoothAt f x) (i : Fin n) : F.deriv i (fun y => u y * f y * (u y)⁻¹) x =
      u x * (F.deriv i f x + ⁅F.gaugeTransform u 0 x i, f x⁆) * (u x)⁻¹ := by
  have h1 := isSmoothAt_mul hu hf
  rw [deriv_mul h1.isDiffAt (isSmoothAt_inv hu h0).isDiffAt, deriv_mul hu.isDiffAt hf.isDiffAt,
    deriv_inv hu h0, gaugeTransform_apply, Ring.lie_def]
  simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, mul_add, add_mul,
    mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ h0, mul_neg]
  abel

end QuaternionBundle

/-- **Frames near a point** with bounded derivatives, in all bundles with bounded curvature. -/
theorem MetricFrame.exists_forall_norm_deriv_le [FiniteDimensional ℝ E] [I.Boundaryless]
    (T : MetricFrame I M n) (x₀ : M) (K : ℝ) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ F : QuaternionBundle T, (∀ i j x, ‖F.curvature 0 i j x‖ ≤ K) →
      ∃ Φ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, Φ x (p * q) = Φ x p * Φ x q) ∧ ∀ x ∈ U, ∀ q,
        F.IsSmoothAt (fun y => Φ y q) x ∧ ∀ i, ‖F.deriv i (fun y => Φ y q) x‖ ≤ 2 * ‖q‖ := by
  classical
  set k := T.index x₀
  obtain ⟨U, hU, hxU, h⟩ := PropertyP.exists_gauge_near_point (T.isLocalFrameOn_gaugeFrame k)
    (⟨x₀, T.mem_source_index x₀⟩ : T.piece k) (∑ _i : Fin n, ∑ _j : Fin n, K) one_pos
  refine ⟨Subtype.val '' U, (T.isOpen_source k).isOpenMap_subtype_val _ hU, ⟨_, hxU, rfl⟩,
    fun F hK => ?_⟩
  have hA := QuaternionBundle.isConnection_zero (F := F)
  obtain ⟨u, hu⟩ := h (F.localForm k 0) (fun i => ⟨(QuaternionBundle.isConnection_iff.1 hA k i).1,
    (QuaternionBundle.isConnection_iff.1 hA k i).2.1⟩) fun i j x => by
      rw [← QuaternionBundle.sum_turn_curvature (hA.1.isDiffAt _)]
      refine norm_sum_le_of_le _ fun p _ => norm_sum_le_of_le _ fun q _ => ?_
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k x i p)
        (norm_nonneg _) (T.abs_turn_le_one k x j q))).trans (hK p q x)
  have hr : (fun z : T.piece k => F.read k (F.ofPiece k u) z) = u :=
    funext fun z => F.read_ofPiece u z
  -- the gauge transformation on the manifold
  have h1 (x) (hx : x ∈ Subtype.val '' U) : F.IsSmoothAt (F.ofPiece k u) x ∧
      ‖F.ofPiece k u x‖ = 1 ∧ ‖F.gaugeTransform (F.ofPiece k u) 0 x - F.ofLocalForm k 0 x‖ ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu x hx
    have h4 : F.IsSmoothAt (F.ofPiece k u) x :=
      (MetricBundle.isSmoothAt_iff x.2).2 (contMDiffAt_subtype_iff.1 (by rw [hr]; exact h1))
    have h5 : ‖F.ofPiece k u x‖ = 1 := (F.norm_ofPiece u x).trans h2
    refine ⟨h4, h5, (QuaternionBundle.norm_sub_ofLocalForm_zero_le _ x).trans
      (le_trans (le_of_eq ?_) h3)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuaternionBundle.localForm_gaugeTransform h4.isDiffAt (norm_ne_zero_iff.1 (by simp [h5])),
      hr]
  have hUo := (T.isOpen_source k).isOpenMap_subtype_val _ hU
  -- the frame
  have h2 (x : M) : ∃ Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, Φ (p * q) = Φ p * Φ q) ∧
      (x ∈ Subtype.val '' U → ∀ q,
        Φ q = F.ofPiece k u x * (F.turn k x).symm q * (F.ofPiece k u x)⁻¹) := by
    by_cases hx : x ∈ Subtype.val '' U
    · have h3 := (h1 x hx).2.1
      have h4 : F.ofPiece k u x ≠ 0 := norm_ne_zero_iff.1 (by simp [h3])
      have h5 : star (F.ofPiece k u x) = (F.ofPiece k u x)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by rw [Quaternion.self_mul_star,
          Quaternion.normSq_eq_norm_mul_self, h3, mul_one, Quaternion.coe_one])).symm
      have h5 (q : ℍ[ℝ]) : (F.turn k x).symm.trans (conjugation _ h3) q =
          F.ofPiece k u x * (F.turn k x).symm q * (F.ofPiece k u x)⁻¹ := congrArg (_ * ·) h5
      refine ⟨_, fun p q => ?_, fun _ q => h5 q⟩
      have h6 : (F.turn k x).symm (p * q) = (F.turn k x).symm p * (F.turn k x).symm q :=
        (F.turn k x).injective (by simp [F.turn_mul])
      rw [h5, h5, h5, h6]
      simp [mul_assoc, h4]
    · exact ⟨.refl ℝ ℍ[ℝ], fun _ _ => rfl, fun h => absurd h hx⟩
  choose Φ hΦ hΦU using h2
  refine ⟨Φ, hΦ, fun x hx q => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h1 x hx
  have h0 : F.ofPiece k u x ≠ 0 := norm_ne_zero_iff.1 (by simp [h4])
  have hk : x ∈ T.source k := by
    obtain ⟨x, -, rfl⟩ := hx
    exact x.2
  have h6 : (fun y => Φ y q) =ᶠ[𝓝 x] fun y =>
      F.ofPiece k u y * (F.turn k y).symm q * (F.ofPiece k u y)⁻¹ := by
    filter_upwards [hUo.mem_nhds hx] with y hy using hΦU y hy q
  refine ⟨(QuaternionBundle.isSmoothAt_mul (QuaternionBundle.isSmoothAt_mul h3
    (F.isSmoothAt_turn_symm hk q)) (QuaternionBundle.isSmoothAt_inv h3 h0)).congr_of_eventuallyEq
      h6, fun i => ?_⟩
  have h7 (a b c : ℍ[ℝ]) : -⁅a, b⁆ + ⁅c, b⁆ = ⁅c - a, b⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [MetricBundle.deriv_congr_of_eventuallyEq h6,
    F.deriv_conj h3 h0 (F.isSmoothAt_turn_symm hk q), F.deriv_turn_symm hk, norm_mul, norm_mul,
    norm_inv, h4, inv_one, one_mul, mul_one, h7]
  refine (norm_sub_le (_ * _) (_ * _)).trans ?_
  have h8 := (PiLp.norm_apply_le (F.gaugeTransform (F.ofPiece k u) 0 x - F.ofLocalForm k 0 x)
    i).trans h5
  rw [PiLp.sub_apply] at h8
  rw [norm_mul, norm_mul, LinearIsometryEquiv.norm_map, mul_comm ‖q‖, ← two_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h8) two_pos.le

end FurtherProofs.InstantonKnot
