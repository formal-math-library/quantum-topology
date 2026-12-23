/-
Trivialisations of flat connections as gauge transformations up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TrivialCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SmoothConjugation

/-!
# Trivialisations up to sign

Rotations of the quaternions which trivialise a connection are conjugations with unit quaternions,
which are smooth and twisted up to sign.  So the connection is the transform of the trivial one by a
gauge transformation which is defined up to sign.

## Main result

* `FurtherProofs.PropertyP.IsTrivialisation.exists_isSignedField`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {x : M} {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {A : ι → M → ℍ[ℝ]} {G : Type*} [CommGroup G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The derivatives of a conjugation. -/
private theorem frameDeriv_conj {u : M → ℍ[ℝ]} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x)
    (h0 : u x ≠ 0) (i : ι) (v : ℍ[ℝ]) : frameDeriv e i (fun y => u y * v * (u y)⁻¹) x =
      u x * ⁅gaugeTransform e u 0 i x, v⁆ * (u x)⁻¹ := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => u y * v) x := hu.mul mdifferentiableAt_const
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹) x :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) h0)).mdifferentiableAt.comp x hu
  rw [frameDeriv_fun_mul e i h1 h2, frameDeriv_fun_mul e i hu mdifferentiableAt_const,
    frameDeriv_fun_const, frameDeriv_inv hu h0]
  simp only [gaugeTransform, Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, zero_add,
    mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ h0, mul_neg]
  abel

/-- **Trivialisations are gauge transformations up to sign** which carry the trivial connection to
the given one. -/
theorem IsTrivialisation.exists_isSignedField [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] (h : IsTrivialisation I e q A univ T)
    (hq : ∀ g, ‖q g‖ = 1) (hA : ∀ i x, (A i x).re = 0) :
    ∃ w, IsSignedField I q univ w ∧ (∀ x v, T x v = w x * v * (w x)⁻¹) ∧
      signedTransform e w 0 = A := by
  choose w hw hTw using fun x => h.exists_eq x (mem_univ x)
  have hq0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [hq])
  have hs : IsSignedField I q univ w := by
    refine ⟨hw, fun g x => eq_or_eq_neg_of_forall_conj (hw _) (by simp [hq, hw]) fun v => ?_,
      fun x _ => exists_contMDiffAt_of_conj ((contMDiffOn_univ.1 h.contMDiffOn) x) hw
        (.of_forall hTw)⟩
    have h2 := h.smul_eq g x (mem_univ x) ((q g)⁻¹ * v * q g)
    have h3 : q g * ((q g)⁻¹ * v * q g) * (q g)⁻¹ = v := by simp [mul_assoc, hq0 g]
    rw [h3, hTw, hTw] at h2
    rw [h2]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨w, hs, hTw, funext₂ fun i x => ?_⟩
  obtain ⟨u, hu, hu1, hwu, hA'⟩ := hs.exists_eventuallyEq (e := e) x
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  rw [(hA' 0 i).eq_of_nhds]
  have h1 : (gaugeTransform e u 0 i x).re = 0 :=
    re_gaugeTransform_of_contMDiffOn isOpen_univ hu.contMDiffOn (fun y _ => hu1 y) (mem_univ x) i
      rfl
  have h2 : ∀ v, ⁅gaugeTransform e u 0 i x, v⁆ = ⁅A i x, v⁆ := fun v => by
    have h3 : (fun y => T y v) =ᶠ[𝓝 x] fun y => u y * v * (u y)⁻¹ := hwu.mono fun y hy => by
      rcases hy with hy | hy <;> simp [hTw, hy, inv_neg]
    have h4 := h.frameDeriv_eq i x (mem_univ x) v
    rw [frameDeriv_eq_of_eventuallyEq h3,
      frameDeriv_conj (hu.mdifferentiable (by simp) x) h0] at h4
    have h5 : T x ⁅A i x, v⁆ = u x * ⁅A i x, v⁆ * (u x)⁻¹ := by
      rcases hwu.self_of_nhds with hy | hy <;> simp [hTw, hy, inv_neg]
    rw [h5] at h4
    exact mul_left_cancel₀ h0 (mul_right_cancel₀ (inv_ne_zero h0) h4)
  exact sub_eq_zero.1 (eq_zero_of_lie_eq_zero (by rw [Quaternion.re_sub, h1, hA, sub_zero])
    fun v => by rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← Ring.lie_def,
      ← Ring.lie_def, h2, sub_self])

end Lift

end FurtherProofs.PropertyP
