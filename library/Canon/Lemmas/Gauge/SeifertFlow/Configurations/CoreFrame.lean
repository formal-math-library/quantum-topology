/-
The frame of a flat connection over a solid torus of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Pullback
import Canon.Lemmas.Gauge.SeifertLeadingTerm.CoreTrace
import Canon.Lemmas.SU2Rep.SU2

/-!
# Flat connections over the solid tori

Over a solid torus a flat connection has a primitive which a turn along the core multiplies by a
fixed diagonal matrix, the conjugate of the transport along the core.

## Main results

* `Gauge.SeifertFlow.exists_corePrimitive`: this primitive.
-/

open Set Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- Opposite angles give an element of `SU(2)`. -/
theorem phase_mem_specialUnitaryGroup (x : ℝ) :
    phase ![x, -x] ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨phase_mem_unitaryGroup _, ?_⟩
  simp [phase, Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]

/-- The trace of opposite angles. -/
theorem trace_phase (x : ℝ) : Matrix.trace (phase ![x, -x]) = (2 * Real.cos x : ℝ) := by
  simp [phase, Complex.cos]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The primitive over a solid torus.** If the transport along the core has the half trace
`cos (2π ℓ)`, the connection has over the solid torus a primitive which a turn multiplies by the
diagonal matrix of the angles `2π ℓ`, `-2π ℓ`. -/
theorem exists_corePrimitive (B : Manifold3.SeifertBlocks o α β a b)
    {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hτ : IsTransport A τ) (i : Fin 3) {ℓ : ℝ}
    (htr : Matrix.trace (τ.toFun (B.coreLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Real.cos (ℓ * (2 * Real.pi)) : ℝ)) :
    ∃ H : ℝ × ℂ → specialUnitaryGroup (Fin 2) ℂ,
      (∀ p, ContDiffAt ℝ ∞ (fun q => (H q : Matrix (Fin 2) (Fin 2) ℂ)) p ∧
        fderiv ℝ (fun q => (H q : Matrix (Fin 2) (Fin 2) ℂ)) p =
          (ContinuousLinearMap.mul ℝ _ (H p : Matrix (Fin 2) (Fin 2) ℂ)).comp
            (pullbackForm A.toFun (B.torus i) p)) ∧
      (∀ t w, (H (t + 2 * Real.pi, w) : Matrix (Fin 2) (Fin 2) ℂ) =
        phase ![ℓ * (2 * Real.pi), -(ℓ * (2 * Real.pi))] * H (t, w)) ∧
      ∀ ⦃p q : ℝ × ℂ⦄ (P : Path p q) ⦃x y : M⦄ (Q : Path x y),
        (∀ s, Q s = B.torus i (P s)) → τ.toFun Q = (H p)⁻¹ * H q := by
  obtain ⟨H, hH, hpot⟩ := exists_primitive_pullback hA hτ (f := B.torus i) isOpen_univ
    convex_univ ⟨0, mem_univ _⟩ fun p _ => (B.contMDiff_torus i).contMDiffAt
  -- a turn along the core
  set K : specialUnitaryGroup (Fin 2) ℂ := H (2 * Real.pi, 1) * (H (0, 1))⁻¹ with hK
  have hdeck : ∀ t w, H (t + 2 * Real.pi, w) = K * H (t, w) := fun t w => by
    let P := Path.segment ((0, 1) : ℝ × ℂ) (t, w)
    let P' := Path.segment ((2 * Real.pi, 1) : ℝ × ℂ) (t + 2 * Real.pi, w)
    have e := (hpot P (fun _ => mem_univ _) (P.map (B.contMDiff_torus i).continuous)
      fun _ => rfl).symm.trans (hpot P' (fun _ => mem_univ _)
        (P.map (B.contMDiff_torus i).continuous) fun s => ?_)
    · rw [hK, mul_assoc, e, mul_inv_cancel_left]
    · simp only [Path.map_coe, Function.comp_apply, P, P', Path.segment_apply]
      rw [show ((2 * Real.pi, 1) : ℝ × ℂ) = (0, 1) + (2 * Real.pi, 0) by simp,
        show ((t + 2 * Real.pi, w) : ℝ × ℂ) = (t, w) + (2 * Real.pi, 0) by simp,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      refine (B.torus_eq_iff i i _ _ _ _).2 ⟨rfl, ?_, -1, ?_⟩ <;> simp
      ring
  -- its conjugate to the diagonal
  have hcore : τ.toFun (B.coreLoop i) = (H (0, 1))⁻¹ * K * H (0, 1) := by
    rw [hK, mul_assoc, inv_mul_cancel_right]
    refine hpot (Path.segment ((0, 1) : ℝ × ℂ) (2 * Real.pi, 1)) (fun _ => mem_univ _) _
      fun s => ?_
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change B.torus i ((s : ℝ) * (2 * Real.pi), 1) = _
    congr 1
    ext <;> simp
  have htrK : Matrix.trace K.1 = (2 * Real.cos (ℓ * (2 * Real.pi)) : ℝ) := by
    rw [← htr, hcore, ← SU2Rep.trace_conj (H (0, 1))⁻¹ K, inv_inv]
  obtain ⟨c, hc⟩ := isConj_iff.1 ((SU2Rep.isConj_iff_trace_eq K
    ⟨_, phase_mem_specialUnitaryGroup (ℓ * (2 * Real.pi))⟩).2 (htrK.trans (trace_phase _).symm))
  refine ⟨fun p => c * H p, fun p => ⟨?_, ?_⟩, fun t w => ?_, fun p q P x y Q hQ => ?_⟩
  · exact ((contDiffAt_const (c := (c : Matrix (Fin 2) (Fin 2) ℂ))).mul (hH p (mem_univ _)).1 :)
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨hd, he⟩ := hH p (mem_univ _)
    simp only [Submonoid.coe_mul, fderiv_const_mul (hd.differentiableAt (by simp)), he]
    simp [mul_assoc]
  · have := congrArg Subtype.val (show c * H (t + 2 * Real.pi, w) =
      (c * K * c⁻¹) * (c * H (t, w)) by rw [hdeck]; group)
    rw [hc] at this
    exact this
  · rw [hpot P (fun _ => mem_univ _) Q hQ]
    group

end Gauge.SeifertFlow

end
