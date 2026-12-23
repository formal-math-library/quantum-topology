/-
Parallel unit fields of a framed three-manifold, acting on spinors.
-/
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ScalarCurvature

/-!
# Parallel unit fields

Let `N` be a unit vector field on a three-manifold with a frame, given by its coordinates in the
frame as an imaginary quaternion, and parallel for the Levi-Civita connection: for instance the
direction of the line on the product of a surface and a line.  Clifford multiplication by `N` and
multiplication by the imaginary unit commute with the covariant derivative of spinors.

## Main definitions and results

* `FurtherProofs.MonopoleKnot.nabla`: the covariant derivative of a spinor field.
* `FurtherProofs.MonopoleKnot.IsParallelUnit he N`: `N` is a parallel unit field.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.nabla_mul`,
  `FurtherProofs.MonopoleKnot.nabla_mul_direction`: the two multiplications are parallel.
* `FurtherProofs.MonopoleKnot.cliffordCLM_reflect`: the quadratic map is reflected when a spinor
  is multiplied by both.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-! ### Quaternions -/

/-- A quaternion with square `-1` is imaginary of norm one. -/
theorem re_eq_zero_and_norm_eq_one {q : ℍ[ℝ]} (hq : q * q = -1) : q.re = 0 ∧ ‖q‖ = 1 := by
  have hn : ‖q‖ = 1 := by
    have h := congrArg norm hq
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg q]
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  have h2 := congrArg QuaternionAlgebra.re hq
  simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one] at h2
  exact ⟨by nlinarith, hn⟩

/-- The components of an imaginary quaternion. -/
theorem sum_imCoord_smul {q : ℍ[ℝ]} (hq : q.re = 0) :
    ∑ k, imCoord k q • imQ (Pi.single k 1) = q := by
  ext <;> simp [Fin.sum_univ_three, imCoord_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hq]

/-- The components of an imaginary quaternion of norm one. -/
theorem sum_imCoord_sq {q : ℍ[ℝ]} (hq : q * q = -1) : ∑ k, imCoord k q ^ 2 = 1 := by
  obtain ⟨h0, h1⟩ := re_eq_zero_and_norm_eq_one hq
  have h := inner_eq_coord q q
  rw [real_inner_self_eq_norm_sq, h1, reCoord_apply, h0] at h
  simpa [sq] using h.symm

/-- The pairing of the quadratic map with an imaginary quaternion. -/
theorem sum_imCoord_mul_cliffordCLM {q : ℍ[ℝ]} (hq : q.re = 0) (φ χ : ℍ[ℝ]) :
    ∑ k, imCoord k q * cliffordCLM k φ χ = ⟪φ, q * χ⟫ := by
  conv_rhs => rw [← sum_imCoord_smul hq]
  simp only [Finset.sum_mul, smul_mul_assoc, inner_sum, inner_smul_right, cliffordCLM_apply]

/-- **The quadratic map is reflected** when a spinor is multiplied on both sides by imaginary
quaternions of norm one. -/
theorem cliffordCLM_reflect {q n : ℍ[ℝ]} (hq : q * q = -1) (hn : n * n = -1) (φ : ℍ[ℝ])
    (k : Fin 3) :
    cliffordCLM k (q * φ * n) (q * φ * n * n) =
      -cliffordCLM k φ (φ * n) + 2 * imCoord k q * ⟪φ, q * φ * n⟫ := by
  obtain ⟨hq0, -⟩ := re_eq_zero_and_norm_eq_one hq
  obtain ⟨hn0, -⟩ := re_eq_zero_and_norm_eq_one hn
  have hε : imQ (Pi.single k 1) * q = -(q * imQ (Pi.single k 1)) - (2 * imCoord k q : ℝ) • 1 := by
    rw [imCoord_apply]
    fin_cases k <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hq0] <;> ring
  have h1 : q * φ * n * n = -(q * φ) := by rw [mul_assoc, hn, mul_neg, mul_one]
  have h2 : ∀ X Y : ℍ[ℝ], ⟪X * n, Y⟫ = -⟪X, Y * n⟫ := fun X Y => by
    simp only [Quaternion.inner_def]
    simp [hn0]
    ring
  have h3 : ∀ X Y : ℍ[ℝ], ⟪q * X, Y⟫ = -⟪X, q * Y⟫ := fun X Y => by
    simp only [Quaternion.inner_def]
    simp [hq0]
    ring
  have h4 : ∀ X : ℍ[ℝ], q * (imQ (Pi.single k 1) * (q * X)) =
      imQ (Pi.single k 1) * X - (2 * imCoord k q : ℝ) • (q * X) := fun X => by
    rw [← mul_assoc (imQ _), hε, sub_mul, neg_mul, mul_sub, mul_neg, ← mul_assoc q (q * _) X,
      ← mul_assoc q q, hq, neg_one_mul, neg_mul, neg_neg, smul_mul_assoc, one_mul, mul_smul_comm]
  rw [h1, map_neg, cliffordCLM_apply, h2, mul_assoc, mul_assoc, h3, h4, inner_sub_right,
    inner_smul_right, cliffordCLM_apply]
  ring

/-! ### Derivatives along a frame -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The derivatives of a pair of fields. -/
theorem frameDeriv_pair {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → V} {g : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (hg : MDifferentiableAt I 𝓘(ℝ, W) g x) (i : Fin 3) :
    frameDeriv e i (fun y => (f y, g y)) x = (frameDeriv e i f x, frameDeriv e i g x) := by
  have h : MDifferentiableAt I 𝓘(ℝ, V × W) (fun y => (f y, g y)) x := hf.prodMk_space hg
  exact Prod.ext (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ V W) h).symm
    (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ V W) h).symm

/-- The derivative of a linear combination. -/
theorem frameDeriv_comb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (hg : MDifferentiableAt I 𝓘(ℝ, V) g x)
    (s t : ℝ) (i : Fin 3) :
    frameDeriv e i (fun y => s • f y + t • g y) x =
      s • frameDeriv e i f x + t • frameDeriv e i g x := by
  have h := frameDeriv_clm_apply e i ((s • ContinuousLinearMap.fst ℝ V V) +
    t • ContinuousLinearMap.snd ℝ V V) (hf.prodMk_space hg)
  rw [frameDeriv_pair hf hg] at h
  exact h

variable [IsManifold I ∞ M]

/-- The covariant derivative along `e i` of the spinor field `ψ` for the connection `A₀ + i a`. -/
def nabla (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (a : M → Fin 3 → ℝ) (ψ : M → ℍ[ℝ]) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  spinorDeriv he u x (a x) (ψ x) (fun j => frameDeriv e j ψ x) i

/-- The field `N`, an imaginary quaternion of norm one at each point, is parallel for the
Levi-Civita connection of the metric for which the frame is orthonormal. -/
structure IsParallelUnit (he : IsLocalFrameOn I E ∞ e univ) (N : M → ℍ[ℝ]) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N
  /-- The values are imaginary of norm one. -/
  mul_self : ∀ x, N x * N x = -1
  /-- The covariant derivative vanishes. -/
  frameDeriv_eq : ∀ i x, frameDeriv e i N x =
    (1 / 2 : ℝ) • (N x * spinCoeff he i x - spinCoeff he i x * N x)

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {N : M → ℍ[ℝ]}
  {a : M → Fin 3 → ℝ} {ψ : M → ℍ[ℝ]}

/-- The covariant derivative of a linear combination. -/
theorem nabla_comb {f g : M → ℍ[ℝ]} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) (s t : ℝ) (i : Fin 3) :
    nabla he u a (fun y => s • f y + t • g y) i x =
      s • nabla he u a f i x + t • nabla he u a g i x := by
  simp only [nabla, spinorDeriv, frameDeriv_comb hf hg, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc]
  module

/-- The covariant derivative of the Clifford product of a field and a spinor. -/
theorem nabla_mul {P : M → ℍ[ℝ]} {x : M} (hP : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) P x)
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (i : Fin 3) :
    nabla he u a (fun y => P y * ψ y) i x = (frameDeriv e i P x +
        (1 / 2 : ℝ) • (spinCoeff he i x * P x - P x * spinCoeff he i x)) * ψ x +
      P x * nabla he u a ψ i x := by
  simp only [nabla, spinorDeriv]
  rw [frameDeriv_fun_mul e i hP hψ]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_sub]
  abel

/-- **Clifford multiplication by a parallel field is parallel.** -/
theorem IsParallelUnit.nabla_mul (hN : IsParallelUnit he N) {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (i : Fin 3) :
    nabla he u a (fun y => N y * ψ y) i x = N x * nabla he u a ψ i x := by
  rw [MonopoleKnot.nabla_mul (hN.contMDiff.mdifferentiableAt (by simp)) hψ, hN.frameDeriv_eq,
    ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, zero_mul, zero_add]

/-- **Multiplication by the imaginary unit is parallel.** -/
theorem nabla_mul_direction (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (i : Fin 3) :
    nabla he u a (fun y => ψ y * imQ (direction he u y)) i x =
      nabla he u a ψ i x * imQ (direction he u x) := by
  obtain ⟨hsq, hrel⟩ := direction_relations hdir hn x
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  simp only [nabla, spinorDeriv]
  rw [frameDeriv_fun_mul e i hψ hd]
  set n := imQ (direction he u x)
  set d := frameDeriv e i (fun y => imQ (direction he u y)) x
  have h1 : n * (d * n) = d := by
    rw [(hrel i).1, mul_neg, ← mul_assoc, hsq, neg_one_mul, neg_neg]
  simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc, h1, hsq, mul_neg, mul_one]
  module

end FurtherProofs.MonopoleKnot

end
