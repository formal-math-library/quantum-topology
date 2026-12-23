import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.TorusTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.VertexFun

/-!
# The vertex function at twists about bounding curves

Let `d` have coboundary `ω(k α⁻¹, k β) + 3 τ` with the value `-4 h (h - 1)` at the twist of a
block of `h` handles.  At a conjugate of such a twist, the twist about a curve that bounds `h`
handles, the vertex function is `-h (h - 1)`.

## Main definitions

* `FloerTheory.AbsoluteGrading.firstTwist n`: the twist about the first meridian.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.vertexFun_conj_blockTwist`: the value.
-/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  LinearMap.BilinForm Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g n : ℕ}

/-- **The twist about the first meridian.** -/
def firstTwist (n : ℕ) : wordStabilizer (1 + n) := addHandles 1 n torusTwist

/-- The real vector of a moved class. -/
theorem realVec_mulVec (α : wordStabilizer g) (v : Vec g) :
    realVec (classMatrix (α : Aut g) *ᵥ v) = realEquiv g α (realVec v) := by
  ext i
  simp [realVec, realEquiv, coe_realHom, Matrix.linearEquivHom_apply, mulVec, dotProduct]

section Separating

variable {d : wordStabilizer g → ℚ}

/-- An element that acts trivially and is killed by `k` is in the stabiliser, with value `d / 4`. -/
theorem vertexFun_of_trivial {a : wordStabilizer g} (h₁ : classMatrix (a : Aut g) = 1)
    (h₂ : crossed (a : Aut g) = 0) :
    a ∈ vertexStabilizer g ∧ vertexFun d a = d a / 4 := by
  refine ⟨⟨?_, fun i => by simp [windingCrossed, h₁, h₂, realVec]⟩, ?_⟩
  · rw [frameSpace, realEquiv_eq_one h₁]
    exact Submodule.map_id _
  · simp [vertexFun, shiftCorrection, h₁, h₂, realEquiv_eq_one h₁, graphDefect_one]

/-- **The value at the twist about a separating curve.** -/
theorem vertexFun_conj_blockTwist (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))
    (θ : wordStabilizer g) {p h : ℕ} (hph : p + h ≤ g) :
    θ * blockTwist p h hph * θ⁻¹ ∈ vertexStabilizer g ∧
      vertexFun d (θ * blockTwist p h hph * θ⁻¹) = -(h * (h - 1) : ℚ) := by
  obtain ⟨hmem, hval⟩ := vertexFun_of_trivial (d := d) (crossed_blockTwistAut (g := g) (p := p)
    (h := h)).1 crossed_blockTwistAut.2 (a := blockTwist p h hph)
  have hk : windingCrossed (blockTwist p h hph) = 0 := by
    simp [windingCrossed, blockTwist, crossed_blockTwistAut.1, crossed_blockTwistAut.2]
  have hc : classMatrix ((θ * blockTwist p h hph : wordStabilizer g) : Aut g) =
      classMatrix (θ : Aut g) := by
    simp [classMatrix_mul, blockTwist, crossed_blockTwistAut.1]
  have hcc : classMatrix ((θ * blockTwist p h hph * θ⁻¹ : wordStabilizer g) : Aut g) = 1 := by
    rw [Subgroup.coe_mul, classMatrix_mul, hc, ← classMatrix_mul, ← Subgroup.coe_mul,
      mul_inv_cancel, Subgroup.coe_one, classMatrix_one]
  have hk' : windingCrossed (θ * blockTwist p h hph) = windingCrossed θ := by
    rw [windingCrossed_mul, hk, mulVec_zero, add_zero]
  have hF : frameSpace (θ * blockTwist p h hph * θ⁻¹) = meridianSpace g := by
    rw [frameSpace, realEquiv_eq_one hcc]
    exact Submodule.map_id _
  refine ⟨⟨hF, fun i => ?_⟩, ?_⟩
  · rw [windingCrossed_mul, hk', hc, classMatrix_mulVec_windingCrossed_inv, add_neg_cancel]
    simp [realVec]
  · have hμ : frameMaslov 1 (θ * blockTwist p h hph) (θ * blockTwist p h hph * θ⁻¹) = 0 := by
      have := frameMaslov_first_last (1 : wordStabilizer g) (θ * blockTwist p h hph)
      rw [frameMaslov] at this ⊢
      rwa [hF, ← frameSpace_one]
    rw [vertexFun_mul hd, vertexFun_mul_of_mem hd θ hmem, hval, hk, mulVec_zero, map_zero,
      vertexFun_inv hd, hμ, hk', hc, classMatrix_mulVec_windingCrossed_inv, map_neg, omega_self,
      hd₀]
    push_cast
    ring

end Separating

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
