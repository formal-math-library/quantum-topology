/-
Idempotents whose kernels are the ideals of a stratum of the punctual Hilbert scheme.
-/
import Canon.Lemmas.Links2.Proofs.PlaneCurve.GeneratorPiece
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.IdempotentModel

/-!
# Idempotents over the strata of the punctual Hilbert scheme

The proofs replace a stratum of the punctual Hilbert scheme of a plane curve germ, the ideals of
colength `l` with `k` generators, by a space of idempotent matrices.  An idempotent belongs to it if
its kernel is the image of an ideal of the stratum, in a truncation by a power `N > l` of the
maximal ideal.

## Main result

* `Published2.Links.PlaneCurve.mem_idempotentPiece_iff`
-/

open Module Matrix _root_.PlaneCurve SkeinStructure.Constructible

namespace Published2.Links.PlaneCurve

variable {f : convergentSeries} {l k N D : ℕ} (B : Basis (Fin D) ℂ (Truncation f N))

/-- A matrix that vanishes on the kernel of an idempotent absorbs this idempotent. -/
theorem mul_eq_of_mulVec {a b : Matrix (Fin D) (Fin D) ℂ} (ha : a * a = a)
    (h : ∀ u, a *ᵥ u = 0 → b *ᵥ u = 0) : b * a = b := by
  refine (sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun u => ?_))).symm
  have h' := h ((1 - a) *ᵥ u) (by rw [mulVec_mulVec, mul_sub, mul_one, ha, sub_self, zero_mulVec])
  rwa [mulVec_mulVec, mul_sub, mul_one, ← zero_mulVec u] at h'

/-- A subspace has the same coordinates as the kernel of an idempotent exactly when it is this
kernel. -/
theorem matrixCoord_kernelOrtho_eq_iff {e : Matrix (Fin D) (Fin D) ℂ} (he : e * e = e)
    (W : Grassmannian ℂ (Truncation f N) l) :
    grassmannianCoord B W = matrixCoord (kernelOrtho e) ↔
      W.toSubmodule = LinearMap.ker (Matrix.toLin B B e) := by
  obtain ⟨hq, hq', hW⟩ := isProjector_toMatrix_grassmannianCoord B W
  obtain ⟨-, -, h₃, h₄⟩ := kernelOrtho_spec he
  have hker v : v ∈ LinearMap.ker (Matrix.toLin B B e) ↔ e *ᵥ B.equivFun v = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr B B (Matrix.toLin B B e) v
    rw [LinearMap.toMatrix_toLin] at h
    rw [Basis.equivFun_apply, h, LinearMap.mem_ker]
    simp
  constructor
  · intro h
    ext v
    rw [hW, h, toMatrix_matrixCoord, hker]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · rw [← h₄, ← mulVec_mulVec, hv, mulVec_zero]
    · rw [← h₃, ← mulVec_mulVec, hv, mulVec_zero]
  · intro h
    have hv u : toMatrix (grassmannianCoord B W) *ᵥ u = 0 ↔ e *ᵥ u = 0 := by
      rw [← B.equivFun.apply_symm_apply u, ← hW, h, hker]
    rw [kernelOrtho_eq he hq' (mul_eq_of_mulVec he fun u => (hv u).2)
      (mul_eq_of_mulVec hq fun u => (hv u).1), matrixCoord_toMatrix]

/-- An idempotent matrix belongs to the space of the proofs exactly when its kernel is the image of
an ideal `I` whose point lies in the official stratum: the ideals of colength `l` that need `k`
generators. -/
theorem mem_idempotentPiece_iff (hN : l < N) {x : (Fin D × Fin D) × Bool → ℝ} :
    x ∈ idempotentPiece B l k ↔ coordMatrix x * coordMatrix x = coordMatrix x ∧
      ∃ P ∈ PunctualHilbert.generatorStratum f l k, ∃ I : Ideal (LocalRing f),
        Module.rank ℂ (LocalRing f ⧸ I) = l ∧ truncate f l I = P.1.1.toSubmodule ∧
          truncate f N I = LinearMap.ker (Matrix.toLin B B (coordMatrix x)) := by
  obtain ⟨E, hE⟩ := exists_homeomorph_generatorStratum B l k hN.le
  rw [idempotentPiece, Set.mem_ofPred_eq]
  refine and_congr_right fun he => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := kernelOrtho_spec he
  trans matrixCoord (kernelOrtho (coordMatrix x)) ∈ generatorPiece B l k
  · rw [mem_generatorPiece_iff B hN, toMatrix_matrixCoord]
    refine and_congr ?_ ⟨fun h => h.of_same_kernel B he h₁ h₃ h₄,
      fun h => h.of_same_kernel B h₁ he h₄ h₃⟩
    have ht : (kernelOrtho (coordMatrix x)).trace = (coordMatrix x).trace := by
      rw [← h₃, trace_mul_comm, h₄]
    exact ⟨fun h => ⟨h₁, h₂, ht.trans h⟩, fun h => ht.symm.trans h.2.2⟩
  · constructor
    · intro h
      obtain ⟨P, hP⟩ := E.surjective ⟨_, h⟩
      obtain ⟨I, hI, hIP, -⟩ := P.2
      obtain ⟨W, hW, hPW⟩ := hE P I hI hIP
      refine ⟨P, P.2, I, hI, hIP, hW.trans ((matrixCoord_kernelOrtho_eq_iff B he W).1 ?_)⟩
      rw [← hPW, hP]
    · rintro ⟨P, hP, I, hI, hIP, hker⟩
      obtain ⟨W, hW, hPW⟩ := hE ⟨P, hP⟩ I hI hIP
      rw [← (matrixCoord_kernelOrtho_eq_iff B he W).2 (hW.symm.trans hker), ← hPW]
      exact (E ⟨P, hP⟩).2

end Published2.Links.PlaneCurve
