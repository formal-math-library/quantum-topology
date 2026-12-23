/-
The eigen-summands of sutured instanton homology as linear algebra.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigen-summands

Sutured instanton homology is a simultaneous generalised eigenspace `topEigenspace R P g` of two
operators, and the summands of instanton knot homology are its intersections with the generalised
eigenspaces of a third one, `doubledEigenPart`.

## Main results

* `FurtherProofs.AdmissibleFloer.nonempty_doubledEigenPart_equiv`: an equivalence that intertwines
  the operators carries the summands along.
* `FurtherProofs.AdmissibleFloer.iSupIndep_doubledEigenPart`: the summands are independent.
* `FurtherProofs.AdmissibleFloer.iSup_doubledEigenPart`: they fill the whole eigenspace if the
  operators commute and the third one has only even eigenvalues on it.
-/

noncomputable section

open InstantonFloer.Admissible Module

namespace FurtherProofs.AdmissibleFloer

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

section Equiv

variable (e : A ≃ₗ[ℂ] B) {R P T : A →ₗ[ℂ] A} {R' P' T' : B →ₗ[ℂ] B}

/-- An equivalence that intertwines two operators carries generalised eigenvectors to generalised
eigenvectors. -/
theorem apply_mem_maxGenEigenspace_iff (hR : ∀ x, e (R x) = R' (e x)) (z : ℂ) (x : A) :
    e x ∈ End.maxGenEigenspace R' z ↔ x ∈ End.maxGenEigenspace R z := by
  have h (k : ℕ) : ∀ x, ((R' - z • (1 : End ℂ B)) ^ k) (e x) =
      e (((R - z • (1 : End ℂ A)) ^ k) x) := by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      have h1 : (R' - z • (1 : End ℂ B)) (e x) = e ((R - z • (1 : End ℂ A)) x) := by
        simp [hR]
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h1, ih]
  simp only [End.mem_maxGenEigenspace, h, EmbeddingLike.map_eq_zero_iff]

theorem apply_mem_topEigenspace_iff (hR : ∀ x, e (R x) = R' (e x)) (hP : ∀ x, e (P x) = P' (e x))
    (g : ℤ) (x : A) : e x ∈ topEigenspace R' P' g ↔ x ∈ topEigenspace R P g :=
  and_congr (apply_mem_maxGenEigenspace_iff e hR _ x) (apply_mem_maxGenEigenspace_iff e hP _ x)

/-- An equivalence restricted to subspaces that it carries onto each other. -/
def restrictEquiv {S : Submodule ℂ A} {S' : Submodule ℂ B} (h : ∀ x, e x ∈ S' ↔ x ∈ S) :
    ↥S ≃ₗ[ℂ] ↥S' :=
  e.ofSubmodules S S' <| by
    ext y
    rw [Submodule.mem_map]
    exact ⟨fun ⟨x, hx, hy⟩ => hy ▸ (h x).2 hx, fun hy => ⟨e.symm y, (h _).1 (by simpa using hy),
      e.apply_symm_apply y⟩⟩

/-- **An equivalence that intertwines the operators carries the whole eigenspace along.** -/
theorem nonempty_topEigenspace_equiv (hR : ∀ x, e (R x) = R' (e x))
    (hP : ∀ x, e (P x) = P' (e x)) (g : ℤ) :
    Nonempty (↥(topEigenspace R P g) ≃ₗ[ℂ] ↥(topEigenspace R' P' g)) :=
  ⟨restrictEquiv e (apply_mem_topEigenspace_iff e hR hP g)⟩

/-- **An equivalence that intertwines the operators carries the summands along.** -/
theorem nonempty_doubledEigenPart_equiv (hR : ∀ x, e (R x) = R' (e x))
    (hP : ∀ x, e (P x) = P' (e x)) (hT : ∀ x, e (T x) = T' (e x)) (g i : ℤ) :
    Nonempty (↥(doubledEigenPart (topEigenspace R P g) T i) ≃ₗ[ℂ]
      ↥(doubledEigenPart (topEigenspace R' P' g) T' i)) :=
  ⟨restrictEquiv e fun x => and_congr (apply_mem_topEigenspace_iff e hR hP g x)
    (apply_mem_maxGenEigenspace_iff e hT _ x)⟩

end Equiv

/-- **The summands are independent.** -/
theorem iSupIndep_doubledEigenPart (S : Submodule ℂ A) (T : A →ₗ[ℂ] A) :
    iSupIndep (doubledEigenPart S T) :=
  ((End.independent_maxGenEigenspace T).comp fun i j h => by
    simpa using h : iSupIndep fun i : ℤ => End.maxGenEigenspace T (2 * (i : ℂ))).mono
      fun _ => inf_le_right

/-- **The summands fill the whole eigenspace** if the operators commute and the third one has only
even eigenvalues on it. -/
theorem iSup_doubledEigenPart [FiniteDimensional ℂ A] {R P T : A →ₗ[ℂ] A}
    (hR : Commute (R : End ℂ A) T) (hP : Commute (P : End ℂ A) T) (g : ℤ)
    (h : ∀ z : ℂ, topEigenspace R P g ⊓ End.maxGenEigenspace T z ≠ ⊥ → ∃ i : ℤ, z = 2 * i) :
    ⨆ i, doubledEigenPart (topEigenspace R P g) T i = topEigenspace R P g := by
  refine le_antisymm (iSup_le fun i => inf_le_left) ?_
  have h1 : ∀ x ∈ topEigenspace R P g, T x ∈ topEigenspace R P g := fun x hx =>
    ⟨End.mapsTo_maxGenEigenspace_of_comm hR _ hx.1, End.mapsTo_maxGenEigenspace_of_comm hP _ hx.2⟩
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ h1 (End.iSup_maxGenEigenspace_eq_top T)]
  refine iSup_le fun z => ?_
  by_cases hz : topEigenspace R P g ⊓ End.maxGenEigenspace T z = ⊥
  · exact hz.trans_le bot_le
  · obtain ⟨i, rfl⟩ := h z hz
    rw [← Submodule.eq_iSup_inf_genEigenspace ⊤ h1 (End.iSup_maxGenEigenspace_eq_top T)]
    exact le_iSup (doubledEigenPart (topEigenspace R P g) T) i

end FurtherProofs.AdmissibleFloer
