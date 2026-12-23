/-
Functions by which the holomorphic sections can be multiplied.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Functions by which the holomorphic sections can be multiplied

## Main results

* `FurtherProofs.exists_forall_eq_of_mul_mem_verlindeFibre`: they are constant.
-/

open FurtherTheory.Faithful FlatConnection Module QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherProofs

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}

/-- A function by which the holomorphic sections can be multiplied is constant. -/
theorem exists_forall_eq_of_mul_mem_verlindeFibre (hh : IsTeichmullerPoint h) {k : ℕ+}
    {ψ : irreducibleModuli 2 2 0 → ℂ}
    (hψ : ∀ s ∈ Q.verlindeFibre k h hh,
      (fun p => ψ (Q.projIrr p) * s p) ∈ Q.verlindeFibre k h hh) : ∃ a, ∀ m, ψ m = a := by
  obtain ⟨F⟩ := (hasProjectiveFrames_genusTwo Q).nonempty h hh
  have := nonempty_irrTotal Q
  have := F.finiteDimensional_verlindeFibre rfl k
  -- the sections that are not zero at a given point
  have hX : ∀ p : IrrTotal Q, ∃ s ∈ Q.verlindeFibre k h hh, s p ≠ 0 := fun p => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero p.1)
    refine ⟨_, F.evalHom_mem_verlindeFibre (P := MvPolynomial.X i ^ (k : ℕ))
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow k), ?_⟩
    rw [F.evalHom_apply, map_pow, MvPolynomial.eval_X]
    exact pow_ne_zero k hi
  obtain ⟨p₀⟩ := ‹Nonempty (IrrTotal Q)›
  obtain ⟨s₀, hs₀, hp₀⟩ := hX p₀
  have : Nontrivial (Q.verlindeFibre k h hh) :=
    ⟨⟨⟨s₀, hs₀⟩, 0, fun h0 => hp₀ (congrFun (congrArg Subtype.val h0) p₀)⟩⟩
  -- an eigenvector of the multiplication
  let T : Q.verlindeFibre k h hh →ₗ[ℂ] Q.verlindeFibre k h hh :=
    { toFun := fun s => ⟨fun p => ψ (Q.projIrr p) * s.1 p, hψ s.1 s.2⟩
      map_add' := fun s t => Subtype.ext (funext fun p => mul_add _ _ _)
      map_smul' := fun z s => Subtype.ext (funext fun p => mul_left_comm _ _ _) }
  obtain ⟨a, ha⟩ := End.exists_eigenvalue T
  obtain ⟨s, hs⟩ := ha.exists_hasEigenvector
  have hsa : ∀ p, (ψ (Q.projIrr p) - a) * s.1 p = 0 := fun p => by
    have h1 : ψ (Q.projIrr p) * s.1 p = a * s.1 p :=
      congrFun (congrArg Subtype.val hs.apply_eq_smul) p
    rw [sub_mul, h1, sub_self]
  obtain ⟨P, hP, hPs⟩ := F.exists_isHomogeneous rfl s.2
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hs.2 (Subtype.ext (funext fun p => (hPs p).trans (map_zero _)))
  refine ⟨a, fun m => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, Q.projIrr p = m := by
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
    exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩
  obtain ⟨t, ht, htp⟩ := hX p
  obtain ⟨R, hR, hRt⟩ := F.exists_isHomogeneous rfl
    (sub_mem (hψ t ht) (Submodule.smul_mem _ a ht))
  have h2 : P * R = 0 := F.eq_zero_of_evalHom rfl (hP.mul hR) (funext fun q => by
    rw [map_mul, Pi.mul_apply, F.evalHom_apply, F.evalHom_apply, ← hPs, ← hRt]
    change s.1 q * (ψ (Q.projIrr q) * t q - a * t q) = 0
    linear_combination t q * hsa q)
  have h3 := hRt p
  rw [(mul_eq_zero.1 h2).resolve_left hP0, map_zero] at h3
  have h4 : (ψ (Q.projIrr p) - a) * t p = 0 := (sub_mul _ _ _).trans h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right htp)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
