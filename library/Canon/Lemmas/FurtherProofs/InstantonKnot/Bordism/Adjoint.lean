/-
Common generalised eigenspaces of operators that are adjoint to each other.
-/
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Join

/-!
# Adjoint operators

Two commuting operators and their adjoints for a perfect pairing have common generalised eigenspaces
of the same dimension.

## Main results

* `FurtherProofs.InstantonKnot.finrank_inf_maxGenEigenspace_eq`
-/

open Module
open FurtherProofs.AdmissibleFloer (exists_add_of_commute)

namespace FurtherProofs.InstantonKnot

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {f g : End k V} {f' g' : End k W} {P : V →ₗ[k] W →ₗ[k] k}

/-- A generalised eigenvector is orthogonal to what the adjoint operator, less the eigenvalue,
reaches at all orders. -/
theorem apply_eq_zero_of_adjoint (h : ∀ x y, P (f x) y = P x (f' y)) {r : k} {x : V}
    (hx : x ∈ f.maxGenEigenspace r) {y : W}
    (hy : y ∈ ⨅ n, LinearMap.range ((f' - r • (1 : End k W)) ^ n)) : P x y = 0 := by
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  obtain ⟨z, rfl⟩ := Submodule.mem_iInf _ |>.1 hy n
  have key (n : ℕ) : ∀ x, P x (((f' - r • (1 : End k W)) ^ n) z) =
      P (((f - r • (1 : End k V)) ^ n) x) z := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [pow_succ', End.mul_apply, pow_succ, End.mul_apply, ← ih]
      simp [h]
  rw [key, hn, map_zero, LinearMap.zero_apply]

theorem finrank_inf_maxGenEigenspace_le [FiniteDimensional k W] (hP : P.SeparatingLeft)
    (hf : ∀ x y, P (f x) y = P x (f' y)) (hg : ∀ x y, P (g x) y = P x (g' y))
    (hfg : Commute f' g') (r p : k) :
    finrank k ↥(f.maxGenEigenspace r ⊓ g.maxGenEigenspace p) ≤
      finrank k ↥(f'.maxGenEigenspace r ⊓ g'.maxGenEigenspace p) := by
  let T : ↥(f.maxGenEigenspace r ⊓ g.maxGenEigenspace p) →ₗ[k]
      Dual k ↥(f'.maxGenEigenspace r ⊓ g'.maxGenEigenspace p) :=
    (LinearMap.lcomp k k (Submodule.subtype _)) ∘ₗ P ∘ₗ Submodule.subtype _
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx => Subtype.ext (hP x fun y => ?_)
    obtain ⟨t, ht, b, hb, c, hc, rfl⟩ := exists_add_of_commute hfg r p y
    have h1 : P x t = 0 := LinearMap.congr_fun hx ⟨t, ht⟩
    rw [map_add, map_add, h1, apply_eq_zero_of_adjoint hg x.2.2 hc,
      apply_eq_zero_of_adjoint hf x.2.1 hb, add_zero, add_zero]
  exact (LinearMap.finrank_le_finrank_of_injective hT).trans_eq (Subspace.dual_finrank_eq)

/-- Two commuting operators and their adjoints have common generalised eigenspaces of the same
dimension. -/
theorem finrank_inf_maxGenEigenspace_eq [FiniteDimensional k V] [FiniteDimensional k W]
    (hP : P.Nondegenerate) (hf : ∀ x y, P (f x) y = P x (f' y))
    (hg : ∀ x y, P (g x) y = P x (g' y)) (hfg : Commute f g) (hfg' : Commute f' g') (r p : k) :
    finrank k ↥(f.maxGenEigenspace r ⊓ g.maxGenEigenspace p) =
      finrank k ↥(f'.maxGenEigenspace r ⊓ g'.maxGenEigenspace p) :=
  (finrank_inf_maxGenEigenspace_le hP.1 hf hg hfg' r p).antisymm <|
    finrank_inf_maxGenEigenspace_le (P := P.flip) (LinearMap.flip_separatingLeft.2 hP.2)
      (fun y x => (hf x y).symm) (fun y x => (hg x y).symm) hfg r p

end FurtherProofs.InstantonKnot
