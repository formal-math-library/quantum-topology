/-
The completed algebra of open Jacobi diagrams as an inverse limit.
-/
import Canon.Jacobi.FullOpenAlgebra
import Canon.Lemmas.RingTheory.GradedCompletion.InverseLimit
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The algebra of open Jacobi diagrams is an inverse limit

* `Jacobi.FullOpenSpace.isInternal_degreePart`: half the number of vertices is a grading of the
  algebra of open diagrams.
* `Jacobi.FullOpenSpace.Completed.exists_algHom_existsUnique`: its completion is the inverse limit
  of the quotients by the diagrams of degree greater than `n`.
-/

noncomputable section

namespace Jacobi

/-- A uni-trivalent graph has an even number of vertices. -/
theorem Diagram.even_add_card {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : Even (n + m) := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (Equiv.ext fun x => D.pair_pair x)
  rw [Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (D.pair_ne x), Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at h
  rw [Nat.even_iff]
  omega

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

/-- **Half the number of vertices is a grading** of the algebra of open diagrams. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart R) := by
  let p (d : ℕ) : FullOpenSpace R →ₗ[R] FullOpenSpace R :=
    lift (fun n m D => if n + m = 2 * d then of R n m D else 0)
      (fun n m D e g => by simp only [of_rename])
      (fun n m D v i j hij => by
        split_ifs
        · exact of_swap_slots _ _ _ _ hij
        · rw [neg_zero])
      (fun n m D v w hvw h => by
        split_ifs
        · exact of_ihx _ _ _ hvw h
        · rw [add_zero])
  have hp : ∀ d n m D, p d (of R n m D) = if n + m = 2 * d then of R n m D else 0 := fun d n m D =>
    lift_of _ _ _ _ n m D
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · have h : (⨆ e, ⨆ (_ : e ≠ d), degreePart R e) ≤ LinearMap.ker (p d) :=
      iSup₂_le fun e he => Submodule.span_le.2 <| by
        rintro _ ⟨n, m, D, hD, rfl⟩
        exact (hp d n m D).trans (if_neg (by omega))
    have h' : degreePart R d ≤ LinearMap.eqLocus (p d) LinearMap.id := Submodule.span_le.2 <| by
      rintro _ ⟨n, m, D, hD, rfl⟩
      exact (hp d n m D).trans (if_pos hD)
    exact (h' hx).symm.trans (h hx')
  · induction x using induction_on with
    | h0 => exact zero_mem _
    | hof n m D =>
      obtain ⟨d, hd⟩ := D.even_add_card
      exact Submodule.mem_iSup_of_mem d
        (Submodule.subset_span ⟨n, m, D, hd.trans (two_mul d).symm, rfl⟩)
    | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | hsmul r x hx => exact Submodule.smul_mem _ r (hx trivial)

/-- **The algebra `B` is the inverse limit** of the quotients of the algebra of open diagrams by the
ideals `I n` of the diagrams of degree greater than `n`. -/
theorem Completed.exists_algHom_existsUnique {I : ℕ → Ideal (FullOpenSpace R)}
    (hI : ∀ n, I n = Ideal.span {x | ∃ d > n, x ∈ degreePart R d}) (hle : ∀ n, I (n + 1) ≤ I n) :
    ∃ π : ∀ n, Completed R →ₐ[R] FullOpenSpace R ⧸ I n,
      (∀ n x, π n x = Ideal.Quotient.mk (I n) (∑ d ∈ Finset.range (n + 1),
        GradedCompletion.component (degreePart R) d x)) ∧
      ∀ y : ∀ n, FullOpenSpace R ⧸ I n, (∀ n, Ideal.Quotient.factor (hle n) (y (n + 1)) = y n) →
        ∃! x, ∀ n, π n x = y n :=
  GradedCompletion.exists_algHom_quotient_existsUnique (isInternal_degreePart R) hI hle

end FullOpenSpace

end Jacobi

end
