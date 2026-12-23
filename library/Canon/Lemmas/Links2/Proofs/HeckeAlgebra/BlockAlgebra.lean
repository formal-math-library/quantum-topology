import Canon.Lemmas.LMOV.Congruence.Strata
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings

/-!
# The algebra of the crossings inside two bundles

The proofs use the subalgebra of the Hecke algebra that the crossings inside two bundles of `m + 1`
strands generate.  It is the official parabolic subalgebra, the image of the parabolic embedding.

## Main results

* `Published2.Links.HeckeCrossing.blockAlg_eq`.
-/

open LMOV.Congruence Published2.HeckeA TensorProduct

namespace Published2.Links.HeckeCrossing

variable {R : Type*} [CommRing R] (s : Rˣ) (m : ℕ)

/-- The crossing along the transposition of two neighbours is a multiple of the generator. -/
theorem permCross_adjSwap_eq {N : ℕ} (i : Fin N) :
    permCross s (Garside.Perm.adjSwap i) =
      ((s⁻¹ : Rˣ) : R) • HeckeAlgebraB.T (n := N + 1) _ _ i :=
  (crossUnit_val s i).symm

/-- **The algebra of the crossings inside two bundles** of `m + 1` strands is the official parabolic
subalgebra of the two bundles, for every unit `s` and all `m`. -/
theorem blockAlg_eq : blockAlg (s := s) (m := m) =
    (parabolic (((s ^ 2 : Rˣ) : R) - 1) ((s ^ 2 : Rˣ) : R)
      (le_refl ((m + 1) + (m + 1)))).range := by
  refine le_antisymm (Algebra.adjoin_le ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    rw [permCross_adjSwap_eq]
    refine Subalgebra.smul_mem _ ?_ _
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · refine ⟨HeckeAlgebraB.T _ _ (⟨i, h⟩ : Fin (m + 1 - 1)) ⊗ₜ 1, ?_⟩
      refine (parabolic_tmul ..).trans ?_
      rw [map_one, mul_one, HeckeAlgebraB.incl_T]
      rfl
    · refine ⟨1 ⊗ₜ HeckeAlgebraB.T _ _ (⟨i - (m + 1), by omega⟩ : Fin (m + 1 - 1)), ?_⟩
      refine (parabolic_tmul ..).trans ?_
      rw [map_one, one_mul, shift_T]
      congr 1
      ext
      simp
      omega
  · have hT : ∀ i : Fin (m + 1 + m), i.val ≠ m →
        HeckeAlgebraB.T (n := m + 1 + m + 1) _ _ i ∈ blockAlg (s := s) (m := m) :=
      fun i hi => by
      have h := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := R) ⟨i, hi, rfl⟩ :
        permCross s (Garside.Perm.adjSwap i) ∈ blockAlg (s := s) (m := m)) (s : R)
      rwa [permCross_adjSwap_eq, smul_smul, Units.mul_inv, one_smul] at h
    have hf : ∀ f : Hk s (m + 1) →ₐ[R] Hk s (m + 1 + m + 1),
        (∀ i, f (HeckeAlgebraB.T _ _ i) ∈ blockAlg (s := s) (m := m)) →
          ∀ x, f x ∈ blockAlg (s := s) (m := m) := fun f h x => by
      have hr : f.range ≤ blockAlg (s := s) (m := m) := by
        rw [← Algebra.map_top, ← HeckeAlgebraB.adjoin_range_T, AlgHom.map_adjoin]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact h i
      exact hr ⟨x, rfl⟩
    rintro _ ⟨z, rfl⟩
    change parabolic _ _ _ z ∈ _
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y =>
      rw [parabolic_tmul]
      refine mul_mem (hf (HeckeAlgebraB.incl _ _ (by omega)) (fun i => ?_) x)
        (hf (shift _ _ le_rfl) (fun i => ?_) y)
      · rw [HeckeAlgebraB.incl_T]
        exact hT _ (by simp; omega)
      · rw [shift_T]
        exact hT _ (by simp; omega)

end Published2.Links.HeckeCrossing
