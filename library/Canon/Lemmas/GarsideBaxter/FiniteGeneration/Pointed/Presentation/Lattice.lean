import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Presentations of finite abelian groups by lattices

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.exists_lattice_presentation`: a finite abelian group is
  a lattice modulo multiples of its basis vectors.
-/

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- A finite abelian group is the quotient of a lattice by positive multiples of the basis
vectors. -/
theorem exists_lattice_presentation (G : Type*) [CommGroup G] [Finite G] :
    ∃ (r : ℕ) (n : Fin r → ℕ) (p : Multiplicative (Fin r → ℤ) →* G), (∀ i, 0 < n i) ∧
      Function.Surjective p ∧
      Subgroup.closure (Set.range fun i => Multiplicative.ofAdd (Pi.single i (n i : ℤ))) =
        p.ker := by
  obtain ⟨κ, hκ, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let t := (Fintype.equivFin κ).symm
  let p : Multiplicative (Fin (Fintype.card κ) → ℤ) →* G :=
    { toFun := fun μ => e.symm fun i =>
        Multiplicative.ofAdd ((Multiplicative.toAdd μ (t.symm i) : ℤ) : ZMod (n i))
      map_one' := e.injective (funext fun i => by simp)
      map_mul' := fun μ ν => e.injective (funext fun i => by simp) }
  have hp : ∀ μ i, e (p μ) i =
      Multiplicative.ofAdd ((Multiplicative.toAdd μ (t.symm i) : ℤ) : ZMod (n i)) := fun μ i =>
    congrFun (e.apply_symm_apply _) i
  refine ⟨Fintype.card κ, fun j => n (t j), p, fun j => (hn _).trans' Nat.one_pos, fun a => ?_,
    le_antisymm ((Subgroup.closure_le _).2 ?_) fun μ hμ => ?_⟩
  · choose z hz using fun i => ZMod.intCast_surjective (Multiplicative.toAdd (e a i))
    refine ⟨Multiplicative.ofAdd fun j => z (t j), e.injective (funext fun i => ?_)⟩
    rw [hp, toAdd_ofAdd, Equiv.apply_symm_apply, hz, ofAdd_toAdd]
  · rintro _ ⟨j, rfl⟩
    refine MonoidHom.mem_ker.2 (e.injective (funext fun i => ?_))
    rw [hp, toAdd_ofAdd, map_one, Pi.one_apply, ← ofAdd_zero, EmbeddingLike.apply_eq_iff_eq]
    rcases eq_or_ne (t.symm i) j with rfl | h
    · simp
    · rw [Pi.single_eq_of_ne h, Int.cast_zero]
  · have hdvd : ∀ j, (n (t j) : ℤ) ∣ Multiplicative.toAdd μ j := fun j => by
      have h := hp μ (t j)
      rw [MonoidHom.mem_ker.1 hμ, map_one, Pi.one_apply, Equiv.symm_apply_apply, ← ofAdd_zero,
        EmbeddingLike.apply_eq_iff_eq] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h.symm
    choose d hd using hdvd
    have hμ' : μ = ∏ j, Multiplicative.ofAdd (Pi.single j (n (t j) : ℤ)) ^ d j := by
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      simp [toAdd_prod, Pi.single_apply, hd i, mul_comm]
    rw [hμ']
    exact Subgroup.prod_mem _ fun j _ =>
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _

end GarsideBaxter.FiniteGeneration.Pointed
