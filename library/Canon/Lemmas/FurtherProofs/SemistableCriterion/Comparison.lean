/-
Comparison of the Euler characteristics of lattice families.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Sections

/-!
# Comparison of bundles

A larger bundle with the same generic fibre has a larger Euler characteristic; so an injective map
of bundles does not lower the Euler characteristic.

## Main results

* `CurveField.chi_mono`, `CurveField.chi_le_chi_restrict_range`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V] [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']
  [FiniteDimensional K V']

/-- A larger bundle with the same generic fibre has a larger Euler characteristic. -/
theorem chi_mono {L L' : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (hL' : IsLatticeFamily L') (h : ∀ x, L x ≤ L' x) : chi L ≤ chi L' := by
  have hfin := (hL.finite_setOf_ne (finBasis K V)).union (hL'.finite_setOf_ne (finBasis K V))
  obtain ⟨-, h1⟩ := chi_eq_add_sum (L := L) (L' := L') hfin.toFinset
    (fun x hx => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
      rw [hx.1, hx.2])
    (fun x _ => by
      obtain ⟨b, hb⟩ := hL.exists_basis x
      obtain ⟨b', hb'⟩ := hL'.exists_basis x
      rw [hb, hb']
      exact (relIndex_basisLattice b b' x).1) hL.isFiniteFamily
  rw [h1]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => ?_)
  rw [relIndex, (isFiniteOver_of_le (h x)).2, Nat.cast_zero, sub_zero]
  exact Nat.cast_nonneg _

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- The lattices of a basis under an isomorphism. -/
theorem apply_mem_basisLattice_map {ι : Type*} (b : Basis ι K V) (e : V ≃ₗ[K] V') (x : Place k K)
    (v : V) : e v ∈ basisLattice (b.map e) x ↔ v ∈ basisLattice b x := by
  simp [mem_basisLattice]

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- A family isomorphic to a lattice family is one. -/
theorem IsLatticeFamily.of_equiv {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}
    (hL : IsLatticeFamily L) (e : V ≃ₗ[K] V') (h : ∀ x v, e v ∈ L' x ↔ v ∈ L x) :
    IsLatticeFamily L' := by
  have key (b : Basis (Fin (finrank K V)) K V) (x : Place k K) (hb : L x = basisLattice b x) :
      L' x = basisLattice ((b.map e).reindex (finCongr e.finrank_eq)) x := by
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [h, hb, ← apply_mem_basisLattice_map b e]
    simp only [mem_basisLattice, Basis.repr_reindex_apply]
    exact ((finCongr e.finrank_eq).symm.surjective.forall
      (p := fun i => (b.map e).repr (e v) i ∈ x.ring))
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis x
    exact ⟨_, key b x hb⟩
  · obtain ⟨b, hb⟩ := hL.exists_generic
    exact ⟨_, hb.subset fun x hx h => hx (key b x h)⟩

/-- **An injective map of bundles does not lower the Euler characteristic.** -/
theorem chi_le_chi_restrict_range {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}
    (hL : IsLatticeFamily L) (hL' : IsLatticeFamily L') {φ : V →ₗ[K] V'}
    (hφ : Function.Injective φ) (h : ∀ x, ∀ v ∈ L x, φ v ∈ L' x) :
    chi L ≤ chi (restrict L' φ.range) := by
  let e := LinearEquiv.ofInjective φ hφ
  let M (x : Place k K) : Submodule k φ.range := (L x).map (e.toLinearMap.restrictScalars k)
  have hM : ∀ x v, e v ∈ M x ↔ v ∈ L x := fun x v =>
    ⟨fun ⟨w, hw, hwv⟩ => e.injective hwv ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  rw [← chi_congr hL.isFiniteFamily (e.restrictScalars k) hM]
  refine chi_mono (hL.of_equiv e hM) (hL'.restrict _) fun x => ?_
  rintro _ ⟨v, hv, rfl⟩
  exact h x v hv

end CurveField
