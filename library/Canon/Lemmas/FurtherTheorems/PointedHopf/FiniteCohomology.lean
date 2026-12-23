import Canon.Lemmas.FurtherTheorems.PointedHopf.Finite
import Canon.Lemmas.FurtherTheorems.PointedHopf.LatticeCover

/-!
# Finite cohomology of the algebras of a datum with positive components

A Hopf algebra given by the generators and relations of a datum with positive components, in which
the powers of the root vectors are combinations of group elements on which all characters are one,
is finite-dimensional and has finite cohomology.

## Main statements

* `FurtherTheorems.PointedHopf.PositiveComponents.finiteDimensional`.
* `FurtherTheorems.PointedHopf.PositiveComponents.hasFiniteCohomology`.
-/

noncomputable section

universe u

open FreeAlgebra GarsideBaxter.FiniteGeneration GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf.PositiveComponents

section

variable {k ι Γ A : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] [Ring A]
  [Algebra k A] {D : Datum k Γ ι} (C : PositiveComponents D) {lam : ι → ι → k}
  {hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1} {N : ℕ} {K : Γ →* A} {x : ι → A}

/-- The monomial of one component as an ordered product of root vectors. -/
theorem monomial_eq_prod {n : ℕ} (α : C.ExpOf n) : C.monomial α =
    (List.ofFn fun r => incl ((C.part n).rootVector r) ^ C.expHom n α r).prod := by
  rw [C.monomial_eq_incl, PositiveDatum.monomial, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_pow]

/-- When the powers of the root vectors become combinations of group elements, the monomials
reduce to those with smaller exponents. -/
theorem exists_monomial_eq (h : (C.linking lam hlam).IsRealisation N K x)
    (hz : ∀ r, lift k x (C.rootPower r) ∈ Submodule.span k (Set.range K)) (n : ℕ)
    (α : C.Position → ℕ) : ∃ z ∈ Submodule.span k (Set.range K),
      lift k x (C.monomial ((C.componentBases lam hlam).partOf n α)) =
        lift k x (C.monomial ((C.componentBases lam hlam).partOf n
          fun r => α r % (C.part r.1).l)) * z := by
  have hpart : ∀ β : C.Position → ℕ, ∀ r : C.Position, (r.1 : ℕ) ≠ n →
      (C.componentBases lam hlam).partOf n β r = 0 := fun β r hr => if_neg hr
  obtain ⟨z, hz', e⟩ := h.exists_prod_ofFn_eq (N := fun _ => (C.part n).l)
    (v := fun r => incl ((C.part n).rootVector r))
    (fun r c => ⟨_, C.scaleHom_incl_of_mem c ((C.part n).rootVector_mem r)⟩) (fun r => by
      have hn : n < C.bound := of_not_not fun hn => (Fin.cast (C.length_eq_zero hn) r).elim0
      rw [← map_pow]
      exact hz ⟨⟨n, hn⟩, r⟩) (C.expHom n ((C.componentBases lam hlam).partOf n α))
  refine ⟨z, hz', ?_⟩
  have e1 := C.monomial_eq_prod ⟨_, hpart α⟩
  have e2 := C.monomial_eq_prod ⟨_, hpart fun r => α r % (C.part r.1).l⟩
  have hmod : C.expHom n ((C.componentBases lam hlam).partOf n fun r => α r % (C.part r.1).l) =
      fun r => C.expHom n ((C.componentBases lam hlam).partOf n α) r % (C.part n).l :=
    funext fun r => by
      by_cases hn : n < C.bound <;>
        simp [expHom, hn, Linking.ComponentBases.partOf, componentBases]
  rw [e1, e, e2, hmod]

end

variable {k : Type u} {ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {Γ : Type*} [CommGroup Γ]
  [Finite Γ] {D : Datum k Γ ι} (C : PositiveComponents D) {lam : ι → ι → k}
  {hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1} {u : C.Position → Γ →₀ k} {H : Type u} [Ring H]

/-- **Finite dimension.** -/
theorem finiteDimensional [Algebra k H] {K : Γ →* H} {x : ι → H}
    (hH : IsPresentation (C.linking lam hlam) C.bound C.rootPower u K x) :
    FiniteDimensional k H := by
  have hz : ∀ r, lift k x (C.rootPower r) ∈ Submodule.span k (Set.range K) := fun r => by
    rw [hH.lift_eq r]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨_, Set.finite_range
    fun p : ((r : C.Position) → Fin (C.part r.1).l) × Γ =>
      lift k x ((C.componentBases lam hlam).word C.bound fun r => p.1 r) * K p.2,
    eq_top_iff.2 fun y _ => ?_⟩)
  obtain ⟨a, rfl⟩ := hH.surjective y
  exact (C.componentBases lam hlam).toHom_mem_span_of_reduces hH.isRealisation
    (fun r => Nat.zero_lt_of_lt (C.part r.1).one_lt) (C.exists_monomial_eq hH.isRealisation hz) a

/-- **Finite cohomology.** -/
theorem hasFiniteCohomology [CharZero k] [HopfAlgebra k H] {K : Γ →* H} {x : ι → H}
    (hH : IsPresentation (C.linking lam hlam) C.bound C.rootPower u K x)
    (hK : ∀ a, IsGroupLikeElem k (K a)) (hu : ∀ r, ∀ a ∈ (u r).support, a ∈ centralPart D)
    (hu0 : ∀ r, ((u r).sum fun _ c => c) = 0) : HasFiniteCohomology k H := by
  have := C.finiteDimensional hH
  exact hH.hasFiniteCohomology hK hu hu0 fun _ _ hm _ _ h hw =>
    C.regular_and_hasFiniteExt_cover lam hlam h (QuotientGroup.mk'_surjective _) hm hw

end FurtherTheorems.PointedHopf.PositiveComponents

end
