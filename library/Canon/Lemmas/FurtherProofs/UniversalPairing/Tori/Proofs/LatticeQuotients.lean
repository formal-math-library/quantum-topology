/-
Parabolic elements of different cusps are not conjugate in finite quotients.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Hyperbolic.CuspCommute
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.CuspMeridian
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.CuspQuotients

/-!
# Parabolic elements of different cusps in finite quotients

Let `Γ` be the group of a complete oriented hyperbolic 3-manifold of finite volume, and let `x` be
an element of a free abelian subgroup of rank two.  Then `x` is conjugate, in finite quotients of
`Γ` at almost all primes, only to those elements of free abelian subgroups of rank two of which a
conjugate commutes with `x`; and all these elements have order dividing the prime.

## Main results

* `UniversalPairing.exists_quotient_not_conj_of_commute`
-/

open Hyperbolic Hyperbolic.CompleteStructure

namespace UniversalPairing

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Powers of the meridian of a cusp are not conjugate to elements of other cusps in finite
quotients at almost all primes. -/
theorem exists_quotient_not_conj_cuspBasis [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving)
    (B : S.CuspBasis k) (i : Fin k) {a : ℕ} (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup S.Γ, K.Normal ∧ K.FiniteIndex ∧
      (∀ j (e : ℤ × ℤ), (B.meridian j ^ e.1 * B.longitude j ^ e.2) ^ p ∈ K) ∧
      ∀ j ≠ i, ∀ (e : ℤ × ℤ) γ,
        γ * (B.meridian j ^ e.1 * B.longitude j ^ e.2) * γ⁻¹ * (B.meridian i ^ a)⁻¹ ∉ K := by
  obtain ⟨g, α, β, M₀, e, H, -, hm, hl, -⟩ := B.exists_isHoroballTruncationBy
  have hD := H.isCuspData (h' := fun i => 2 / ‖β i‖)
    fun i => (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  have : Group.FG (otherGroup S.Γ) := Group.fg_of_surjective
    (f := (otherGroupEquiv S.Γ).toMonoidHom) (otherGroupEquiv S.Γ).surjective
  obtain ⟨N, hN⟩ := exists_quotient_not_conj_meridian hD H.isUniformizingGroup
    (S.exists_toIsometryEquiv_eq_of_le hΓ) i ha
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hK, hK', hu, hK''⟩ := hN p hp hNp
  have hmem : ∀ j (e : ℤ × ℤ), otherGroupEquiv S.Γ (B.meridian j ^ e.1 * B.longitude j ^ e.2) ∈
      Subgroup.closure {otherGroupEquiv S.Γ (B.meridian j), otherGroupEquiv S.Γ (B.longitude j)} :=
    fun j e => by
      rw [map_mul, map_zpow, map_zpow]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (.inl rfl)) _)
        (zpow_mem (Subgroup.subset_closure (.inr rfl)) _)
  simp only [hm, hl] at hmem
  refine ⟨K.comap (otherGroupEquiv S.Γ).toMonoidHom, inferInstance,
    ⟨(Subgroup.index_comap_of_surjective K (otherGroupEquiv S.Γ).surjective).trans_ne
      hK'.index_ne_zero⟩, fun j e => ?_, fun j hj e γ hγ => hK'' j hj _ (hmem j e)
        (otherGroupEquiv S.Γ γ) ?_⟩
  · rw [Subgroup.mem_comap, map_pow]
    exact hu j _ (hmem j e)
  · rw [← hm]
    simpa using hγ

/-- **Parabolic elements of different cusps are not conjugate in finite quotients** at almost all
primes, in which elements of free abelian subgroups of rank two have order dividing the prime. -/
theorem exists_quotient_not_conj_of_commute [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving)
    (hvol : S.volume < ⊤) {x x' : S.Γ} (hx : Commute x x')
    (hx' : ∀ m n : ℤ, x ^ m * x' ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup S.Γ, K.Normal ∧ K.FiniteIndex ∧
      ∀ y y' : S.Γ, Commute y y' → (∀ m n : ℤ, y ^ m * y' ^ n = 1 → m = 0 ∧ n = 0) →
        y ^ p ∈ K ∧ ((∀ γ, ¬ Commute (γ * y * γ⁻¹) x) → ∀ γ, γ * y * γ⁻¹ * x⁻¹ ∉ K) := by
  classical
  have hπ : Function.Surjective (moebius.subgroupComap S.Γ) := fun γ => by
    obtain ⟨A, hA⟩ := hΓ γ.2
    exact ⟨⟨A, show moebius A ∈ S.Γ by rw [hA]; exact γ.2⟩, Subtype.ext hA⟩
  obtain ⟨k, ⟨B⟩⟩ := S.exists_cuspBasis_of_le hΓ hvol
  obtain ⟨i, g, d, -, hd, -⟩ := B.exists_conj_eq_of_commute hπ hx.eq hx'
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 : x = 1 := by simpa using hd
    exact one_ne_zero (hx' 1 0 (by simp [h1])).1
  obtain ⟨B', hB'⟩ := exists_cuspBasis_meridian_pow B
    (d := fun l => if l = i then d else (1, 0)) fun l => by
      split_ifs
      · exact hd0
      · simp
  obtain ⟨⟨a, ha, hda⟩, -⟩ := hB' i
  rw [if_pos rfl, ← hd] at hda
  obtain ⟨N, hN⟩ := exists_quotient_not_conj_cuspBasis hΓ B' i ha
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hK, hK', hu, hK''⟩ := hN p hp hNp
  refine ⟨K, hK, hK', fun y y' hy hy' => ?_⟩
  obtain ⟨j, c, e, -, he, -⟩ := B.exists_conj_eq_of_commute hπ hy.eq hy'
  obtain ⟨e', he'⟩ := (hB' j).2 e
  refine ⟨?_, fun hxy γ hγ => ?_⟩
  · have h := hu j e'
    rw [← he', ← he, conj_pow] at h
    simpa [mul_assoc] using hK.conj_mem _ h c⁻¹
  · refine hK'' j ?_ e' (g * γ * c⁻¹) ?_
    · rintro rfl
      refine hxy (g⁻¹ * c) ?_
      have h := B.zpow_mul_zpow_add j e d
      rw [add_comm, B.zpow_mul_zpow_add j d e, ← hd, ← he] at h
      refine (commute_map_iff (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).1 ?_
      simpa [mul_assoc, Commute, SemiconjBy] using h.symm
    · rw [← he', ← he, ← hda]
      convert hK.conj_mem _ hγ g using 1
      group

end UniversalPairing
