import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.InvariantSubspace
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.InvariantState
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Minimal invariant subspaces

A multiplier `v` of `K(H) ⊗ A` has matrix coefficients `⟪ξ, v η⟫` in `A`. A closed subspace of `H`
is invariant under `v` exactly when no coefficient connects it with its orthogonal complement.
`Published.CompactQuantumGroup.IsMinimalInvariant` speaks of the minimal invariant subspaces of `v`,
and `QuantumCorep.IsMinimalInvariant` of those of a bounded sesquilinear map, such as the map of
matrix coefficients `QuantumCorep.coeff`. The second notion also asks for finite dimension. For the
unitary corepresentations of a compact quantum group this follows, and the two notions agree. For
other multipliers they need not: the unilateral shift gives an example.

## Main results

* `Published.Links.MinimalInvariant.isMinimalInvariant_iff_of_isUnitaryCorepresentation`: the two
  notions agree for unitary corepresentations of a compact quantum group.
* `Published.Links.MinimalInvariant.isMinimalInvariant_iff`: for any multiplier they agree up to
  finite dimension.
* `Published.Links.MinimalInvariant.exists_isMinimalInvariant_not_isMinimalInvariant`: a multiplier
  for which they differ.
* `Published.Links.MinimalInvariant.isMinimalInvariant_iff_forall_dual`: any bounded sesquilinear
  map.
-/

open CompactMatrixQuantumGroup CStarMinTensor InnerProductSpace MultiplierAlgebra QuantumCorep
open Published.Links.InvariantSubspace
open scoped InnerProductSpace

universe u

namespace Published.Links.MinimalInvariant

section Agreement

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {e : H} (he : ‖e‖ = 1) {v : 𝓜(ℂ, compactTensor H A)} {K : Submodule ℂ H}
include he

/-- A closed subspace is minimal among the nonzero invariant subspaces for the matrix coefficients
of a multiplier `v` in the sense of `QuantumCorep.IsMinimalInvariant` exactly when it is so for `v`
in the sense of `Published.CompactQuantumGroup.IsMinimalInvariant` and has finite dimension. -/
theorem isMinimalInvariant_iff [K.HasOrthogonalProjection] :
    QuantumCorep.IsMinimalInvariant (coeff e v) K ↔
      Published.CompactQuantumGroup.IsMinimalInvariant v K ∧ FiniteDimensional ℂ K := by
  constructor
  · rintro ⟨hne, hfin, hi, hmin⟩
    exact ⟨⟨(isInvariant_iff he).1 hi, hne, fun L _ hL h =>
      or_iff_not_imp_left.2 (hmin L hL ((isInvariant_iff he).2 h))⟩, hfin⟩
  · rintro ⟨⟨hi, hne, hmin⟩, hfin⟩
    refine ⟨hne, hfin, (isInvariant_iff he).2 hi, fun L hL h h0 => ?_⟩
    have := Submodule.finiteDimensional_of_le hL
    exact (hmin L hL ((isInvariant_iff he).1 h)).resolve_left h0

/-- **Minimal invariant subspaces.** For a unitary corepresentation `v` of a compact quantum group
the minimal invariant subspaces for the matrix coefficients of `v` in the sense of
`QuantumCorep.IsMinimalInvariant` are those of `v` in the sense of
`Published.CompactQuantumGroup.IsMinimalInvariant`. -/
theorem isMinimalInvariant_iff_of_isUnitaryCorepresentation [K.HasOrthogonalProjection]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : StandardForms.CompactQuantumGroup.IsCompactQuantumGroup Δ ∨
      ∃ (n : ℕ) (u : Matrix (Fin n) (Fin n) A), IsCompactMatrixQuantumGroup Δ u)
    (hv : IsUnitaryCorepresentation Δ v) :
    QuantumCorep.IsMinimalInvariant (coeff e v) K ↔
      Published.CompactQuantumGroup.IsMinimalInvariant v K := by
  refine (isMinimalInvariant_iff he).trans (and_iff_left_of_imp fun ⟨hi, hne, hmin⟩ => ?_)
  obtain ⟨L, hL, hLmin⟩ := exists_isMinimalInvariant_le ((isInvariant_iff he).2 hi) hne
    fun ξ hξ => by
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact ⟨rankOne ℂ ξ ξ, star_rankOne H ξ ξ, isCompactOperator_rankOne ξ ξ,
          fun p q => Subsingleton.elim _ _, by simp [inner_smul_right, hξ]⟩
      obtain ⟨h, hh, hl⟩ := StandardForms.CompactQuantumGroup.exists_invariant_state hΔ
      obtain ⟨T, hsa, hc, hi, hne⟩ := exists_compact_intertwiner he hh hl hv hξ
      exact ⟨T, hsa, hc, fun p q => by rw [hi, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq],
        hne⟩
  have := hLmin.2.1
  exact ((hmin L hL ((isInvariant_iff he).1 hLmin.2.2.1)).resolve_left hLmin.1) ▸ this

end Agreement

/-- For any bounded sesquilinear map `c`, the subspaces of `QuantumCorep.IsMinimalInvariant` are the
minimal ones among the nonzero subspaces of finite dimension that are invariant, as in
`Published.CompactQuantumGroup.IsInvariant`, under the multipliers `S ⊗ 1` for all the operators `S`
that belong to `c`. -/
theorem isMinimalInvariant_iff_forall_dual (A : Type u) [CStarAlgebra A] [Nontrivial A] {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : H →L⋆[ℂ] H →L[ℂ] E) (K : Submodule ℂ H) :
    QuantumCorep.IsMinimalInvariant c K ↔
      Minimal (fun L : Submodule ℂ H => L ≠ ⊥ ∧ FiniteDimensional ℂ L ∧ ∀ φ : StrongDual ℂ E,
        Published.CompactQuantumGroup.IsInvariant (opMultiplier A (dualOperator c φ))
          L.topologicalClosure) K := by
  simp only [← isInvariant_iff_forall_dual]
  refine ⟨fun ⟨hne, hfin, hi, hmin⟩ => ⟨⟨hne, hfin, hi⟩, fun L hL hle => ?_⟩,
    fun ⟨⟨hne, hfin, hi⟩, hmin⟩ => ⟨hne, hfin, hi, fun L hle hL h0 => ?_⟩⟩
  · exact (hmin L hle hL.2.2 hL.1).ge
  · exact hle.antisymm (hmin ⟨h0, Submodule.finiteDimensional_of_le hle, hL⟩ hle)

section Shift

/-- The standard basis of the space of square summable sequences. -/
noncomputable def std (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n 1

/-- The entries of a sequence are its inner products with the standard basis. -/
theorem inner_std (n : ℕ) (x : lp (fun _ : ℕ => ℂ) 2) : ⟪std n, x⟫_ℂ = x n := by
  rw [std, lp.inner_single_left]
  simp

/-- The standard basis is orthonormal. -/
theorem orthonormal_std : Orthonormal ℂ std := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_std, std, lp.single_apply, Pi.single_apply]

/-- The unilateral shift of square summable sequences. -/
noncomputable def shift : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (orthonormal_std.comp _ Nat.succ_injective).orthogonalFamily.linearIsometry

/-- The shift moves every vector of the standard basis to the next one. -/
theorem shift_std (n : ℕ) : shift (std n) = std (n + 1) := by
  rw [shift, std, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- The first entry of a shifted sequence is zero. -/
theorem inner_shift_std_zero (x : lp (fun _ : ℕ => ℂ) 2) : ⟪shift x, std 0⟫_ℂ = 0 := by
  have h : ContinuousLinearMap.adjoint shift.toContinuousLinearMap (std 0) = 0 :=
    lp.ext (funext fun n => by
      rw [← inner_std, ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap, shift_std, orthonormal_std.2 n.succ_ne_zero]
      rfl)
  rw [← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_right, h,
    inner_zero_right]

/-- A closed subspace that reduces the shift is zero or the whole space. -/
theorem eq_bot_or_eq_top {L : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)} [L.HasOrthogonalProjection]
    (h : ∀ x ∈ L, ∀ y ∈ Lᗮ, ⟪x, shift y⟫_ℂ = 0 ∧ ⟪y, shift x⟫_ℂ = 0) : L = ⊥ ∨ L = ⊤ := by
  have h1 : ∀ x ∈ L, shift x ∈ L := fun x hx => by
    rw [← L.orthogonal_orthogonal]
    exact fun y hy => (h x hx y hy).2
  have h2 : ∀ y ∈ Lᗮ, shift y ∈ Lᗮ := fun y hy x hx => (h x hx y hy).1
  obtain ⟨a, ha, b, hb, hab⟩ := L.exists_add_mem_mem_orthogonal (std 0)
  have h3 : ∀ n, a (n + 1) = 0 := fun n => by
    obtain ⟨c, hc, d, hd, hcd⟩ := L.exists_add_mem_mem_orthogonal (std n)
    have h4 := inner_shift_std_zero c
    rw [hab, inner_add_right, Submodule.inner_right_of_mem_orthogonal (h1 c hc) hb, add_zero] at h4
    rw [← inner_std, ← shift_std, hcd, map_add, inner_add_left,
      Submodule.inner_left_of_mem_orthogonal ha (h2 d hd), add_zero, h4]
  have h5 : a = a 0 • std 0 := lp.ext (funext fun n => by
    cases n with
    | zero => simp [std, lp.single_apply]
    | succ n => simp [std, lp.single_apply, h3])
  by_cases h0 : a 0 = 0
  · rw [h0, zero_smul] at h5
    rw [h5, zero_add] at hab
    have h6 : ∀ n, std n ∈ Lᗮ := fun n => by
      induction n with
      | zero => exact hab ▸ hb
      | succ n ih => exact shift_std n ▸ h2 _ ih
    exact .inl ((Submodule.eq_bot_iff L).2 fun x hx => lp.ext (funext fun n => by
      rw [← inner_std, Submodule.inner_left_of_mem_orthogonal hx (h6 n)]
      rfl))
  · have h6 : ∀ n, std n ∈ L := fun n => by
      induction n with
      | zero => exact (L.smul_mem_iff h0).1 (h5 ▸ ha)
      | succ n ih => exact shift_std n ▸ h1 _ ih
    exact .inr (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun x hx =>
      lp.ext (funext fun n => by
        rw [← inner_std, Submodule.inner_right_of_mem_orthogonal (h6 n) hx]
        rfl)))

/-- For the multiplier `S ⊗ 1` given by the unilateral shift `S` the space of square summable
sequences is a minimal invariant subspace in the sense of
`Published.CompactQuantumGroup.IsMinimalInvariant`, but not in the sense of
`QuantumCorep.IsMinimalInvariant`, as its dimension is infinite. -/
theorem exists_isMinimalInvariant_not_isMinimalInvariant :
    ∃ v : 𝓜(ℂ, compactTensor (lp (fun _ : ℕ => ℂ) 2) ℂ),
      Published.CompactQuantumGroup.IsMinimalInvariant v ⊤ ∧
        ¬ QuantumCorep.IsMinimalInvariant (coeff (std 0) v) ⊤ := by
  have he : ‖std 0‖ = 1 := orthonormal_std.1 0
  refine ⟨opMultiplier ℂ shift.toContinuousLinearMap, ⟨(isInvariant_iff he).1 ?_, ?_, ?_⟩, ?_⟩
  · intro k _ x hx
    rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx
    rw [hx]
    exact ⟨map_zero _, by rw [map_zero]; rfl⟩
  · intro h
    have h1 : std 0 ∈ (⊤ : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)) := trivial
    rw [h, Submodule.mem_bot] at h1
    rw [h1, norm_zero] at he
    exact zero_ne_one he
  · refine fun L _ _ hL => eq_bot_or_eq_top fun x hx y hy => ?_
    have h := (isInvariant_iff he).2 hL x hx y hy
    simpa only [coeff_opMultiplier he, smul_eq_mul, mul_one,
      LinearIsometry.coe_toContinuousLinearMap] using h
  · rintro ⟨-, h, -⟩
    have h1 : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) :=
      Module.Finite.equiv Submodule.topEquiv
    exact not_finite_iff_infinite.2 inferInstance orthonormal_std.linearIndependent.finite

end Shift

end Published.Links.MinimalInvariant
