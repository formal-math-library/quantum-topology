import Canon.Lemmas.Subfactor.Gap.LevelCount

/-!
# Multiplicities through an intermediate algebra

If a finite-dimensional algebra sits in a larger one, the multiplicity of a projection `p` of the
smaller in a projection `r` of the larger is the sum, over the classes `q` of minimal projections
of the smaller, of the multiplicity of `p` in `q` times that of `q` in `r`: inclusion matrices
multiply. The inclusion is given by a star-homomorphism between the unions of two λ-lattices, so
that the smaller algebra may belong to the dual lattice.

## Main results

* `LambdaLattice.ProjectionEquiv.map_of_mem`: homomorphisms carry equivalent projections to
  equivalent ones.
* `LambdaLattice.finrank_corner_eq_sum_through`: the product of inclusion matrices.
-/

open Module

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

omit [StarModule ℂ 𝔄] [StarModule ℂ 𝔅] in
/-- A star-homomorphism carries projections to projections. -/
theorem isStarProjection_apply (φ : 𝔅 →⋆ₐ[ℂ] 𝔄) {p : 𝔅} (hp : IsStarProjection p) :
    IsStarProjection (φ p) :=
  ⟨show φ p * φ p = φ p by rw [← map_mul, hp.isIdempotentElem.eq],
    show star (φ p) = φ p by rw [← map_star, hp.isSelfAdjoint.star_eq]⟩

/-- A star-homomorphism carries equivalent projections to equivalent ones. -/
theorem ProjectionEquiv.map_of_mem (φ : 𝔅 →⋆ₐ[ℂ] 𝔄) {B : StarSubalgebra ℂ 𝔅}
    {C : StarSubalgebra ℂ 𝔄} (hBC : ∀ x ∈ B, φ x ∈ C) {p q : 𝔅}
    (h : ProjectionEquiv B p q) : ProjectionEquiv C (φ p) (φ q) := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨φ v, hBC v hv, by rw [← map_star, ← map_mul, h1], by rw [← map_star, ← map_mul, h2]⟩

/-- Inclusion matrices multiply: the multiplicity of `φ p` in `r` is the sum over the classes
`q j` of minimal projections below `p` of the multiplicity of `p` in `q j` times that of
`φ (q j)` in `r`. -/
theorem finrank_corner_eq_sum_through (L : LambdaLattice 𝔄) (M : LambdaLattice 𝔅)
    (φ : 𝔅 →⋆ₐ[ℂ] 𝔄) {k n : ℕ} (hφ : ∀ x ∈ M.alg 0 k, φ x ∈ L.alg 0 n) {ι : Type*}
    (s : Finset ι) (q : ι → 𝔅) (hq : ∀ j ∈ s, IsMinimalProjection (M.alg 0 k) (q j))
    (hne : ∀ i ∈ s, ∀ j ∈ s, ProjectionEquiv (M.alg 0 k) (q i) (q j) → i = j)
    {p : 𝔅} (hp : p ∈ M.alg 0 k) (hpp : IsStarProjection p)
    (hall : ∀ r', IsMinimalProjection (M.alg 0 k) r' → p * r' = r' →
      ∃ j ∈ s, ProjectionEquiv (M.alg 0 k) r' (q j))
    {r : 𝔄} (hr : star r = r) :
    finrank ℂ (L.corner n (φ p) r) =
      ∑ j ∈ s, finrank ℂ (M.corner k p (q j)) * finrank ℂ (L.corner n (φ (q j)) r) := by
  classical
  have := M.alg_finite 0 k
  suffices H : ∀ N : ℕ, ∀ p : 𝔅, p ∈ M.alg 0 k → IsStarProjection p →
      (∀ r', IsMinimalProjection (M.alg 0 k) r' → p * r' = r' →
        ∃ j ∈ s, ProjectionEquiv (M.alg 0 k) r' (q j)) →
      finrank ℂ ((M.alg 0 k).toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ p)) = N →
      finrank ℂ (L.corner n (φ p) r) =
        ∑ j ∈ s, finrank ℂ (M.corner k p (q j)) * finrank ℂ (L.corner n (φ (q j)) r) from
    H _ p hp hpp hall rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hp hpp hall hN
    by_cases hp0 : p = 0
    · subst hp0
      have hz : L.corner n 0 r = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        obtain ⟨x, -, rfl⟩ := (L.mem_corner n).1 hz
        rw [zero_mul, zero_mul]
        exact zero_mem _
      rw [map_zero, hz, finrank_bot]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      have hz' : M.corner k 0 (q j) = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        obtain ⟨x, -, rfl⟩ := (M.mem_corner k).1 hz
        rw [zero_mul, zero_mul]
        exact zero_mem _
      rw [hz', finrank_bot, zero_mul]
    · obtain ⟨q₀, hq₀, hpq₀⟩ := M.exists_isMinimalProjection_mul_eq (M.alg 0 k) hp hpp hp0
      obtain ⟨hq₀B, hq₀q, hq₀0, -⟩ := id hq₀
      have hq₀p : q₀ * p = q₀ := by
        have := congrArg star hpq₀
        rwa [star_mul, hq₀q.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
      have hp'B : p - q₀ ∈ M.alg 0 k := sub_mem hp hq₀B
      have hp' : IsStarProjection (p - q₀) := hq₀q.sub_of_mul_eq_left hpp hq₀p
      have h₁₂ : (p - q₀) * q₀ = 0 := by rw [sub_mul, hpq₀, hq₀q.isIdempotentElem.eq, sub_self]
      have h₂₁ : q₀ * (p - q₀) = 0 := by rw [mul_sub, hq₀p, hq₀q.isIdempotentElem.eq, sub_self]
      have hpp' : p * (p - q₀) = p - q₀ := by rw [mul_sub, hpp.isIdempotentElem.eq, hpq₀]
      have hp'p : (p - q₀) * p = p - q₀ := by rw [sub_mul, hpp.isIdempotentElem.eq, hq₀p]
      have hne' : p - q₀ ≠ p := fun h => hq₀0 (by simpa using h)
      have ih' := ih _
        (hN ▸ finrank_map_mulLeft_lt (M.alg 0 k) hp'B hp'.isIdempotentElem hpp' hp'p hne')
        (p - q₀) hp'B hp'
        (fun r' hr'm hr'' => hall r' hr'm (by rw [← hr'', ← mul_assoc, hpp'])) rfl
      obtain ⟨j₀, hj₀, hequiv⟩ := hall q₀ hq₀ hpq₀
      have hlhs : finrank ℂ (L.corner n (φ p) r) =
          finrank ℂ (L.corner n (φ (p - q₀)) r) + finrank ℂ (L.corner n (φ (q j₀)) r) := by
        have h := L.finrank_corner_add n r (hφ _ hp'B) (hφ _ hq₀B)
          (isStarProjection_apply φ hp').isIdempotentElem
          (isStarProjection_apply φ hq₀q).isIdempotentElem
          (by rw [← map_mul, h₁₂, map_zero]) (by rw [← map_mul, h₂₁, map_zero])
        rw [← map_add, sub_add_cancel] at h
        have hq₀φ := isStarProjection_apply φ hq₀q
        have hjφ := isStarProjection_apply φ (hq j₀ hj₀).2.1
        rw [h, L.finrank_corner_comm n hjφ.isSelfAdjoint.star_eq hr,
          L.finrank_corner_comm n hq₀φ.isSelfAdjoint.star_eq hr,
          L.finrank_corner_eq_of_projectionEquiv_right n r hq₀φ hjφ (hequiv.map_of_mem φ hφ)]
      have hone : ∀ j ∈ s, finrank ℂ (M.corner k q₀ (q j)) = if j = j₀ then 1 else 0 := by
        intro j hj
        split_ifs with hjj
        · rw [hjj]
          exact M.finrank_corner_of_projectionEquiv k hq₀ (hq j₀ hj₀).2.1 hequiv
        · rw [M.corner_eq_bot_of_not_projectionEquiv k hq₀ (hq j hj) fun h =>
            hjj (hne j hj j₀ hj₀ (h.symm.trans (hq j hj).2.1.isIdempotentElem
              (hq j₀ hj₀).2.1.isIdempotentElem hequiv)), finrank_bot]
      have hterm : ∀ j ∈ s,
          finrank ℂ (M.corner k p (q j)) * finrank ℂ (L.corner n (φ (q j)) r) =
            finrank ℂ (M.corner k (p - q₀) (q j)) * finrank ℂ (L.corner n (φ (q j)) r) +
              if j = j₀ then finrank ℂ (L.corner n (φ (q j)) r) else 0 := by
        intro j hj
        have h := M.finrank_corner_add k (q j) hp'B hq₀B hp'.isIdempotentElem
          hq₀q.isIdempotentElem h₁₂ h₂₁
        rw [sub_add_cancel] at h
        rw [h, hone j hj, add_mul]
        split_ifs <;> simp
      rw [hlhs, ih', Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq' s j₀, if_pos hj₀]

end LambdaLattice
