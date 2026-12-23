import Canon.Lemmas.Links2.PrincipalPart.NewPart
import Canon.Lemmas.Subfactor.Gap.ForkData

/-!
# The end of a chain and a fork of a λ-lattice

The proofs on triple points describe the beginning of the principal graph of a λ-lattice in the
algebras of its first row `A 0 0 ⊆ A 0 1 ⊆ ⋯`, and that of the dual principal graph in those of the
second row `A 1 1 ⊆ A 1 2 ⊆ ⋯`. In both rows a chain ends at a level with the projection `ν` when
the new part of the level is the line of `ν`, and there is a fork when the next new part is the
plane of two orthogonal projections.

## Main results

* `Published2.Links.ForkData.isChainTop_iff`, `Published2.Links.ForkData.isForkData_iff`
* `Published2.Links.ForkData.isDualChainTop_iff`, `Published2.Links.ForkData.isDualForkData_iff`
-/

open Submodule Published2.PrincipalPart

namespace Published2.Links.ForkData

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
  {n : ℕ} {ν p q : 𝔄}

section Tower

variable {M : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄}

/-- A projection that kills the old part on the left kills it on the right. -/
theorem mul_eq_zero_of_mul_eq_zero (he : ∀ n, star (e (n + 1)) = e (n + 1))
    (hp : IsStarProjection p) (h : ∀ j ∈ oldPart M e n, p * j = 0) :
    ∀ j ∈ oldPart M e n, j * p = 0 := fun j hj => by
  have := congrArg star (h _ (star_mem_oldPart he hj))
  rwa [star_mul, star_star, hp.isSelfAdjoint.star_eq, star_zero] at this

include L

/-- The new part of a level is the line of the projection `ν` exactly when the level is the sum of
the scalars and the old part, and `ν` is a unit modulo the old part that kills it. -/
theorem newPart_eq_span_singleton_iff [FiniteDimensional ℂ (M n)] (he : ∀ n, e (n + 1) ∈ M (n + 2))
    (he' : ∀ n, star (e (n + 1)) = e (n + 1)) (hν : IsStarProjection ν) :
    newPart M e n = span ℂ {ν} ↔ (∀ x ∈ M n, ∃ c : ℂ, x - c • 1 ∈ oldPart M e n) ∧ ν ∈ M n ∧
      1 - ν ∈ oldPart M e n ∧ ∀ j ∈ oldPart M e n, ν * j = 0 := by
  constructor
  · intro h
    have hν' : ν ∈ newPart M e n := h ▸ mem_span_singleton_self ν
    have h1 : 1 - ν ∈ oldPart M e n := by
      obtain ⟨x, hx, hx'⟩ := exists_sub_mem_newPart L he he' (one_mem (M n))
      rw [h, mem_span_singleton] at hx'
      obtain ⟨c, hc⟩ := hx'
      have h2 := congrArg (· * ν) hc
      simp only [smul_mul_assoc, hν.isIdempotentElem.eq, sub_mul, one_mul, (hν'.2 x hx).1,
        sub_zero] at h2
      rwa [← h2, hc, sub_sub_cancel]
    refine ⟨fun x hx => ?_, hν'.1, h1, fun j hj => (hν'.2 j hj).2⟩
    obtain ⟨y, hy, hy'⟩ := exists_sub_mem_newPart L he he' hx
    rw [h, mem_span_singleton] at hy'
    obtain ⟨c, hc⟩ := hy'
    refine ⟨c, ?_⟩
    have h2 : x - c • 1 = y - c • (1 - ν) := by
      rw [smul_sub, hc]
      abel
    rw [h2]
    exact sub_mem hy (smul_mem _ c h1)
  · rintro ⟨hM, hν', h1, h0⟩
    have h0' := mul_eq_zero_of_mul_eq_zero he' hν h0
    refine le_antisymm (fun y hy => ?_)
      ((span_singleton_le_iff_mem _ _).2 ⟨hν', fun x hx => ⟨h0' x hx, h0 x hx⟩⟩)
    obtain ⟨c, hc⟩ := hM y hy.1
    have h2 := (hy.2 _ h1).2
    have h3 := h0' _ hc
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero, ← h2] at h3
    exact mem_span_singleton.2 ⟨c, h3.symm⟩

/-- The new part of a level is the plane of the orthogonal projections `p` and `q` exactly when both
of them kill the old part and span left ideals of the level, and `p + q` is a unit modulo the old
part. -/
theorem newPart_eq_span_pair_iff [FiniteDimensional ℂ (M n)] (he : ∀ n, e (n + 1) ∈ M (n + 2))
    (he' : ∀ n, star (e (n + 1)) = e (n + 1)) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p * q = 0) : newPart M e n = span ℂ {p, q} ↔ (p ∈ M n ∧ q ∈ M n) ∧
      ((∀ x ∈ M n, ∃ c : ℂ, x * p = c • p) ∧ ∀ x ∈ M n, ∃ c : ℂ, x * q = c • q) ∧
      ((∀ j ∈ oldPart M e n, p * j = 0) ∧ ∀ j ∈ oldPart M e n, q * j = 0) ∧
      1 - (p + q) ∈ oldPart M e n := by
  have hqp : q * p = 0 := by
    rw [← hp.isSelfAdjoint.star_eq, ← hq.isSelfAdjoint.star_eq, ← star_mul, hpq, star_zero]
  constructor
  · intro h
    have hp' : p ∈ newPart M e n := h ▸ subset_span (Set.mem_insert p {q})
    have hq' : q ∈ newPart M e n := h ▸ subset_span (Set.mem_insert_of_mem p rfl)
    refine ⟨⟨hp'.1, hq'.1⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩,
      ⟨fun j hj => (hp'.2 j hj).2, fun j hj => (hq'.2 j hj).2⟩, ?_⟩
    · have h1 := mul_mem_newPart hx hp'
      rw [h, mem_span_pair] at h1
      obtain ⟨a, b, hab⟩ := h1
      have h2 := congrArg (· * p) hab
      simp only [add_mul, smul_mul_assoc, mul_assoc, hp.isIdempotentElem.eq, hqp, smul_zero,
        add_zero] at h2
      exact ⟨a, h2.symm⟩
    · have h1 := mul_mem_newPart hx hq'
      rw [h, mem_span_pair] at h1
      obtain ⟨a, b, hab⟩ := h1
      have h2 := congrArg (· * q) hab
      simp only [add_mul, smul_mul_assoc, mul_assoc, hq.isIdempotentElem.eq, hpq, smul_zero,
        zero_add] at h2
      exact ⟨b, h2.symm⟩
    · obtain ⟨x, hx, hx'⟩ := exists_sub_mem_newPart L he he' (one_mem (M n))
      rw [h, mem_span_pair] at hx'
      obtain ⟨a, b, hab⟩ := hx'
      have h1 := congrArg (· * p) hab
      have h2 := congrArg (· * q) hab
      simp only [add_mul, smul_mul_assoc, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp,
        smul_zero, add_zero, zero_add, sub_mul, one_mul, (hp'.2 x hx).1, (hq'.2 x hx).1,
        sub_zero] at h1 h2
      rwa [← h1, ← h2, hab, sub_sub_cancel]
  · rintro ⟨⟨hpM, hqM⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, h1⟩
    refine le_antisymm (fun y hy => ?_) (span_le.2 ?_)
    · obtain ⟨a, ha⟩ := hp1 y hy.1
      obtain ⟨b, hb⟩ := hq1 y hy.1
      have h2 := (hy.2 _ h1).2
      rw [mul_sub, mul_one, mul_add, ha, hb, sub_eq_zero] at h2
      exact mem_span_pair.2 ⟨a, b, h2.symm⟩
    · rintro _ (rfl | rfl)
      exacts [⟨hpM, fun x hx => ⟨mul_eq_zero_of_mul_eq_zero he' hp hp2 x hx, hp2 x hx⟩⟩,
        ⟨hqM, fun x hx => ⟨mul_eq_zero_of_mul_eq_zero he' hq hq2 x hx, hq2 x hx⟩⟩]

end Tower

/-- The Jones projections are self-adjoint. -/
theorem star_e (n : ℕ) : star (L.e (n + 1)) = L.e (n + 1) :=
  (L.e_isStarProjection _ (by omega)).isSelfAdjoint

/-! ### The first row -/

/-- In the first row the old parts are the ideals that the Jones projections generate. -/
theorem oldPart_first_row (n : ℕ) : oldPart (L.alg 0) L.e n = L.basicIdeal n := by
  match n with
  | 0 | 1 =>
    refine (span_eq_bot.2 ?_).symm
    rintro _ ⟨x, -, y, -, rfl⟩
    simp [L.e_zero]
  | n + 2 => rfl

/-- For every λ-lattice, `ν` is the end of a chain at level `n` in the sense of the proofs exactly
when `ν` is a projection and the new part of the level `n` of the first row is the line of `ν`. -/
theorem isChainTop_iff :
    L.IsChainTop n ν ↔ IsStarProjection ν ∧ newPart (L.alg 0) L.e n = span ℂ {ν} := by
  have := L.alg_finite 0 n
  refine Iff.trans ?_ (and_congr_right fun hν =>
    (newPart_eq_span_singleton_iff L L.e_succ_mem_alg_zero (star_e L) hν).symm)
  have h0 := mul_eq_zero_of_mul_eq_zero (M := L.alg 0) (n := n) (p := ν) (star_e L)
  rw [oldPart_first_row] at h0 ⊢
  exact ⟨fun h => ⟨h.proj, h.dec, h.mem, h.one_sub_mem, h.mul_eq_zero⟩, fun ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h2, h3, h1, h4, h5, h0 h1 h5⟩⟩

/-- For every λ-lattice, the projections `ν`, `p` and `q` form a fork at level `n` in the sense of
the proofs exactly when the new part of the level `n - 1` of the first row is the line of `ν` and
that of the level `n` is the plane of `p` and `q`, two orthogonal projections that are not zero. -/
theorem isForkData_iff : L.IsForkData n ν p q ↔
    (IsStarProjection ν ∧ newPart (L.alg 0) L.e (n - 1) = span ℂ {ν}) ∧
      (IsStarProjection p ∧ IsStarProjection q ∧ p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0) ∧
      newPart (L.alg 0) L.e n = span ℂ {p, q} := by
  have := L.alg_finite 0 n
  refine Iff.trans ?_ (and_congr (isChainTop_iff L) (and_congr_right fun h =>
    (newPart_eq_span_pair_iff L L.e_succ_mem_alg_zero (star_e L) h.1 h.2.1 h.2.2.2.2).symm))
  have h0 (p : 𝔄) := mul_eq_zero_of_mul_eq_zero (M := L.alg 0) (n := n) (p := p) (star_e L)
  rw [oldPart_first_row] at h0 ⊢
  exact ⟨fun h => ⟨h.top, ⟨h.p_proj, h.q_proj, h.p_ne, h.q_ne, h.p_mul_q⟩, ⟨h.p_mem, h.q_mem⟩,
    ⟨h.mul_p, h.mul_q⟩, ⟨h.p_mul, h.q_mul⟩, h.one_sub_mem⟩,
    fun ⟨ht, ⟨hp, hq, hp0, hq0, hpq⟩, hM, h1, h2, h3⟩ => ⟨ht, hM.1, hM.2, hp, hq, hp0, hq0, hpq,
      h1.1, h1.2, h2.1, h2.2, h0 p hp h2.1, h0 q hq h2.2, h3⟩⟩

/-! ### The second row -/

/-- In the second row the old parts are the ideals of the dual lattice. -/
theorem oldPart_second_row (n : ℕ) :
    oldPart (fun n => L.alg 1 (n + 1)) (fun n => L.e (n + 1)) n = L.dualIdeal n := by
  rw [LambdaLattice.dualIdeal, ← oldPart_first_row]
  match n with
  | 0 | 1 => exact (Submodule.map_bot _).symm
  | n + 2 =>
    refine le_antisymm (span_le.2 ?_) (map_le_iff_le_comap.2 (span_le.2 ?_))
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨⟨x, _, hx⟩ * L.dual.e (n + 1) * ⟨y, _, hy⟩, subset_span ⟨_, hx, _, hy, rfl⟩, ?_⟩
      exact congrArg (x * · * y) (L.dual_e (by omega))
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact subset_span ⟨x, hx, y, hy, congrArg (x.1 * · * y.1) (L.dual_e (by omega))⟩

/-- The Jones projections of the second row lie in it. -/
theorem e_mem_second_row (n : ℕ) : L.e (n + 1 + 1) ∈ L.alg 1 (n + 2 + 1) :=
  L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem (n + 2) (by omega))

/-- For every λ-lattice, `ν` is the end of a chain at level `n` of the dual lattice in the sense of
the proofs exactly when `ν` is a projection and the new part of the level `n` of the second row is
the line of `ν`. -/
theorem isDualChainTop_iff : L.IsDualChainTop n ν ↔ IsStarProjection ν ∧
    newPart (fun n => L.alg 1 (n + 1)) (fun n => L.e (n + 1)) n = span ℂ {ν} := by
  have := L.alg_finite 1 (n + 1)
  refine Iff.trans ?_ (and_congr_right fun hν =>
    (newPart_eq_span_singleton_iff L (M := fun n => L.alg 1 (n + 1)) (e := fun n => L.e (n + 1))
      (e_mem_second_row L) (fun n => star_e L _) hν).symm)
  rw [oldPart_second_row]
  exact ⟨fun h => ⟨h.proj, h.dec, h.mem, h.one_sub_mem, h.mul_eq_zero⟩, fun ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h2, h3, h1, h4, h5⟩⟩

/-- For every λ-lattice, the projections `ν`, `p` and `q` form a fork at level `n` of the dual
lattice in the sense of the proofs exactly when the new part of the level `n - 1` of the second row
is the line of `ν` and that of the level `n` is the plane of `p` and `q`, two orthogonal projections
that are not zero. -/
theorem isDualForkData_iff : L.IsDualForkData n ν p q ↔
    (IsStarProjection ν ∧
      newPart (fun n => L.alg 1 (n + 1)) (fun n => L.e (n + 1)) (n - 1) = span ℂ {ν}) ∧
      (IsStarProjection p ∧ IsStarProjection q ∧ p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0) ∧
      newPart (fun n => L.alg 1 (n + 1)) (fun n => L.e (n + 1)) n = span ℂ {p, q} := by
  have := L.alg_finite 1 (n + 1)
  refine Iff.trans ?_ (and_congr (isDualChainTop_iff L) (and_congr_right fun h =>
    (newPart_eq_span_pair_iff L (M := fun n => L.alg 1 (n + 1)) (e := fun n => L.e (n + 1))
      (e_mem_second_row L) (fun n => star_e L _) h.1 h.2.1 h.2.2.2.2).symm))
  have h0 (p : 𝔄) := mul_eq_zero_of_mul_eq_zero (M := fun n => L.alg 1 (n + 1))
    (e := fun n => L.e (n + 1)) (n := n) (p := p) fun n => star_e L _
  rw [oldPart_second_row] at h0 ⊢
  exact ⟨fun h => ⟨h.top, ⟨h.p_proj, h.q_proj, h.p_ne, h.q_ne, h.p_mul_q⟩, ⟨h.p_mem, h.q_mem⟩,
    ⟨h.mul_p, h.mul_q⟩, ⟨h.p_mul, h.q_mul⟩, h.one_sub_mem⟩,
    fun ⟨ht, ⟨hp, hq, hp0, hq0, hpq⟩, hM, h1, h2, h3⟩ => ⟨ht, hM.1, hM.2, hp, hq, hp0, hq0, hpq,
      h1.1, h1.2, h2.1, h2.2, h0 p hp h2.1, h0 q hq h2.2, h3⟩⟩

end Published2.Links.ForkData
