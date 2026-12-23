import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Lemmas.FurtherTheorems.IndexFour.MarkovTrace

/-!
# The trace of a λ-lattice of finite depth is extremal

A trace on the union of a λ-lattice that is dominated by the trace of the lattice satisfies the
Markov condition, so its quotient by the trace of the lattice at a minimal projection depends only
on the vertex of the principal graph. If the graph is finite there is a smallest quotient `c`. The
difference with `c` times the trace of the lattice is a positive trace that vanishes at a non-zero
projection. By the Markov condition it vanishes at one of each lower level, down to the unit, and is
zero.

## Main results

* `FurtherTheorems.IndexFour.isExtremalOn_of_hasFiniteDepth`
-/

open Module LambdaLattice
open scoped ComplexOrder

namespace FurtherTheorems.IndexFour

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {F : 𝔄 →ₗ[ℂ] ℂ}

/-- The trace of a λ-lattice is non-negative at the squares. -/
theorem tr_star_mul_self_nonneg (L : LambdaLattice 𝔄) (x : 𝔄) : 0 ≤ L.tr (star x * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos x hx
    exact h ▸ Complex.zero_le_real.2 hr.le

/-- A trace that is non-negative at the minimal projections of a finite-dimensional algebra is
non-negative at its squares. -/
theorem nonneg_of_forall_isMinimalProjection (L : LambdaLattice 𝔄)
    (hF : ∀ x y, F (x * y) = F (y * x)) {B : StarSubalgebra ℂ 𝔄} [FiniteDimensional ℂ B]
    (h : ∀ q, IsMinimalProjection B q → 0 ≤ F q) {x : 𝔄} (hx : x ∈ B) : 0 ≤ F (star x * x) := by
  suffices H : ∀ n, ∀ p ∈ B, IsStarProjection p →
      finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ p)) = n →
        0 ≤ F (star x * (p * x)) by
    simpa using H _ 1 (one_mem _) (.one _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro p hp hpp rfl
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    obtain ⟨q, hq, hpq⟩ := L.exists_isMinimalProjection_mul_eq B hp hpp hp0
    have hqp : q * p = q := by
      simpa [hpp.isSelfAdjoint.star_eq, hq.2.1.isSelfAdjoint.star_eq] using congrArg star hpq
    have hqq := hq.2.1.isIdempotentElem.eq
    have hu : IsStarProjection (p - q) := hq.2.1.sub_of_mul_eq_left hpp hqp
    obtain ⟨c, hc⟩ := hq.2.2.2 (x * star x) (mul_mem hx (star_mem hx))
    have hc0 : 0 ≤ c := by
      obtain ⟨r, hr, hqr⟩ := L.exists_tr_eq_pos hq.2.1 hq.2.2.1
      have h1 := tr_star_mul_self_nonneg L (star x * q)
      rw [star_mul, star_star, hq.2.1.isSelfAdjoint.star_eq,
        show q * x * (star x * q) = q * (x * star x) * q by noncomm_ring, hc, map_smul, hqr,
        smul_eq_mul] at h1
      have h2 := mul_nonneg h1 (Complex.zero_le_real.2 (inv_nonneg.2 hr.le))
      rwa [Complex.ofReal_inv, mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.2 hr.ne')] at h2
    have h1 : F (star x * (q * x)) = c * F q := by
      rw [← smul_eq_mul c, ← map_smul, ← hc,
        show star x * (q * x) = star x * q * (q * x) by
          rw [mul_assoc (star x), ← mul_assoc q q, hqq], hF]
      congr 1
      noncomm_ring
    have h2 : F (star x * (p * x)) = c * F q + F (star x * ((p - q) * x)) := by
      rw [← h1, ← map_add]
      congr 1
      noncomm_ring
    rw [h2]
    refine add_nonneg (mul_nonneg hc0 (h q hq)) (ih _ ?_ _ (sub_mem hp hq.1) hu rfl)
    refine finrank_map_mulLeft_lt B (sub_mem hp hq.1) hu.isIdempotentElem ?_ ?_ fun h0 =>
      hq.2.2.1 (by simpa using h0)
    · rw [mul_sub, hpp.isIdempotentElem.eq, hpq]
    · rw [sub_mul, hpp.isIdempotentElem.eq, hqp]

/-- A positive trace that vanishes at a projection vanishes at its multiples. -/
theorem apply_mul_eq_zero (hF : ∀ x y, F (x * y) = F (y * x)) (h0 : ∀ x, 0 ≤ F (star x * x))
    {p : 𝔄} (hp : IsStarProjection p) (h : F p = 0) (z : 𝔄) : F (p * z) = 0 := by
  have hpp := hp.isIdempotentElem.eq
  let Φ : (⊤ : StarSubalgebra ℂ 𝔄) →ₗ[ℂ] ℂ :=
    (F.comp ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ p))).comp
      (⊤ : StarSubalgebra ℂ 𝔄).subtype.toAlgHom.toLinearMap
  have hΦ : ∀ x, Φ x = F (p * (x * p)) := fun x => rfl
  have h1 := normSq_apply_le Φ (fun x => by
    obtain ⟨r, hr, h3⟩ := RCLike.nonneg_iff_exists_ofReal.1 (h0 (x * p))
    refine ⟨r, hr, .trans ?_ h3.symm⟩
    rw [hΦ, star_mul, hp.isSelfAdjoint.star_eq]
    exact congrArg F (by push_cast; noncomm_ring)) ⟨z, trivial⟩
  have h2 : F (p * z) = Φ ⟨z, trivial⟩ := by rw [hΦ, ← mul_assoc, hF (p * z) p, ← mul_assoc, hpp]
  have h3 : Φ 1 = 0 := by rw [hΦ, OneMemClass.coe_one, one_mul, hpp, h]
  rw [h3, Complex.zero_re, zero_mul] at h1
  rw [h2, Complex.normSq_eq_zero.1 (le_antisymm h1 (Complex.normSq_nonneg _))]

/-- A positive trace with the Markov condition that vanishes at a non-zero projection of a level
vanishes at one of the level below. -/
theorem exists_isStarProjection_apply_eq_zero (hF : ∀ x y, F (x * y) = F (y * x))
    (h0 : ∀ x, 0 ≤ F (star x * x))
    (hM : ∀ j, ∀ x ∈ L.alg 0 j, F (x * L.e (j + 1)) = (L.modulus : ℂ)⁻¹ ^ 2 * F x) {k : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 (k + 1)) (hpp : IsStarProjection p) (hp0 : p ≠ 0) (h : F p = 0) :
    ∃ s ∈ L.alg 0 k, IsStarProjection s ∧ s ≠ 0 ∧ F s = 0 := by
  have hy := L.cond_mem 0 k p
  have he := L.e_mul_mul_e 0 (k + 1) (by omega) p hp
  rw [Nat.add_sub_cancel] at he
  set y := L.cond 0 k p
  have hcomm : ∀ z ∈ L.alg 0 k, L.e (k + 1) * z = z * L.e (k + 1) := fun z hz =>
    L.e_mul_comm_of_mem le_rfl hz
  have hes := (L.e_isStarProjection (k + 1) (by omega)).isSelfAdjoint.star_eq
  have hsa : star y = y := by
    refine L.eq_of_mul_e_succ_eq k (L.mem_alg_zero_of_le (k.le_succ) (star_mem hy))
      (L.mem_alg_zero_of_le (k.le_succ) hy) ?_
    rw [← he, ← hcomm _ (star_mem hy)]
    simpa [hes, hpp.isSelfAdjoint.star_eq, mul_assoc] using (congrArg star he).symm
  have hy0 : y ≠ 0 := fun h1 => by
    have h2 := L.tr_cond 0 k p
    obtain ⟨r, hr, h3⟩ := L.exists_tr_eq_pos hpp hp0
    rw [show L.cond 0 k p = 0 from h1, map_zero, h3] at h2
    exact hr.ne (Complex.ofReal_injective h2)
  have := L.alg_finite 0 k
  obtain ⟨b, hb, hs, hyb⟩ := L.exists_isStarProjection_mul (L.alg 0 k) hy hsa
  refine ⟨y * b, mul_mem hy hb, hs, fun h1 => hy0 (by rw [← hyb, h1, zero_mul]), ?_⟩
  have h1 := hM k _ (mul_mem hy hb)
  rw [mul_assoc, ← hcomm b hb, ← mul_assoc, ← he, mul_assoc, mul_assoc, hF, mul_assoc,
    apply_mul_eq_zero hF h0 hpp h] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left L.inv_modulus_sq_ne_zero

/-- **Extremality for finite depth**: the trace of a λ-lattice with a finite principal graph is
extremal. -/
theorem isExtremalOn_of_hasFiniteDepth (h : L.HasFiniteDepth) : L.IsExtremalOn (L.core 0) := by
  intro φ hφ hd
  have : Finite L.PrincipalVertex := h
  have : Nonempty L.PrincipalVertex := ⟨L.principalGraph.base⟩
  let Φ : 𝔄 →ₗ[ℂ] ℂ :=
    { toFun := fun x => φ ⟨x, mem_core_zero L x⟩
      map_add' := fun x y => map_add φ ⟨x, _⟩ ⟨y, _⟩
      map_smul' := fun c x => map_smul φ c ⟨x, _⟩ }
  let w : L.PrincipalVertex → ℝ := fun v => (Φ v.2.out.1).re / (L.tr v.2.out.1).re
  have hw : ∀ v, Φ v.2.out.1 = w v * L.tr v.2.out.1 := fun v => by
    obtain ⟨hm, -⟩ := L.isMinimalProjection_out v rfl
    obtain ⟨r, hr, h1⟩ := L.exists_tr_eq_pos hm.2.1 hm.2.2.1
    obtain ⟨s, -, h2⟩ := hd ⟨v.2.out.1, mem_core_zero L _⟩
    have h3 : Φ v.2.out.1 = s := by
      rw [← h2]
      exact congrArg φ (Subtype.ext (by
        simp [hm.2.1.isSelfAdjoint.star_eq, hm.2.1.isIdempotentElem.eq]))
    simp only [w, h1, h3, Complex.ofReal_re]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']
  obtain ⟨v, hv⟩ := Finite.exists_min w
  let F : 𝔄 →ₗ[ℂ] ℂ := Φ - (w v : ℂ) • L.tr
  have hFa : ∀ x, F x = Φ x - w v * L.tr x := fun x => rfl
  have hF : ∀ x y, F (x * y) = F (y * x) := fun x y => by
    rw [hFa, hFa, L.tr_mul_comm]
    exact congrArg (· - _) (hφ ⟨x, mem_core_zero L x⟩ ⟨y, mem_core_zero L y⟩)
  have hM : ∀ j, ∀ x ∈ L.alg 0 j, F (x * L.e (j + 1)) = (L.modulus : ℂ)⁻¹ ^ 2 * F x :=
    fun j x hx => by
      rw [hFa, hFa, L.tr_mul_e (by omega) (L.mem_alg_zero_of_le j.le_succ hx),
        show Φ (x * L.e (j + 1)) = _ from apply_mul_e hφ hd le_rfl hx]
      change _ * Φ x - _ = _
      ring
  have hlev : ∀ u t, 0 ≤ F (L.levelRep u t) := fun u t => by
    induction t with
    | zero =>
      obtain ⟨hm, -⟩ := L.isMinimalProjection_out u rfl
      obtain ⟨r, hr, h1⟩ := L.exists_tr_eq_pos hm.2.1 hm.2.2.1
      change 0 ≤ F u.2.out.1
      rw [hFa, hw, ← sub_mul, h1, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      exact Complex.zero_le_real.2 (mul_nonneg (sub_nonneg.2 (hv u)) hr.le)
    | succ t ih =>
      rw [L.levelRep_succ u rfl, hM _ _ (L.isMinimalProjection_levelRep u t).1,
        L.inv_modulus_sq_eq_ofReal]
      exact mul_nonneg (Complex.zero_le_real.2 (sq_nonneg _)) ih
  have h0 : ∀ x, 0 ≤ F (star x * x) := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    have := L.alg_finite 0 n
    refine nonneg_of_forall_isMinimalProjection L hF (fun q hq => ?_) hn
    obtain ⟨u, t, -, z, -, hz, hz'⟩ := L.exists_levelRep_projectionEquiv hq
    rw [← hz, hF, hz']
    exact hlev u t
  have hone : ∀ k, ∀ p ∈ L.alg 0 k, IsStarProjection p → p ≠ 0 → F p = 0 → F 1 = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp _ hp0 h1
      rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hp
      obtain ⟨c, rfl⟩ := hp
      rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left fun hc => hp0 (by rw [hc, map_zero])
    | succ k ih =>
      intro p hp hpp hp0 h1
      obtain ⟨s, hs, hss, hs0, h2⟩ :=
        exists_isStarProjection_apply_eq_zero hF h0 hM hp hpp hp0 h1
      exact ih s hs hss hs0 h2
  obtain ⟨hm, -⟩ := L.isMinimalProjection_out v rfl
  have h1 := hone v.1 _ hm.1 hm.2.1 hm.2.2.1 (by rw [hFa, hw, sub_self])
  refine ⟨w v, fun x => sub_eq_zero.1 ?_⟩
  have h2 := apply_mul_eq_zero hF h0 (.one 𝔄) h1 x
  rwa [one_mul] at h2

end FurtherTheorems.IndexFour
