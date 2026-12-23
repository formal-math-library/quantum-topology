import Canon.Lemmas.FurtherTheorems.IndexFour.LeafForkLattice
import Canon.Lemmas.Subfactor.Gap.ForkOfChain

/-!
# The lattices of index four whose graph forks into two branches of the same weight

Let the principal graphs of a λ-lattice of modulus two and of its dual fork at the depth `n` into
two branches of the same weight. Then the third moments of the new element `x` and of its side
element vanish, so `x * e n * x` is orthogonal to all the cup insertions of `x`. It is not a
combination of Jones projections if the graph goes on, so the cup insertions are dependent as soon
as there are at most `2 n + 2` dimensions at the depth `n + 1` beside the Jones projections.

## Main results

* `FurtherTheorems.IndexFour.tr_cube_eq_zero`: the third moment.
* `FurtherTheorems.IndexFour.tr_star_cupAt_mul_eq_zero`: the orthogonality.
* `FurtherTheorems.IndexFour.HasFork.side_mem_of_finrank_le`: the dependence.
-/

open Module LambdaLattice

namespace FurtherTheorems.IndexFour

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {n : ℕ} {x : 𝔄}

/-- The new element kills the ideal of the last Jones projection. -/
theorem mul_eq_zero_of_mem_basicIdeal (hn : 2 ≤ n) (hx : L.IsCapless n x)
    (hself : ∀ y ∈ L.alg 0 n, ∃ g ∈ L.jonesAlg 0 n, ∃ c : ℂ, y = g + c • x) {j : 𝔄}
    (hj : j ∈ L.basicIdeal n) : x * j = 0 := by
  induction hj using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨a, ha, b, -, rfl⟩ := hj
    obtain ⟨g, hg, c, rfl⟩ := hself a ha
    obtain ⟨r, hr, -⟩ := hx.exists_smul_eq hg
    have he : x * L.e (n - 1) = 0 := hx.mul_e _ (by omega) (by omega)
    rw [← mul_assoc, ← mul_assoc, mul_add, mul_smul_comm, hr, add_mul, smul_mul_assoc,
      smul_mul_assoc, mul_assoc x x, he, mul_zero, smul_zero, smul_zero, add_zero, zero_mul]
  | zero => exact mul_zero x
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_zero]
  | smul r u _ hu => rw [mul_smul_comm, hu, smul_zero]

/-- **The third moment** of the new element vanishes if the two branches have the same trace. -/
theorem tr_cube_eq_zero (hn : 2 ≤ n) {ν p q : 𝔄} (h : L.IsForkData n ν p q)
    (hpq : L.tr p = L.tr q) (hx : L.IsCapless n x)
    (hself : ∀ y ∈ L.alg 0 n, ∃ g ∈ L.jonesAlg 0 n, ∃ c : ℂ, y = g + c • x) :
    L.tr (x * x * x) = 0 := by
  obtain ⟨a, ha⟩ := h.mul_p x hx.mem
  obtain ⟨b, hb⟩ := h.mul_q x hx.mem
  have hxe : x = a • p + b • q := by
    have h1 := mul_eq_zero_of_mem_basicIdeal hn hx hself h.one_sub_mem
    rw [mul_sub, mul_one, mul_add, ha, hb, sub_eq_zero] at h1
    exact h1
  have hab : (a + b) * L.tr q = 0 := by
    rw [← hx.tr_eq_zero]
    conv_rhs => rw [hxe]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpq, add_mul]
  obtain ⟨t, ht, htq⟩ := L.exists_tr_eq_pos h.q_proj h.q_ne
  have hb' : b = -a := by
    have := (mul_eq_zero.1 hab).resolve_right (by rw [htq]; exact Complex.ofReal_ne_zero.2 ht.ne')
    linear_combination this
  have h3 : x * x * x = a ^ 3 • p + b ^ 3 • q := by
    conv_lhs => arg 2; rw [hxe]
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_assoc, mul_assoc, ha, hb, mul_smul_comm,
      mul_smul_comm, ha, hb, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpq, hb']
  ring

/-- **The third moment of the side element** vanishes if the two branches of the dual lattice have
the same trace. -/
theorem tr_side_cube_eq_zero (h : HasFork L n) {ν p q : L.dualCarrier}
    (hf : L.dual.IsForkData n ν p q) (hpq : L.dual.tr p = L.dual.tr q) (hx : L.IsCapless n x) :
    L.tr (L.cupSide n x * L.cupSide n x * L.cupSide n x) = 0 := by
  obtain ⟨y, hy, -, hself, -⟩ := h.dual.exists_isCapless
  have hS := IsCapless.side_mem (L := L) (n := n) (x := x)
  obtain ⟨s, hs⟩ : ∃ s : L.dualCarrier, (s : 𝔄) = L.cupSide n x :=
    ⟨⟨_, L.alg_succ_le_dualCarrier 0 n hS⟩, rfl⟩
  obtain ⟨g, hg, c, hc⟩ := hself s (show (s : 𝔄) ∈ L.alg 1 (n + 1) from hs ▸ hS)
  have hg0 : g = 0 := by
    refine L.dual.eq_zero_of_tr_star_mul_self ?_
    have hle : L.dual.jonesAlg 0 n ≤ (L.jonesAlg 1 (n + 1)).comap L.dualCarrier.subtype := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨i, h₁, h₂, rfl⟩
      show ((L.dual.e i : L.dualCarrier) : 𝔄) ∈ L.jonesAlg 1 (n + 1)
      rw [L.dual_e h₁]
      exact L.e_mem_jonesAlg (by omega) (by omega)
    have e₁ : L.dual.tr (star g * s) = 0 := by
      have := (hx.tr_mul_side (L.jonesAlg_mono (Nat.zero_le 1) le_rfl (hle (star_mem hg)))).1
      rw [← hs] at this
      exact this
    have e₂ := hy.tr_mul_of_mem (L.dual.jonesAlg_mono le_rfl (Nat.le_succ n) (star_mem hg))
    rwa [hc, mul_add, map_add, mul_smul_comm, map_smul, e₂, smul_zero, add_zero] at e₁
  have h3 : L.dual.tr (s * s * s) = 0 := by
    rw [hc, hg0, zero_add, smul_mul_smul_comm, smul_mul_smul_comm, map_smul,
      tr_cube_eq_zero h.two_le hf hpq hy hself, smul_zero]
  rw [← hs]
  exact h3

/-- `x * e n * x` in terms of the side element. -/
theorem exists_mul_e_mul_eq (hn : 1 ≤ n) (hx : L.IsCapless n x) :
    ∃ c : ℂ, x * L.e n * x = c • (L.cupSide n x * L.e 1 * star (L.cupSide n x)) := by
  obtain ⟨a, -, hxa, hS⟩ := hx.exists_side_mul_e hn
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have hτ : (L.modulus : ℂ)⁻¹ ^ 2 ≠ 0 := L.inv_modulus_sq_ne_zero
  have he := L.e_isStarProjection 1 le_rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨κ, hκ, hκS⟩ : ∃ κ : ℂ, κ ≠ 0 ∧ L.cupSide (m + 1) x = κ • a :=
    ⟨_, mul_ne_zero (pow_ne_zero _ hd) hτ, by rw [cupSide, hS, smul_smul]⟩
  have h1 : a * L.e 1 * star a = ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (x * L.e (m + 1) * x) := by
    calc a * L.e 1 * star a = a * L.e 1 * star (a * L.e 1) := by
          rw [star_mul, he.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc a (L.e 1) (L.e 1),
            he.isIdempotentElem.eq]
      _ = x * (star (L.asc 0 (m + 1)) * L.asc 0 (m + 1)) * x := by
          rw [← hxa, star_mul, star_star, hx.star_eq]
          simp only [mul_assoc]
      _ = _ := by rw [L.star_asc_mul_asc, Nat.zero_add, mul_smul_comm, smul_mul_assoc]
  refine ⟨(((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹ * (κ⁻¹ * star κ⁻¹), ?_⟩
  have h2 : a = κ⁻¹ • L.cupSide (m + 1) x := by rw [hκS, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [mul_smul, eq_inv_smul_iff₀ (pow_ne_zero m hτ), ← h1, h2, star_smul, smul_mul_assoc,
    smul_mul_smul_comm]

/-- **The orthogonality.** If the third moments vanish, `x * e n * x` is orthogonal to all the cup
insertions. -/
theorem tr_star_cupAt_mul_eq_zero (hn : 2 ≤ n) (hx : L.IsCapless n x) {ω : ℂ}
    (hω : star (L.cupSide n x) = ω • L.cupSide n x) (h3 : L.tr (x * x * x) = 0)
    (h3' : L.tr (L.cupSide n x * L.cupSide n x * L.cupSide n x) = 0) {i : ℕ} (hi : 1 ≤ i) :
    L.tr (star (L.cupAt n x i) * (x * L.e n * x)) = 0 := by
  have hes : ∀ j, 1 ≤ j → star (L.e j) = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isSelfAdjoint.star_eq
  have key : ∀ j, 1 ≤ j → j ≤ n → star (L.asc (n - j) j) * x * L.e n = 0 := by
    intro j hj hjn
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · rw [L.asc_succ, L.asc_zero, one_mul, show n - 1 + 0 + 1 = n by omega, hes n (by omega),
        hx.e_mul_mul_e (by omega)]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [asc_sub_succ hjn, star_mul, hes _ (by omega), mul_assoc _ _ x,
        hx.e_mul (by omega) (by omega), mul_zero, zero_mul]
  have key' : ∀ j, 1 ≤ j → j ≤ n → L.e n * x * L.asc (n - j) j = 0 := fun j hj hjn => by
    have := congrArg star (key j hj hjn)
    rwa [star_mul, star_mul, star_star, hx.star_eq, hes n (by omega), star_zero,
      ← mul_assoc] at this
  unfold cupAt
  split_ifs with h1 h2
  · rw [star_star, cupTop, smul_mul_assoc, map_smul,
      show x * star (L.asc (n - (n + 1 - i)) (n + 1 - i)) * (x * L.e n * x) =
        x * (star (L.asc (n - (n + 1 - i)) (n + 1 - i)) * x * L.e n) * x by
          simp only [mul_assoc],
      key _ (by omega) (by omega), mul_zero, zero_mul, map_zero, smul_zero]
  · rcases Nat.eq_zero_or_pos (i - (n + 1)) with h0 | h0
    · rw [h0, cupTop_zero, hx.star_eq, ← mul_assoc, ← mul_assoc, L.tr_mul_comm, ← mul_assoc,
        ← mul_assoc, L.tr_mul_e (by omega) (mul_mem (mul_mem hx.mem hx.mem) hx.mem), h3, mul_zero]
    · rw [hx.star_top, smul_mul_assoc, map_smul, mul_assoc, L.tr_mul_comm,
        show x * (x * L.e n * x) * L.asc (n - (i - (n + 1))) (i - (n + 1)) =
          x * x * (L.e n * x * L.asc (n - (i - (n + 1))) (i - (n + 1))) by simp only [mul_assoc],
        key' _ h0 (by omega), mul_zero, map_zero, smul_zero]
  · obtain ⟨c, hc⟩ := exists_mul_e_mul_eq (by omega) hx
    have hS := IsCapless.side_mem (L := L) (n := n) (x := x)
    rw [hc, mul_smul_comm, map_smul, L.tr_mul_comm,
      show L.cupSide n x * L.e 1 * star (L.cupSide n x) * star (L.cupSide n x) =
        L.cupSide n x * (L.e 1 * (star (L.cupSide n x) * star (L.cupSide n x))) by
          simp only [mul_assoc], L.tr_mul_comm, mul_assoc, L.tr_mul_comm,
      L.tr_mul_e_one (n := n + 1) (by omega) (mul_mem (mul_mem (star_mem hS) (star_mem hS)) hS),
      hω, smul_mul_smul_comm, smul_mul_assoc, map_smul, h3', smul_zero, mul_zero, smul_zero]

/-- If the third moments vanish and the graph goes on after the fork, `x * e n * x` is not a
combination of Jones projections and cup insertions. -/
theorem mul_e_mul_notMem (hn : 2 ≤ n) (hx : L.IsCapless n x) (hx0 : x ≠ 0) {ω : ℂ}
    (hω : star (L.cupSide n x) = ω • L.cupSide n x) (h3 : L.tr (x * x * x) = 0)
    (h3' : L.tr (L.cupSide n x * L.cupSide n x * L.cupSide n x) = 0)
    (hv : ∃ v : L.PrincipalVertex, v.1 = n + 1) :
    x * L.e n * x ∉ (L.jonesAlg 0 (n + 1)).toSubalgebra.toSubmodule ⊔
      Submodule.span ℂ (Set.range fun k : Fin (2 * n + 2) => L.cupAt n x (k + 1)) := by
  intro hmem
  have he := L.e_isStarProjection n (by omega)
  obtain ⟨g, hg, w, hw, hgw⟩ := Submodule.mem_sup.1 hmem
  have hw0 : w = 0 := by
    have key : L.tr (star w * (x * L.e n * x)) = 0 ∧ L.tr (star w * g) = 0 := by
      clear hgw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        refine ⟨tr_star_cupAt_mul_eq_zero hn hx hω h3 h3' (by omega), ?_⟩
        rw [← star_star g, ← star_mul, L.tr_star, hx.tr_mul_cupAt (by omega) (star_mem hg),
          map_zero]
      | zero => simp
      | add u v _ _ hu hv =>
        exact ⟨by rw [star_add, add_mul, map_add, hu.1, hv.1, add_zero],
          by rw [star_add, add_mul, map_add, hu.2, hv.2, add_zero]⟩
      | smul r u _ hu =>
        exact ⟨by rw [star_smul, smul_mul_assoc, map_smul, hu.1, smul_zero],
          by rw [star_smul, smul_mul_assoc, map_smul, hu.2, smul_zero]⟩
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [← hgw, mul_add, map_add, key.2, zero_add] at key
    exact key.1
  rw [hw0, add_zero] at hgw
  obtain ⟨a, ha, -, haI⟩ := exists_smul_eq_sub_mem (k := n + 1) (p := x * L.e n * x)
    (by rw [star_mul, star_mul, hx.star_eq, he.isSelfAdjoint.star_eq, mul_assoc])
    (fun j hj hj' => by
      rcases Nat.eq_or_lt_of_le hj' with h | h
      · obtain rfl : j = n := by omega
        rw [mul_assoc, mul_assoc, ← mul_assoc (L.e j), hx.e_mul_mul_e (by omega), mul_zero]
      · rw [mul_assoc, hx.mul_e j hj (by omega), mul_zero]) (hgw ▸ hg)
  have hmono : ∀ z ∈ L.alg 0 n, z ∈ L.alg 0 (n + 1) := fun z hz =>
    L.alg_mono _ _ _ _ le_rfl (Nat.le_succ n) hz
  have hI : x * L.e n * x ∈ L.basicIdeal (n + 1) :=
    Submodule.subset_span ⟨x, hmono x hx.mem, x, hmono x hx.mem, rfl⟩
  have haI' : a • (1 : 𝔄) ∈ L.basicIdeal (n + 1) := by
    have := sub_mem hI haI
    rwa [sub_sub_cancel] at this
  rcases eq_or_ne a 0 with rfl | ha0
  · have h0 : x * L.e n * x = 0 := L.star_mul_self_eq_zero_iff.1 (by
      rw [star_mul, star_mul, hx.star_eq, he.isSelfAdjoint.star_eq, ← mul_assoc x, ha, zero_smul])
    have h1 : L.tr (x * L.e n * x) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (x * x) := by
      rw [L.tr_mul_comm, ← mul_assoc, L.tr_mul_e (by omega) (mul_mem hx.mem hx.mem)]
    rw [h0, map_zero] at h1
    exact mul_ne_zero L.inv_modulus_sq_ne_zero (hx.tr_sq_ne_zero hx0) h1.symm
  · obtain ⟨v, hv⟩ := hv
    obtain ⟨hm, hvI⟩ := L.isMinimalProjection_out v hv
    have := L.mul_mem_basicIdeal hm.1 ((Submodule.smul_mem_iff _ ha0).1 haI')
    rw [mul_one] at this
    exact hvI this

/-- **The dependence.** If the third moments vanish, the graph goes on after the fork and there are
at most `2 n + 2` dimensions at the next depth beside the Jones projections, the side element is a
combination of the other cup insertions. -/
theorem HasFork.side_mem_of_finrank_le (h : HasFork L n)
    (hdim : finrank ℂ (L.alg 0 (n + 1)) ≤ catalan (n + 1) + (2 * n + 2))
    (hv : ∃ v : L.PrincipalVertex, v.1 = n + 1) (hx : L.IsCapless n x) (hx0 : x ≠ 0) {ω : ℂ}
    (hω : star (L.cupSide n x) = ω • L.cupSide n x) (h3 : L.tr (x * x * x) = 0)
    (h3' : L.tr (L.cupSide n x * L.cupSide n x * L.cupSide n x) = 0) :
    L.cupSide n x ∈ (L.jonesAlg 0 (n + 1)).toSubalgebra.toSubmodule ⊔
      Submodule.span ℂ (Set.range fun k : Fin (2 * n + 1) => L.cupAt n x (k + 1)) := by
  by_contra hS
  have hli := hx.linearIndependent_cupAt h.two_le hx0 hω le_rfl (h.eval_ne_zero (2 * n + 1))
  have hlast : L.cupAt n x (2 * n + 1 + 1) = L.cupSide n x := by
    rw [cupAt, if_neg (by omega), if_neg (by omega)]
  have hli' : LinearIndependent ℂ fun k : Fin (2 * n + 1 + 1) => L.cupAt n x (k + 1) := by
    refine linearIndependent_finSucc'.2 ⟨hli, fun hmem => hS ?_⟩
    have : L.cupSide n x ∈ Submodule.span ℂ
        (Set.range fun k : Fin (2 * n + 1) => L.cupAt n x (k + 1)) := by
      rw [← hlast]
      exact hmem
    exact Submodule.mem_sup_right this
  refine mul_e_mul_notMem h.two_le hx hx0 hω h3 h3' hv
    (hx.alg_le_sup_of_linearIndependent hli' (by rw [h.finrank_jonesAlg]; exact hdim) ?_)
  have hmono : ∀ z ∈ L.alg 0 n, z ∈ L.alg 0 (n + 1) := fun z hz =>
    L.alg_mono _ _ _ _ le_rfl (Nat.le_succ n) hz
  exact show x * L.e n * x ∈ L.alg 0 (n + 1) from mul_mem (mul_mem (hmono x hx.mem)
    (L.e_mem_alg_zero (by have := h.two_le; omega) le_rfl)) (hmono x hx.mem)

end FurtherTheorems.IndexFour
