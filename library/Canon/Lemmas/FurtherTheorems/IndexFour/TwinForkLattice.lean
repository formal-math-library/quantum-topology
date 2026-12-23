import Canon.Lemmas.FurtherTheorems.IndexFour.TwinFork

/-!
# Two branches of the same weight at the depth three determine the λ-lattice

Let a standard λ-lattice of modulus two have the dimensions of a chain that forks at the depth three
and let all the weights at this depth be two. Then the same holds for the dual lattice, the third
moments of the new element and of its side element vanish, and nothing new appears after the next
depth, so any two lattices of this kind are isomorphic.

## Main definitions

* `FurtherTheorems.IndexFour.IsTwinFork L`: the hypotheses.

## Main results

* `FurtherTheorems.IndexFour.IsTwinFork.isomorphic`: uniqueness.
-/

open Module LambdaLattice Subfactor.Gap SmallIndexSubfactors

namespace FurtherTheorems.IndexFour

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- A standard λ-lattice of modulus two with the dimensions of a chain that forks at the depth three
and the weight two at this depth. -/
structure IsTwinFork (L : LambdaLattice 𝔄) : Prop extends HasFork L 3 where
  /-- The lattice is standard. -/
  isStandard : L.IsStandard
  /-- At most eight more dimensions at the next depth. -/
  finrank_succ : finrank ℂ (L.alg 0 4) ≤ catalan 4 + 8
  /-- The weights at the depth three. -/
  traceWeight_eq : ∀ v : L.PrincipalVertex, v.1 = 3 → L.traceWeight v = 2

namespace IsTwinFork

variable {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- The dual lattice is of the same kind. -/
theorem dual (h : IsTwinFork L) : IsTwinFork L.dual :=
  ⟨h.toHasFork.dual, L.dual_isStandard h.isStandard,
    (finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 4)).trans_le
      ((L.finrank_alg_succ 0 4 (Nat.zero_le _)).symm.trans_le h.finrank_succ), fun v hv => by
    obtain ⟨u, hu⟩ := (oddDual L h.isStandard (k := 3) (by decide)).surjective ⟨v, hv⟩
    have e := traceWeight_oddDual h.isStandard (by decide) u
    rw [hu] at e
    exact e.trans (h.traceWeight_eq _ u.2)⟩

/-- The principal graph forks at the depth three into two branches of the same weight. -/
theorem exists_isFork (h : IsTwinFork L) :
    ∃ c P Q, L.wgraph.IsFork 1 c P Q ∧ L.wgraph.wt P = L.wgraph.wt Q := by
  obtain ⟨c, hc⟩ := h.isChain h.isStandard
  obtain ⟨P, Q, hf⟩ := IndexFour.exists_isFork (h.isGraded h.isStandard) hc
    (h.sum_adj_sq_eq h.isStandard hc)
  exact ⟨c, P, Q, hf, (h.traceWeight_eq P hf.depth_left).trans
    (h.traceWeight_eq Q hf.depth_right).symm⟩

/-- The two branches in the algebra. -/
theorem exists_isForkData (h : IsTwinFork L) :
    ∃ ν p q, L.IsForkData 3 ν p q ∧ L.tr p = L.tr q := by
  obtain ⟨c, P, Q, hf, hPQ⟩ := h.exists_isFork
  have hd := L.isForkData_of_isChainOf (by omega) hf.chain hf.ne hf.depth_iff hf.adj_left
    hf.adj_right
  refine ⟨_, _, _, hd, ?_⟩
  obtain ⟨a, -, ha⟩ := L.exists_tr_eq_pos hd.p_proj hd.p_ne
  obtain ⟨b, -, hb⟩ := L.exists_tr_eq_pos hd.q_proj hd.q_ne
  have e : L.modulus ^ P.1 * (L.tr P.2.out.1).re = L.modulus ^ Q.1 * (L.tr Q.2.out.1).re := hPQ
  rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re, show P.1 = Q.1 from
    hf.depth_left.trans hf.depth_right.symm] at e
  rw [ha, hb, mul_left_cancel₀ (pow_ne_zero _ L.modulus_pos.ne') e]

/-- Nothing new appears after the next depth. -/
theorem isGeneratedFrom (h : IsTwinFork L) : IsGeneratedFrom L 3 := by
  intro i hi k hk
  obtain ⟨c, P, Q, hf, hPQ⟩ := h.exists_isFork
  obtain ⟨c', P', Q', hf', hPQ'⟩ := h.dual.exists_isFork
  have := isStableAt_of_isStableDepth L (k := k - i) (by omega)
    ((isStableDepth_of_wt_eq (h.isGraded h.isStandard) hf hPQ).2 _ (by omega))
    ((isStableDepth_of_wt_eq (h.dual.isGraded h.dual.isStandard) hf' hPQ').2 _ (by omega)) i
      (by omega)
  rwa [show i + (k - i) = k by omega, Set.union_singleton] at this

/-- **The new element**, of phase `1`, and its third moment. -/
theorem exists_isCritical (h : IsTwinFork L) :
    ∃ x, L.IsCritical 3 x 1 ∧ L.tr (x * x * x) = 0 := by
  obtain ⟨x, hx, hx0, hself, ω, hω, hω1⟩ := h.exists_isCapless
  obtain ⟨ν, p, q, hf, hpq⟩ := h.exists_isForkData
  obtain ⟨ν', p', q', hf', hpq'⟩ := h.dual.exists_isForkData
  obtain ⟨c, P, Q, hc, hPQ⟩ := h.exists_isFork
  have h3 := tr_cube_eq_zero h.two_le hf hpq hx hself
  have hS := h.side_mem_of_finrank_le h.finrank_succ
    (isStableDepth_of_wt_eq (h.isGraded h.isStandard) hc hPQ).1 hx hx0 hω h3
    (tr_side_cube_eq_zero h.toHasFork hf' hpq' hx)
  exact ⟨x, ⟨h.two_le, hx, hx0, fun k hk => h.alg_le_jonesAlg hk, hself, hS,
    by rw [hω, phase_eq_one hx h.two_le hx0 h.modulus_eq hω hω1 hS], by simp,
    h.isGeneratedFrom 0 zero_le_one, h.isGeneratedFrom 1 le_rfl⟩, h3⟩

/-- **Uniqueness.** Two lattices of this kind are isomorphic. -/
theorem isomorphic (h : IsTwinFork L) (h' : IsTwinFork L') : L.Isomorphic L' := by
  obtain ⟨x, hx, h3⟩ := h.exists_isCritical
  obtain ⟨x', hx', h3'⟩ := h'.exists_isCritical
  exact HasFork.isomorphic_of_moment (K := 0) (h.modulus_eq.trans h'.modulus_eq.symm) hx hx'
    (by rw [h3]; ring) (by rw [h3']; ring)

end IsTwinFork

end FurtherTheorems.IndexFour
