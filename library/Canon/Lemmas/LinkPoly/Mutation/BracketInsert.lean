import Canon.Lemmas.LinkPoly.Mutation.BracketGroups

/-!
# Projector weights at all four groups

In the cable of a knot diagram cut at four arcs, a projector weight at one group can be put at
every group without changing the value: a turn-back at a further group runs along the strand to the
next group with a projector weight and is killed there
(`Diagram.PD.sum_weight_mul_cableSum_eq_sum_prod`).
-/

namespace Diagram

namespace PD

open StateCircles TemperleyLiebB

variable {D : PD} {e : ZMod 4 → D.Dart} {N : ℕ}

/-- Every row on an end of one of the four arcs carries an end of its group. -/
theorem exists_groupDart_eq (k : ZMod 4) {d : D.Dart} (hd : d = e k ∨ d = D.edge (e k))
    (r : Fin N) : ∃ x, D.groupDart e N (k, x) = (d, r, ⟨0, r.pos⟩) := by
  rcases hd with rfl | rfl
  · refine ⟨Sum.inl (if D.isOver (e k) then r else r.rev), ?_⟩
    simp only [groupDart, Sum.elim_inl]
    split <;> simp
  · refine ⟨Sum.inr (if D.isOver (D.edge (e k)) then r.rev else r), ?_⟩
    simp only [groupDart, Sum.elim_inr]
    split <;> simp

/-- Turn-backs of a group are neighbouring rows at one end of its arc. -/
theorem isTurnback_iff_groupDart (k : ZMod 4) (x y : Fin N ⊕ Fin N) :
    IsTurnback x y ↔ (D.groupDart e N (k, x)).1 = (D.groupDart e N (k, y)).1 ∧
      (((D.groupDart e N (k, y)).2.1 : ℕ) = (D.groupDart e N (k, x)).2.1 + 1 ∨
        ((D.groupDart e N (k, x)).2.1 : ℕ) = (D.groupDart e N (k, y)).2.1 + 1) := by
  have hrev : ∀ i j : Fin N, ((j.rev : ℕ) = i.rev + 1 ∨ (i.rev : ℕ) = j.rev + 1) ↔
      ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := fun i j => by
    have := i.isLt
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [groupDart, Sum.elim_inl, Sum.elim_inr, IsTurnback, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, false_and, or_false, false_or, true_and]
  · split <;> (try simp only [hrev]) <;>
      exact ⟨fun ⟨_, _, h, e₁, e₂⟩ => by subst e₁ e₂; exact h, fun h => ⟨i, j, h, rfl, rfl⟩⟩
  · simp only [(D.edge_ne (e k)).symm, false_and, exists_false]
  · simp only [D.edge_ne (e k), false_and, exists_false]
  · split <;> (try simp only [hrev]) <;>
      exact ⟨fun ⟨_, _, h, e₁, e₂⟩ => by subst e₁ e₂; exact h, fun h => ⟨i, j, h, rfl, rfl⟩⟩

/-- Neighbouring copies lie in neighbouring rows. -/
theorem strandIdx_succ_iff (t out : D.Dart → Bool) (d : D.Dart) (i j : Fin N) :
    (((Cable.strandIdx t out N d j : Fin N) : ℕ) = (Cable.strandIdx t out N d i : Fin N) + 1 ∨
      ((Cable.strandIdx t out N d i : Fin N) : ℕ) = (Cable.strandIdx t out N d j : Fin N) + 1) ↔
      ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := by
  have := i.isLt
  have := j.isLt
  unfold Cable.strandIdx
  split <;> simp only [Fin.val_rev]
  omega

/-- **A turn-back is killed by the projector weights.**  Let the group `k₁` be closed up by a
pairing with a turn-back, let the groups in `S` carry a projector weight and the others be
straight.  The weighted state sums add up to `0`. -/
theorem sum_weight_mul_cableSum_eq_zero (h1 : D.numComponentsB = 1) (he : Function.Injective e)
    (he' : ∀ k l, D.edge (e k) ≠ e l) {R : Type*} [CommRing R] (A : Rˣ)
    {w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → R}
    (hw : IsProjectorWeight (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) w) {S : Finset (ZMod 4)}
    (hS : S.Nonempty) {k₁ : ZMod 4} (hk₁ : k₁ ∉ S) {κ₁ : Fin N ⊕ Fin N → Fin N ⊕ Fin N}
    (hκ₁ : IsPairing κ₁ ∅) {x y : Fin N ⊕ Fin N} (hxy : IsTurnback x y) (hκxy : κ₁ x = y) :
    ∑ κs : ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N),
      (if κs k₁ = κ₁ then (∏ k ∈ Finset.univ.erase k₁, if k ∈ S then w (κs k)
        else if κs k = Sum.swap then 1 else 0) * D.cableSum A e N κs else 0) = 0 := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  set t : D.Dart → Bool := fun d => !D.isOver d
  set d₁ := (D.groupDart e N (k₁, x)).1 with hd₁
  obtain ⟨hy₁, hrow⟩ := (isTurnback_iff_groupDart (D := D) (e := e) k₁ x y).1 hxy
  -- order the two copies
  set jx := Cable.strandIdx t o.out N d₁ (D.groupDart e N (k₁, x)).2.1 with hjx
  set jy := Cable.strandIdx t o.out N d₁ (D.groupDart e N (k₁, y)).2.1 with hjy
  obtain ⟨x, y, j, j', hjj', hx, hy, hκxy⟩ : ∃ x' y' : Fin N ⊕ Fin N, ∃ j j' : Fin N,
      (j' : ℕ) = j + 1 ∧ D.groupDart e N (k₁, x') = Cable.strandDart t o.out N (d₁, j) ∧
      D.groupDart e N (k₁, y') = Cable.strandDart t o.out N (d₁, j') ∧ κ₁ x' = y' := by
    have hside : ∀ p, ((D.groupDart e N p).2.2 : ℕ) = 0 := fun p => by
      rcases p with ⟨k, i | i⟩ <;> rfl
    have hput : ∀ z, (D.groupDart e N (k₁, z)).1 = d₁ → D.groupDart e N (k₁, z) =
        Cable.strandDart t o.out N
          (d₁, Cable.strandIdx t o.out N d₁ (D.groupDart e N (k₁, z)).2.1) := fun z hz => by
      unfold Cable.strandDart
      refine Prod.ext hz (Prod.ext ?_ (Fin.ext (hside _)))
      simp only [Cable.strandIdx_strandIdx]
    rcases (strandIdx_succ_iff t o.out d₁ _ _).2 hrow with h | h
    · exact ⟨x, y, jx, jy, h, hput x rfl, hput y hy₁.symm, hκxy⟩
    · exact ⟨y, x, jy, jx, h, hput y hy₁.symm, hput x rfl, by rw [← hκxy, hκ₁.1]⟩
  have hend₁ : d₁ = e k₁ ∨ d₁ = D.edge (e k₁) := by
    have := congrArg Prod.fst hx
    rcases x with i | i
    · exact Or.inl this.symm
    · exact Or.inr this.symm
  -- the next group with a weight
  obtain ⟨Q, -, hlast, hinj, hsurj⟩ := Cable.exists_strand_period D.isBase
    (fun d d' h => D.sameCycle_baseStrandPerm o h1 d d' h) d₁
  set pt := fun q : ℕ => (Cable.baseStrandPerm D.isBase ^ q)
    (D.smooth (fun _ => false) (D.smooth (fun _ => true) d₁)) with hpt
  have hout : ∀ q, o.out (pt q) = !o.out d₁ := fun q => by
    rw [hpt]
    exact (Cable.out_baseStrandPerm_pow D.isBase o.out_edge (D.out_smooth_false_smooth_true o) q
      _).trans (D.out_smooth_false_smooth_true o d₁)
  have hEnd : ∃ q, ∃ k ∈ S, pt q = e k ∨ pt q = D.edge (e k) := by
    obtain ⟨k, hk⟩ := hS
    by_cases hb : o.out (e k) = !o.out d₁
    · obtain ⟨q, -, hq⟩ := hsurj (e k) (hb.trans (hout 0).symm)
      exact ⟨q, k, hk, Or.inl hq⟩
    · obtain ⟨q, -, hq⟩ := hsurj (D.edge (e k)) (Eq.trans (by
        rw [o.out_edge]
        revert hb
        cases o.out (e k) <;> cases o.out d₁ <;> simp) (hout 0).symm)
      exact ⟨q, k, hk, Or.inr hq⟩
  obtain ⟨k₂, hk₂, hend₂⟩ := Nat.find_spec hEnd
  set q₀ := Nat.find hEnd
  have hk : k₁ ≠ k₂ := fun h => hk₁ (h ▸ hk₂)
  -- the ends of `k₁` come back last
  have honce : ∀ q < Q - 1, pt q ≠ e k₁ ∧ pt q ≠ D.edge (e k₁) := by
    intro q hq
    have hne : pt q ≠ d₁ := fun h => by
      have := hout q
      rw [h] at this
      cases o.out d₁ <;> simp at this
    have hne' : pt q ≠ D.edge d₁ := fun h => by
      have := hinj q (Q - 1) (by omega) (by omega) (h.trans hlast.symm)
      omega
    rcases hend₁ with h | h
    · rw [h] at hne hne'
      exact ⟨hne, hne'⟩
    · rw [h, D.edge_edge] at hne'
      rw [h] at hne
      exact ⟨hne', hne⟩
  have hdisj : ∀ k l, (e k = e l ∨ e k = D.edge (e l)) → k = l := fun k l h =>
    h.elim (fun h => he h) fun h => absurd h.symm (he' l k)
  have hdisj' : ∀ k l, (D.edge (e k) = e l ∨ D.edge (e k) = D.edge (e l)) → k = l := fun k l h =>
    h.elim (fun h => absurd h (he' k l)) fun h => he (D.edgePerm.injective h)
  have hq₀ : q₀ < Q - 1 := by
    have hQ : ∃ q < Q, pt q = D.edge d₁ := hsurj _ ((o.out_edge d₁).trans (hout 0).symm)
    obtain ⟨q, hq, -⟩ := hQ
    by_contra hcon
    rcases Nat.lt_or_ge q₀ Q with hlt | hge
    · have e₁ : pt q₀ = D.edge d₁ := by
        rw [show q₀ = Q - 1 by omega]
        exact hlast
      rw [e₁] at hend₂
      rcases hend₁ with h | h <;> rw [h] at hend₂
      · exact hk (hdisj' k₁ k₂ hend₂)
      · rw [D.edge_edge] at hend₂
        exact hk (hdisj k₁ k₂ hend₂)
    · obtain ⟨q', hq', hq''⟩ := hsurj (pt q₀) ((hout q₀).trans (hout 0).symm)
      exact Nat.find_min hEnd (lt_of_lt_of_le hq' hge) ⟨k₂, hk₂, by
        rw [show pt q' = pt q₀ from hq'']; exact hend₂⟩
  -- the two copies at the next group
  obtain ⟨u, hu⟩ := exists_groupDart_eq (D := D) (e := e) k₂ hend₂
    (Cable.strandIdx t o.out N (pt q₀) j)
  obtain ⟨v, hv⟩ := exists_groupDart_eq (D := D) (e := e) k₂ hend₂
    (Cable.strandIdx t o.out N (pt q₀) j')
  have huv : IsTurnback u v := by
    rw [isTurnback_iff_groupDart (D := D) (e := e) k₂, hu, hv]
    exact ⟨rfl, (strandIdx_succ_iff t o.out _ _ _).2 (Or.inl hjj')⟩
  -- the sum over the pairings of this group
  set G := fun κs : ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N) =>
    if κs k₁ = κ₁ then (∏ k ∈ Finset.univ.erase k₁, if k ∈ S then w (κs k)
        else if κs k = Sum.swap then 1 else 0) * D.cableSum A e N κs else 0
  show ∑ κs, G κs = 0
  rw [← (Equiv.piSplitAt k₂ fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ => ?_
  set κs₀ := (Equiv.piSplitAt k₂ fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm (Sum.swap, rest)
    with hκs₀
  have hupd : ∀ κ, (Equiv.piSplitAt k₂ fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm (κ, rest) =
      Function.update κs₀ k₂ κ := fun κ => by
    funext k
    by_cases h : k = k₂
    · subst h
      simp [Equiv.piSplitAt]
    · simp [hκs₀, Equiv.piSplitAt, h]
  simp only [hupd]
  have hval : ∀ κ, ∀ k, k ≠ k₂ → Function.update κs₀ k₂ κ k = κs₀ k := fun κ k h =>
    Function.update_of_ne h _ _
  by_cases hk₁val : κs₀ k₁ = κ₁
  swap
  · exact Finset.sum_eq_zero fun κ _ => if_neg (by rwa [hval κ k₁ hk])
  set c := ∏ k ∈ (Finset.univ.erase k₁).erase k₂, if k ∈ S then w (κs₀ k)
        else if κs₀ k = Sum.swap then (1 : R) else 0 with hc
  have hG : ∀ κ, G (Function.update κs₀ k₂ κ) =
      c * (w κ * D.cableSum A e N (Function.update κs₀ k₂ κ)) := by
    intro κ
    simp only [G, hval κ k₁ hk, hk₁val, if_true]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ k₂⟩),
      if_pos hk₂, Function.update_self]
    rw [Finset.prod_congr rfl fun k hk' => by rw [hval κ k (Finset.ne_of_mem_erase hk')]]
    rw [hc]
    ring
  simp only [hG, ← Finset.mul_sum]
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul]
  refine mul_eq_zero_of_right c ?_
  -- the other groups are straight or carry weights
  have hfac : ∀ k, k ≠ k₁ → k ≠ k₂ →
      (if k ∈ S then w (κs₀ k) else if κs₀ k = Sum.swap then 1 else 0) ≠ 0 := fun k h h' h0 =>
    hc0 (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h', Finset.mem_erase.2 ⟨h, Finset.mem_univ k⟩⟩)
      h0)
  have hoff : ∀ k, k ∉ S → k ≠ k₁ → κs₀ k = Sum.swap := fun k hk' h => by
    have := hfac k h fun e₂ => hk' (e₂ ▸ hk₂)
    rw [if_neg hk'] at this
    by_contra hne
    exact this (if_neg hne)
  have hswapP : IsPairing (Sum.swap : Fin N ⊕ Fin N → Fin N ⊕ Fin N) ∅ := isPairing_idPartner N
  have hpair : ∀ k, IsPairing (κs₀ k) ∅ := fun k => by
    by_cases h₁ : k = k₁
    · rw [h₁, hk₁val]
      exact hκ₁
    by_cases h₂ : k = k₂
    · rw [h₂]
      simpa [hκs₀, Equiv.piSplitAt] using hswapP
    by_cases hmem : k ∈ S
    · have := hfac k h₁ h₂
      rw [if_pos hmem] at this
      exact Diagram.isPairing ⟨_, hw.isDiagram _ this⟩
    · rw [hoff k hmem h₁]
      exact hswapP
  refine Cable.sum_weight_mul_stateSumAt_eq_zero D.isBase o.out_edge
    (D.out_smooth_false_smooth_true o) (D.isSmoothingPair_cableEquiv N) A hw (fun _ => 0)
    (D.groupDart_injective he he' N) (fun p => by rcases p with ⟨k, i | i⟩ <;> rfl)
    (fun k z => D.gridEdge_groupDart e N k z) hpair hk
    (fun q q' hq hq' => hinj q q' (by omega) (by omega)) (fun q hq p hp => ?_) hjj' hx hy
    (by rw [hk₁val]; exact hκxy) huv hu hv
  have hp' : pt q = e p.1 ∨ pt q = D.edge (e p.1) := by
    obtain ⟨k, i | i⟩ := p
    · exact Or.inl hp.symm
    · exact Or.inr hp.symm
  have hpS : p.1 ∉ S := fun h => Nat.find_min hEnd hq ⟨p.1, h, hp'⟩
  refine ⟨fun h => hpS (h ▸ hk₂), hoff _ hpS fun h => ?_⟩
  rw [h] at hp'
  exact hp'.elim (honce q (by omega)).1 (honce q (by omega)).2

/-- **Projector weights at all four groups.**  In the cable of a knot diagram a projector weight
at one group, the others straight, has the value of projector weights at all four. -/
theorem sum_weight_mul_cableSum_eq_sum_prod (h1 : D.numComponentsB = 1)
    (he : Function.Injective e) (he' : ∀ k l, D.edge (e k) ≠ e l) {R : Type*} [CommRing R]
    (A : Rˣ) {w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → R}
    (hw : IsProjectorWeight (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) w) (k₀ : ZMod 4) :
    ∑ κ, w κ * D.cableSum A e N (Function.update (fun _ => Sum.swap) k₀ κ) =
      ∑ κs, (∏ k, w (κs k)) * D.cableSum A e N κs := by
  classical
  set f : Finset (ZMod 4) → ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → R := fun S k κ =>
    if k ∈ S then w κ else if κ = Sum.swap then 1 else 0
  set F : Finset (ZMod 4) → R := fun S =>
    ∑ κs, (∏ k, f S k (κs k)) * D.cableSum A e N κs
  have hone : F {k₀} = ∑ κ, w κ * D.cableSum A e N (Function.update (fun _ => Sum.swap) k₀ κ) := by
    refine (Fintype.sum_of_injective
      (fun κ => Function.update (fun _ : ZMod 4 => Sum.swap) k₀ κ)
      (Function.update_injective (fun _ : ZMod 4 => Sum.swap) k₀) _ _ (fun κs hκs => ?_) fun κ => ?_).symm
    · obtain ⟨k, hk, hne⟩ : ∃ k, k ≠ k₀ ∧ κs k ≠ Sum.swap := by
        by_contra hno
        push Not at hno
        exact hκs ⟨κs k₀, funext fun k => by
          by_cases h : k = k₀
          · subst h
            simp
          · simp [h, hno k h]⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, hk, hne]), zero_mul]
    · rw [Finset.prod_eq_single k₀ (fun k _ h => by simp [f, h]) fun h =>
        absurd (Finset.mem_univ k₀) h]
      simp [f]
  have hstep : ∀ T : Finset (ZMod 4), F (insert k₀ T) = F {k₀} := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert k₁ T hk₁ ih =>
      rw [Finset.insert_comm, ← ih]
      set S := insert k₀ T
      by_cases hmem : k₁ ∈ S
      · rw [Finset.insert_eq_of_mem hmem]
      rw [← sub_eq_zero]
      show (∑ κs, _) - ∑ κs, _ = 0
      rw [← Finset.sum_sub_distrib]
      set G := fun κs : ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N) =>
        (∏ k ∈ Finset.univ.erase k₁, f S k (κs k)) * D.cableSum A e N κs
      have hdiff : ∀ κs, (∏ k, f (insert k₁ S) k (κs k)) * D.cableSum A e N κs -
          (∏ k, f S k (κs k)) * D.cableSum A e N κs =
          ∑ κ₁, (if κ₁ = Sum.swap then 0 else w κ₁) * (if κs k₁ = κ₁ then G κs else 0) := by
        intro κs
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁),
          ← Finset.mul_prod_erase _ (fun k => f S k (κs k)) (Finset.mem_univ k₁),
          Finset.prod_congr rfl (g := fun k => f S k (κs k)) fun k hk => by
            simp [f, Finset.ne_of_mem_erase hk],
          Finset.sum_eq_single (κs k₁) (fun κ _ h => by rw [if_neg h.symm, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp only [f, G, Finset.mem_insert_self, if_true, if_neg hmem]
        by_cases hs : κs k₁ = Sum.swap
        · simp [hs, hw.swap]
        · simp [hs]
          ring
      rw [Finset.sum_congr rfl fun κs _ => hdiff κs, Finset.sum_comm]
      refine Finset.sum_eq_zero fun κ₁ _ => ?_
      rw [← Finset.mul_sum]
      by_cases hs : κ₁ = Sum.swap
      · rw [if_pos hs, zero_mul]
      by_cases hz : w κ₁ = 0
      · rw [if_neg hs, hz, zero_mul]
      obtain ⟨x, y, hxy, hκxy⟩ := hw.exists_turnback κ₁ hz hs
      rw [sum_weight_mul_cableSum_eq_zero h1 he he' A hw ⟨k₀, Finset.mem_insert_self k₀ T⟩ hmem
        (Diagram.isPairing ⟨κ₁, hw.isDiagram κ₁ hz⟩) hxy hκxy, mul_zero]
  rw [← hone, ← hstep Finset.univ, Finset.insert_eq_of_mem (Finset.mem_univ k₀)]
  simp [F, f]

end PD

end Diagram
