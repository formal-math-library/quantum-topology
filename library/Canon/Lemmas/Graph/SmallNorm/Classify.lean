import Canon.Lemmas.Graph.SmallNorm.Recognition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The connected graphs of norm at most two

A connected graph without loops whose adjacency numbers have `ℓ²` norm at most two is one of
`A_n`, `D_n`, `E₆`, `E₇`, `E₈`, or one of their extended forms, or one of `A_∞`, `A_{∞,∞}`,
`D_∞` (Smith's theorem, for finite and infinite graphs); if the norm is less than two it is
finite and of the first kind.

A double edge, a cycle, a vertex of valency four and two branch vertices each give a copy of an
extended graph, to which the graph is then equal by rigidity; what is left is a tree with at
most one branch vertex, and the lengths of its arms are bounded in the same way.

* `SmallNormGraph.finite_or_extended_or_infinite`: the classification at norm at most two.
* `SmallNormGraph.finite_of_graphNorm_lt`: the classification at norm less than two.
-/

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

/-- The path adjacency numbers are at most `1`. -/
theorem pathAdj_le_one (i j : ℕ) : pathAdj i j ≤ 1 := by
  unfold pathAdj; split <;> omega

/-- The adjacency numbers of the two-sided path are at most `1`. -/
theorem intPathAdj_le_one (i j : ℤ) : intPathAdj i j ≤ 1 := by
  unfold intPathAdj; split <;> omega

/-- The fork adjacency numbers are at most `1`. -/
theorem forkAdj_le_one (i j : ℕ) : forkAdj i j ≤ 1 := by
  unfold forkAdj; split <;> omega

/-- The twig adjacency numbers are at most `1`. -/
theorem twigAdj_le_one (k m i j : ℕ) : twigAdj k m i j ≤ 1 := by
  unfold twigAdj; split <;> omega

/-- The tripod adjacency numbers are at most `1`. -/
theorem tripodAdj_le_one (i j : ℕ) : tripodAdj i j ≤ 1 := by
  unfold tripodAdj; split <;> omega

/-- The edges of the path forked at both ends, one by one. -/
theorem forkTwoAdj_cases {m i j : ℕ} (h : forkTwoAdj (m + 4) i j ≠ 0) :
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = m + 2 ∧ (j = m + 3 ∨ j = m + 4)) ∨ (j = m + 2 ∧ (i = m + 3 ∨ i = m + 4)) ∨
      (2 ≤ i ∧ i + 1 = j ∧ j ≤ m + 2) ∨ (2 ≤ j ∧ j + 1 = i ∧ i ≤ m + 2) := by
  unfold forkTwoAdj forkAdj at h
  by_cases hlt : i < m + 4 ∧ j < m + 4
  · rw [if_pos hlt] at h
    obtain ⟨hh, -⟩ := ite_ne_right_iff.1 h
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h1
    · by_cases i = 1
      · exact .inr (.inr (.inl (by omega)))
      · by_cases j = m + 3
        · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, .inl (by omega)⟩))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
    · by_cases j = 1
      · exact .inr (.inr (.inr (.inl (by omega))))
      · by_cases i = m + 3
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inl (by omega)⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))
    · exact .inl h1
    · exact .inr (.inl h1)
  · rw [if_neg hlt] at h
    obtain ⟨hh, -⟩ := ite_ne_right_iff.1 h
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, .inr h2⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inr h2⟩)))))

section Classify

variable (symm : ∀ v w, A v w = A w v) (loopless : ∀ v, A v v = 0)
  (conn : (support A).Connected) (hN : NormLE A 2)
include symm loopless conn hN

/-- A double edge makes the graph `Ã₁`. -/
theorem extended_of_two_le {v w : V} (h : 2 ≤ A v w) : Extended A := by
  have hvw : v ≠ w := fun e => by rw [e, loopless] at h; omega
  have hinj : Function.Injective ![v, w] := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hvw, hvw.symm]
  refine extended_of_le_cycle symm conn hN (n := 1) le_rfl ⟨![v, w], hinj⟩ fun a b => ?_
  change onFin (cycleAdj 1) 2 a b ≤ A (![v, w] a) (![v, w] b)
  fin_cases a <;> fin_cases b <;> simp [onFin, cycleAdj, loopless, h, symm w v]

/-- A cycle makes the graph an extended `A`. -/
theorem extended_of_not_isAcyclic (h : ¬ (support A).IsAcyclic) : Extended A := by
  obtain ⟨v, p, hp⟩ : ∃ v, ∃ p : (support A).Walk v v, p.IsCycle := by
    simpa [SimpleGraph.IsAcyclic] using h
  have h3 := hp.three_le_length
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 1 := ⟨p.length - 1, by omega⟩
  have hinj : Function.Injective fun i : Fin (n + 1) => p.getVert i := fun i j hij =>
    Fin.ext (hp.getVert_injOn' (by simp; omega) (by simp; omega) hij)
  refine extended_of_le_cycle symm conn hN (n := n) (by omega) ⟨_, hinj⟩ fun a b => ?_
  have hadj : ∀ i j : Fin (n + 1), ((i : ℕ) + 1) % (n + 1) = j →
      A (p.getVert i) (p.getVert j) ≠ 0 := fun i j hij => by
    refine (support_adj_iff symm loopless).1 ?_
    have := p.adj_getVert_succ (i := i) (by omega)
    rcases Nat.lt_or_ge ((i : ℕ) + 1) (n + 1) with hi | hi
    · rwa [← hij, Nat.mod_eq_of_lt hi]
    · have hi' : (i : ℕ) + 1 = p.length := by omega
      rw [hi', SimpleGraph.Walk.getVert_length] at this
      have hj : (j : ℕ) = 0 := by rw [← hij, show (i : ℕ) + 1 = n + 1 by omega, Nat.mod_self]
      rwa [hj, SimpleGraph.Walk.getVert_zero]
  simp only [onFin, cycleAdj, Function.Embedding.coeFn_mk]
  by_cases h1 : ((a : ℕ) + 1) % (n + 1) = b <;> by_cases h2 : ((b : ℕ) + 1) % (n + 1) = a
  · exfalso
    rcases Nat.lt_or_ge ((a : ℕ) + 1) (n + 1) with hi | hi
    · rw [Nat.mod_eq_of_lt hi] at h1
      rcases Nat.lt_or_ge ((b : ℕ) + 1) (n + 1) with hj | hj
      · rw [Nat.mod_eq_of_lt hj] at h2; omega
      · rw [show (b : ℕ) + 1 = n + 1 by omega, Nat.mod_self] at h2; omega
    · rw [show (a : ℕ) + 1 = n + 1 by omega, Nat.mod_self] at h1
      rw [← h1, Nat.mod_eq_of_lt (by omega)] at h2
      omega
  · simpa [h1, h2, Nat.one_le_iff_ne_zero] using hadj a b h1
  · simpa [h1, h2, Nat.one_le_iff_ne_zero] using (symm _ _).trans_ne (hadj b a h2)
  · simp [h1, h2]

/-- A vertex with four different neighbours makes the graph `D̃₄`. -/
theorem extended_of_four {u a b e g : V} (hab : a ≠ b) (hae : a ≠ e) (hag : a ≠ g) (hbe : b ≠ e)
    (hbg : b ≠ g) (heg : e ≠ g) (ha : A u a ≠ 0) (hb : A u b ≠ 0) (he : A u e ≠ 0)
    (hg : A u g ≠ 0) : Extended A := by
  have hua : u ≠ a := fun h => ha (h ▸ loopless u)
  have hub : u ≠ b := fun h => hb (h ▸ loopless u)
  have hue : u ≠ e := fun h => he (h ▸ loopless u)
  have hug : u ≠ g := fun h => hg (h ▸ loopless u)
  have hinj : Function.Injective ![a, b, u, e, g] := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [hab, hae, hag, hbe, hbg, heg, hua, hub, hue, hug, hab.symm, hae.symm, hag.symm,
        hbe.symm, hbg.symm, heg.symm, hua.symm, hub.symm, hue.symm, hug.symm]
  refine extended_of_le_forkTwo symm conn hN (n := 4) le_rfl ⟨![a, b, u, e, g], hinj⟩ fun i j => ?_
  change onFin (forkTwoAdj 4) 5 i j ≤ A (![a, b, u, e, g] i) (![a, b, u, e, g] j)
  fin_cases i <;> fin_cases j <;>
    simp [onFin, forkTwoAdj, forkAdj, symm a u, symm b u, symm e u, symm g u,
      Nat.one_le_iff_ne_zero, ha, hb, he, hg]

/-- Two branch vertices in a tree make the graph an extended `D`. -/
theorem extended_of_two_branches (hT : (support A).IsTree) {u w : V} (huw : u ≠ w)
    (hu : IsBranch (support A) u) (hw : IsBranch (support A) w) : Extended A := by
  set G := support A
  obtain ⟨m, hm⟩ : ∃ m, G.dist u w = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ hT.connected.pos_dist_of_ne huw
  obtain ⟨p, hp0, hpm, hpd, hpa⟩ := exists_geodesic hT.connected u hm
  obtain ⟨e₁, e₂, he, hwe₁, hwe₂, hd₁, hd₂⟩ := exists_two_children hT (c := u) hw
  rw [hm] at hd₁ hd₂
  obtain ⟨a, b, hab, hua, hub, hap, hbp⟩ : ∃ a b, a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧
      a ≠ p 1 ∧ b ≠ p 1 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := hu
    by_cases h : x = p 1
    · exact ⟨y, z, hyz, hy, hz, fun e => hxy (h.trans e.symm), fun e => hxz (h.trans e.symm)⟩
    · by_cases h' : y = p 1
      · exact ⟨x, z, hxz, hx, hz, h, fun e => hyz (h'.trans e.symm)⟩
      · exact ⟨x, y, hxy, hx, hy, h, h'⟩
  have hda : G.dist u a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hua
  have hdb : G.dist u b = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hub
  let f : Fin (m + 4 + 1) → V := fun i =>
    if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) ≤ m + 2 then p (i - 2)
    else if (i : ℕ) = m + 3 then e₁ else e₂
  have fcases : ∀ i : Fin (m + 4 + 1), ((i : ℕ) = 0 ∧ f i = a) ∨ ((i : ℕ) = 1 ∧ f i = b) ∨
      (2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ m + 2 ∧ f i = p (i - 2)) ∨ ((i : ℕ) = m + 3 ∧ f i = e₁) ∨
      ((i : ℕ) = m + 4 ∧ f i = e₂) := fun i => by
    have := i.2
    rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ m + 2) ∨
        (i : ℕ) = m + 3 ∨ (i : ℕ) = m + 4) with h | h | ⟨h, h'⟩ | h | h
    · exact .inl ⟨h, if_pos h⟩
    · exact .inr (.inl ⟨h, (if_neg (by omega)).trans (if_pos h)⟩)
    · refine .inr (.inr (.inl ⟨h, h', ?_⟩))
      simp only [f]
      rw [if_neg (by omega), if_neg (by omega), if_pos h']
    · exact .inr (.inr (.inr (.inl ⟨h, (if_neg (by omega)).trans
        ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h)))⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h, (if_neg (by omega)).trans
        ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega))))⟩)))
  have hne : ∀ i, i ≤ m → p i ≠ a ∧ p i ≠ b ∧ p i ≠ e₁ ∧ p i ≠ e₂ := fun i hi => by
    have hd := hpd i hi
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hd
    · obtain rfl : i = 1 := by omega
      exact hap h.symm
    · obtain rfl : i = 1 := by omega
      exact hbp h.symm
    · omega
    · omega
  classical
  have hinj : Function.Injective f := by
    let g : V → ℕ := fun v => if v = a then 0 else if v = b then 1 else if v = e₁ then m + 3
      else if v = e₂ then m + 4 else G.dist u v + 2
    have h1 : e₁ ≠ a ∧ e₁ ≠ b ∧ e₂ ≠ a ∧ e₂ ≠ b := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg (G.dist u) h <;> omega
    have hgf : ∀ i, g (f i) = i := fun i => by
      rcases fcases i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hi', hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
        simp only [g, hfi]
      · simp [hi]
      · simp [hi, hab.symm]
      · obtain ⟨q1, q2, q3, q4⟩ := hne ((i : ℕ) - 2) (by omega)
        rw [if_neg q1, if_neg q2, if_neg q3, if_neg q4, hpd _ (by omega)]
        omega
      · simp [hi, h1.1, h1.2.1]
      · simp [hi, h1.2.2.1, h1.2.2.2, he.symm]
    exact fun i j hij => Fin.ext (by rw [← hgf i, ← hgf j, hij])
  refine extended_of_le_forkTwo symm conn hN (n := m + 4) (by omega) ⟨f, hinj⟩ fun i j => ?_
  have hpos : ∀ {x y : V}, G.Adj x y → 1 ≤ A x y ∧ 1 ≤ A y x := fun {x y} h =>
    ⟨Nat.pos_of_ne_zero ((support_adj_iff symm loopless).1 h),
      Nat.pos_of_ne_zero ((support_adj_iff symm loopless).1 h.symm)⟩
  have hstep : ∀ i, i < m → 1 ≤ A (p i) (p (i + 1)) ∧ 1 ≤ A (p (i + 1)) (p i) := fun i hi =>
    hpos (hpa i hi)
  simp only [Function.Embedding.coeFn_mk, onFin]
  by_cases hB : forkTwoAdj (m + 4) i j = 0
  · omega
  have hB1 : forkTwoAdj (m + 4) i j ≤ 1 := by
    unfold forkTwoAdj; split
    · exact forkAdj_le_one _ _
    · split <;> omega
  suffices hgoal : 1 ≤ A (f i) (f j) by omega
  have hi := i.2
  have hj := j.2
  have hc := forkTwoAdj_cases hB
  have f0 : ∀ k : Fin (m + 4 + 1), (k : ℕ) = 0 → f k = a := fun k h => if_pos h
  have f1 : ∀ k : Fin (m + 4 + 1), (k : ℕ) = 1 → f k = b := fun k h =>
    (if_neg (by omega)).trans (if_pos h)
  have fp : ∀ k : Fin (m + 4 + 1), ∀ l, l ≤ m → (k : ℕ) = l + 2 → f k = p l := fun k l hl h =>
    ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega)))).trans
      (congrArg p (by omega))
  have fe₁ : ∀ k : Fin (m + 4 + 1), (k : ℕ) = m + 3 → f k = e₁ := fun k h =>
    (if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h)))
  have fe₂ : ∀ k : Fin (m + 4 + 1), (k : ℕ) = m + 4 → f k = e₂ := fun k h =>
    (if_neg (by omega)).trans
      ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega))))
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ |
    ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · rw [f0 i h, fp j 0 (by omega) h', hp0]; exact (hpos hua).2
  · rw [f0 j h', fp i 0 (by omega) h, hp0]; exact (hpos hua).1
  · rw [f1 i h, fp j 0 (by omega) h', hp0]; exact (hpos hub).2
  · rw [f1 j h', fp i 0 (by omega) h, hp0]; exact (hpos hub).1
  · rw [fp i m le_rfl h, fe₁ j h', hpm]; exact (hpos hwe₁).1
  · rw [fp i m le_rfl h, fe₂ j h', hpm]; exact (hpos hwe₂).1
  · rw [fp j m le_rfl h, fe₁ i h', hpm]; exact (hpos hwe₁).2
  · rw [fp j m le_rfl h, fe₂ i h', hpm]; exact (hpos hwe₂).2
  · rw [fp i ((i : ℕ) - 2) (by omega) (by omega), fp j ((i : ℕ) - 2 + 1) (by omega) (by omega)]
    exact (hstep _ (by omega)).1
  · rw [fp j ((j : ℕ) - 2) (by omega) (by omega), fp i ((j : ℕ) - 2 + 1) (by omega) (by omega)]
    exact (hstep _ (by omega)).2

end Classify

end SmallNormGraph
