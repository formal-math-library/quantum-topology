/-
The passages of visits, computed from signs.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Slots
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Model

/-!
# Passages and signs

The six vectors at a node that two loops share are the three ends, counterclockwise, the vectors
into the two plaquettes and that towards the viewer. The code of their signs gives the passages
of the visits and the orders on the middles of the edges.

## Main definitions

* `FurtherTheory.WalkerWang.visitVectors`: the six vectors.

## Main results

* `FurtherTheory.WalkerWang.visitLoop_eq_passage`: the passage of a visit from the code.
* `FurtherTheory.WalkerWang.first_eq_nodeFirst`: the orders from the code.
* `FurtherTheory.WalkerWang.disjoint_of_isDisjoint`: disjointness from the computed test.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang SignTable

variable (S : HalfSpaceLattice)

/-- The six vectors at a node with two vectors into plaquettes. -/
noncomputable def visitVectors (x : Node) (m m' : Fin 3 → ℝ) (i : ℕ) : Fin 3 → ℝ :=
  if h : i < 3 then S.endVec (ccwEnd S x ⟨i, h⟩)
  else if i = 3 then m else if i = 4 then m' else -S.n

variable {S} {x : Node} {m m' : Fin 3 → ℝ}

/-- The vector of a numbered end. -/
theorem visitVectors_end (k : Fin 3) :
    visitVectors S x m m' (k : ℕ) = S.endVec (ccwEnd S x k) :=
  dif_pos k.isLt

/-- A computed sign is positive exactly when the determinant is. -/
theorem chi_eq_one (V : ℕ → Fin 3 → ℝ) {a b c : ℕ} (ha : a < 6) (hb : b < 6) (hc : c < 6) :
    (chi (vectorCode V) a b c == 1) = decide (0 < det3 (V a) (V b) (V c)) := by
  rw [chi_vectorCode V ha hb hc, Bool.eq_iff_iff]
  simp [signCode_eq_one]

open scoped Classical in
/-- The computed cone test is that of the lattice. -/
theorem inCone_vectorCode (V : ℕ → Fin 3 → ℝ) {q a b c : ℕ} (hq : q < 6) (ha : a < 6) (hb : b < 6)
    (hc : c < 6) : inCone (vectorCode V) q a b c =
      decide (HalfSpaceLattice.InCone (V q) (V a) (V b) (V c)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [inCone, HalfSpaceLattice.InCone, chi_vectorCode V hq hb hc, chi_vectorCode V ha hb hc,
    chi_vectorCode V ha hq hc, chi_vectorCode V ha hb hq, ← signCode_mul, signCode_eq_one,
    and_assoc]

open scoped Classical in
/-- The computed cyclic order is that seen by the viewer. -/
theorem ccw_vectorCode (V : ℕ → Fin 3 → ℝ) (h5 : V 5 = -S.n) {a b c : ℕ} (ha : a < 6) (hb : b < 6)
    (hc : c < 6) :
    ccw (vectorCode V) a b c = decide (S.IsCounterclockwise (V a) (V b) (V c)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [ccw, chi_eq_one, ha, hb, hc, h5, HalfSpaceLattice.IsCounterclockwise, or_assoc]

/-- **The passage of a visit from the code**, when `M` is the number of its vector. -/
theorem visitLoop_eq_passage (P : Plaquette) (i : Fin (loopLength S P)) (M : ℕ)
    (hx : (visit S P i).node = x) (hM : M < 5)
    (hV : visitVectors S x m m' M = (visit S P i).inward) :
    passage (vectorCode (visitVectors S x m m')) (visitSlot S P i 0) (visitSlot S P i 1) M =
      visitLoop S P i := by
  subst hx
  set V := visitVectors S (visit S P i).node m m'
  have hl : thirdSlot (visitSlot S P i 0) (visitSlot S P i 1) = visitSlot S P i 2 := by
    have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → thirdSlot a b = c := by decide
    have hi := visitSlot_injective S P i
    exact key _ _ _ (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hv : ∀ k, V (visitSlot S P i k : ℕ) = S.endVec (slotEnd S P i k) := fun k =>
    (visitVectors_end _).trans (by rw [ccwEnd_visitSlot])
  have hk : ∀ k, (visitSlot S P i k : ℕ) < 6 := fun k => by omega
  have h5 : V 5 = -S.n := by simp [V, visitVectors]
  have hori : ccw (vectorCode V) (visitSlot S P i 0) (visitSlot S P i 1) (visitSlot S P i 2) =
      visitOri S P i := by
    classical
    rw [ccw_vectorCode V h5 (hk 0) (hk 1) (hk 2), hv, hv, hv]
    exact decide_eq_decide.2 Iff.rfl
  have hroute : route (vectorCode V) (visitSlot S P i 0) (visitSlot S P i 1)
      (visitSlot S P i 2) M = S.route (visit S P i) := by
    have hM6 : M < 6 := by omega
    have hP : (5 : ℕ) < 6 := by decide
    classical
    have cone : ∀ {q a b : ℕ} {A B C : Fin 3 → ℝ}, q < 6 → a < 6 → b < 6 → V q = A → V a = B →
        V b = C →
        inCone (vectorCode V) q a b 5 = decide (HalfSpaceLattice.InCone A B C (-S.n)) := by
      intro q a b A B C hq ha hb e1 e2 e3
      subst e1 e2 e3
      rw [inCone_vectorCode V hq ha hb hP, decide_eq_decide, h5]
    have e0 : V (visitSlot S P i 0 : ℕ) = S.endVec (visit S P i).back := hv 0
    have e1 : V (visitSlot S P i 1 : ℕ) = S.endVec (visit S P i).forth := hv 1
    have e2 : V (visitSlot S P i 2 : ℕ) = S.endVec (S.leg (visit S P i)) := hv 2
    simp only [route, HalfSpaceLattice.route, chi_eq_one, hk, hM6, hP, e0, e1, hV, h5,
      cone (hk 1) (hk 0) hM6 e1 e0 hV, cone (hk 2) (hk 0) hM6 e2 e0 hV,
      cone (hk 0) hM6 (hk 1) e0 hV e1, cone (hk 2) hM6 (hk 1) e2 hV e1]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  have hg : ![visitSlot S P i 0, visitSlot S P i 1, visitSlot S P i 2] = visitSlot S P i := by
    funext k
    fin_cases k <;> rfl
  simp only [passage, hl, hori, hroute, hg, visitLoop]

/-- **The orders on the sides from the code.** -/
theorem first_eq_nodeFirst (corner : Fin 3 → Bool) :
    first (vectorCode (visitVectors S x m m')) corner = nodeFirst S x m m' corner := by
  funext p
  obtain ⟨k, c⟩ := p
  cases c
  · have hk : (k : ℕ) < 6 := by omega
    have e3 : visitVectors S x m m' 3 = m := by simp [visitVectors]
    have e4 : visitVectors S x m m' 4 = m' := by simp [visitVectors]
    have e5 : visitVectors S x m m' 5 = -S.n := by simp [visitVectors]
    simp only [first, nodeFirst, edgeFirst, chi_eq_one, hk, cond_false, visitVectors_end,
      show (3 : ℕ) < 6 by decide, show (4 : ℕ) < 6 by decide, Nat.lt_add_one, e3, e4, e5]
    simp only [Bool.cond_eq_ite, beq_iff_eq, decide_not]
  · rfl

/-- The computed test of places is `separates`. -/
theorem isBetween_eq_separates (a b y : ℕ) : isBetween a b y = separates a b y := by
  rw [Bool.eq_iff_iff]
  simp [isBetween, separates, Nat.blt, Nat.ble_eq]
  omega

/-- A chord separates alike from either end. -/
theorem separates_comm (a b y : ℕ) : separates a b y = separates b a y := by
  simp only [separates, min_comm a b, max_comm a b]

/-- A chord of a passage run backwards is one of the passage, turned round. -/
theorem swap_mem_chords_backwards {L : NodeLoop} {t : Bool} {a : NodeSide × NodeSide}
    (h : a ∈ (backwards L).chords t) : a.swap ∈ L.chords t := by
  obtain ⟨u, w, _ | ⟨y, z⟩⟩ := L <;> cases t <;>
    simp [backwards, NodeLoop.chords] at h ⊢ <;> aesop

/-- **Disjointness from the computed test**, for the passages either way round. -/
theorem disjoint_of_isDisjoint {f : NodeSide → Bool} {L L' K K' : NodeLoop}
    (h : isDisjoint f L L' = true) (hK : K = L ∨ K = backwards L)
    (hK' : K' = L' ∨ K' = backwards L') : NodeLoop.Disjoint f K K' := by
  intro t a ha b hb
  simp only [isDisjoint, List.all_eq_true, beq_iff_eq, isBetween_eq_separates] at h
  have ht : t ∈ [true, false] := by cases t <;> simp
  have key : ∀ c ∈ L.chords t, ∀ d ∈ L'.chords t, _ := h t ht
  have ha' : a ∈ L.chords t ∨ a.swap ∈ L.chords t := by
    rcases hK with rfl | rfl
    exacts [Or.inl ha, Or.inr (swap_mem_chords_backwards ha)]
  have hb' : b ∈ L'.chords t ∨ b.swap ∈ L'.chords t := by
    rcases hK' with rfl | rfl
    exacts [Or.inl hb, Or.inr (swap_mem_chords_backwards hb)]
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact key a ha' b hb'
  · exact (key a ha' _ hb').symm
  · have := key _ ha' b hb'
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    rwa [separates_comm, separates_comm _ _ (sidePlace b.2 _)] at this
  · have := key _ ha' _ hb'
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    rw [separates_comm, separates_comm _ _ (sidePlace b.1 _)] at this
    exact this.symm

end FurtherTheory.WalkerWang
