/-
Other generators between the ends of a domain of index two.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Domains

/-!
# Exchanges

A generator stays one when one or two of its points slide along circles to points that cover the
same circles.  A part of a domain of index two whose corners are such a slide splits it again.
The development of a bigon is symmetric under the half turn, so its symmetric boxes are even.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_exchange_two`: the slide of two points.
* `FloerTheory.BorderedUniqueness.CodeSquare.exists_split_of_part`: a second split.
* `FloerTheory.BorderedUniqueness.CodeSquare.Tile.two_dvd_box`: symmetric boxes of a bigon.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)}

/-- A set with the same number of points as a generator on every circle is one. -/
theorem isGenerator_of_sum_eq (hx : IsGenerator circ x)
    (h : ∀ (s : Bool) (i : Fin g),
      ∑ p, ((if p ∈ y then 1 else 0) - if p ∈ x then 1 else 0 : ℤ) *
        (if circ (p, s) = i then 1 else 0) = 0) : IsGenerator circ y := by
  intro s i
  have e : ∀ t : Finset (Fin m), ∑ p, (if p ∈ t then 1 else 0 : ℤ) *
      (if circ (p, s) = i then 1 else 0) = (t.filter fun p => circ (p, s) = i).card := fun t => by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sum_boole]
  have := h s i
  simp only [sub_mul, sum_sub_distrib, e, hx s i] at this
  omega

/-- One point slides to a point on both of its circles. -/
theorem exists_exchange_one (hx : IsGenerator circ x) {s f : Fin m} (hs : s ∈ x)
    (hu : circ (f, true) = circ (s, true)) (hl : circ (f, false) = circ (s, false)) :
    ∃ y, IsGenerator circ y ∧ ∀ p, ((if p ∈ y then 1 else 0) - if p ∈ x then 1 else 0 : ℤ) =
      (if f = p then 1 else 0) - (if s = p then 1 else 0) := by
  have key : ∀ p, ((if p ∈ insert f (x.erase s) then 1 else 0) - if p ∈ x then 1 else 0 : ℤ) =
      (if f = p then 1 else 0) - (if s = p then 1 else 0) := fun p => by
    by_cases hfx : f ∈ x
    · obtain rfl := eq_of_circ_eq hx hs hfx hu
      simp [hs]
    · by_cases h1 : f = p <;> by_cases h2 : s = p <;> simp_all [eq_comm]
  refine ⟨_, isGenerator_of_sum_eq hx fun b i => ?_, key⟩
  simp only [key, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true]
  cases b <;> simp [hu, hl]

/-- **Two points slide to two points that cover their four circles.** -/
theorem exists_exchange_two (hx : IsGenerator circ x) {s₁ s₂ f₁ f₂ : Fin m} (h₁ : s₁ ∈ x)
    (h₂ : s₂ ∈ x) (hs : s₁ ≠ s₂) (u₁ : circ (f₁, true) = circ (s₁, true))
    (u₂ : circ (f₂, true) = circ (s₂, true)) (l₁ : circ (f₁, false) = circ (s₂, false))
    (l₂ : circ (f₂, false) = circ (s₁, false)) :
    ∃ y, IsGenerator circ y ∧ ∀ p, ((if p ∈ y then 1 else 0) - if p ∈ x then 1 else 0 : ℤ) =
      (if f₁ = p then 1 else 0) + (if f₂ = p then 1 else 0) - (if s₁ = p then 1 else 0) -
        (if s₂ = p then 1 else 0) := by
  have n1 : f₁ ∉ x := fun h => hs ((eq_of_circ_eq hx h₁ h u₁).symm.trans (eq_of_circ_eq hx h₂ h l₁))
  have n2 : f₂ ∉ x := fun h => hs ((eq_of_circ_eq hx h₁ h l₂).symm.trans (eq_of_circ_eq hx h₂ h u₂))
  have n3 : f₁ ≠ f₂ := fun h => hs (eq_of_circ_eq hx h₂ h₁ (u₁.symm.trans (h ▸ u₂)))
  have key : ∀ p, ((if p ∈ insert f₁ (insert f₂ ((x.erase s₁).erase s₂)) then 1 else 0) -
      if p ∈ x then 1 else 0 : ℤ) =
      (if f₁ = p then 1 else 0) + (if f₂ = p then 1 else 0) - (if s₁ = p then 1 else 0) -
        (if s₂ = p then 1 else 0) := fun p => by
    by_cases a : f₁ = p <;> by_cases b : f₂ = p <;> by_cases c : s₁ = p <;>
      by_cases d : s₂ = p <;> simp_all [eq_comm]
  refine ⟨_, isGenerator_of_sum_eq hx fun b i => ?_, key⟩
  simp only [key, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]
  cases b <;> simp only [u₁, u₂, l₁, l₂] <;> ring

variable (hc : IsDartCode edge circ)

/-- A split of a domain into two non-negative domains of index one. -/
structure IsSplit (P : Finset (Fin m × ZMod 4)) (x z : Finset (Fin m)) (D : Fin m × ZMod 4 → ℤ)
    (y : Finset (Fin m)) (A B : Fin m × ZMod 4 → ℤ) : Prop where
  /-- The middle is a generator. -/
  generator : IsGenerator circ y
  /-- The first part. -/
  first : IsSmallDomain hc P x y A
  /-- The second part. -/
  second : IsSmallDomain hc P y z B
  /-- The parts add up. -/
  add_eq : A + B = D

/-- **A part with the corners of an exchange gives a second split**, if it is a proper part. -/
theorem exists_split_of_part (hN : IsNiceClosedCode edge circ P) {D A B : Fin m × ZMod 4 → ℤ}
    (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    (hS : IsSplit (circ := circ) hN.dart P x z D y A B) {y' : Finset (Fin m)}
    (hy' : IsGenerator circ y') {A' : Fin m × ZMod 4 → ℤ}
    (hface : ∀ d, A' (faceNext edge d) = A' d) (h0 : ∀ d, 0 ≤ A' d) (hle : ∀ d, A' d ≤ D d)
    (halt : ∀ p, alternation A' p = (if p ∈ y' then 1 else 0) - (if p ∈ x then 1 else 0))
    {k k' : Fin m × ZMod 4} (hk : A' k ≠ 0) (hk' : A' k' ≠ D k') :
    IsSplit hN.dart P x z D y' A' (D - A') := by
  have hD : HeegaardFloer.IsDomain edge P D x z :=
    hS.add_eq ▸ isDomain_add hS.first.domain hS.second.domain
  have hA' : HeegaardFloer.IsDomain edge P A' x y' := by
    refine ⟨hface, fun d hd => ?_, halt⟩
    have := hle d
    have := h0 d
    have := hD.2.1 d hd
    omega
  have hB' : HeegaardFloer.IsDomain edge P (D - A') y' z := by
    refine ⟨fun d => by simp only [Pi.sub_apply, hD.1, hface], fun d hd => by
      simp only [Pi.sub_apply, hD.2.1 d hd, hA'.2.1 d hd, sub_zero], fun p => ?_⟩
    have e := hA'.2.2 p
    have f := hD.2.2 p
    simp only [Pi.sub_apply]
    omega
  have h8 : index hN.dart x z (A' + (D - A')) = 8 := by
    rw [add_sub_cancel, ← hS.add_eq, index, indexSum_add hN.dart hS.first.domain hS.second.domain]
    have := hS.first.index_eq
    have := hS.second.index_eq
    simp only [index] at *
    omega
  obtain ⟨a, b⟩ := isSmallDomain_of_add hN hx hy' hz hA' hB' h0
    (fun d => sub_nonneg.2 (hle d)) (fun e => hk (congrFun e k))
    (fun e => hk' (sub_eq_zero.1 (congrFun e k')).symm) h8
  exact ⟨hy', a, b, add_sub_cancel _ _⟩

/-! ### Boxes of one tile -/

variable {hc} {A : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n μ : ℕ}

/-- Separate boxes of a tile are counted in it together. -/
theorem Tile.box_add_box_le (T : Tile hc A h L n μ) {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hce : c ≤ e) (he : e ≤ n) (d : Fin m × ZMod 4) :
    box (codeMap hc) h 0 L a b d + box (codeMap hc) h 0 L c e d ≤ μ * A d := by
  refine le_trans ?_ (T.box_le (i₀ := 0) (s₀ := a) le_rfl he d)
  rw [← box_add (hab.trans hbc) hce, ← box_add hab hbc]
  have := box_nonneg (M := codeMap hc) (h := h) 0 L b c d
  linarith

/-- The rows of the development of a bigon are symmetric under the half turn. -/
theorem Tile.box_mirror (T : Tile hc A h L n 2) {a b : ℕ} (hb : b ≤ n)
    (d : Fin m × ZMod 4) :
    box (codeMap hc) h 0 L (n - b) (n - a) d = box (codeMap hc) h 0 L a b d := by
  have e := box_quarter T.commutes.quarter (i₀ := 0) (i₁ := L) (s₀ := a) (s₁ := b) le_rfl hb d
  rw [box_quarter T.commutes (Nat.sub_le n a) le_rfl, Nat.sub_self, Nat.sub_zero,
    pos_quarter T.commutes le_rfl (Nat.zero_le L), Nat.sub_zero] at e
  rw [← e]
  congr 2
  have := T.half rfl 0 0 (Nat.zero_le L) (Nat.zero_le n)
  rw [Nat.sub_zero, Nat.sub_zero, DartMap.pos_zero] at this
  rw [this, (codeMap hc).rot_four]

/-- A square at the centre of the development of a bigon is even. -/
theorem Tile.two_dvd_square (T : Tile hc A h L n 2) {i s : ℕ} (hi : 2 * i + 1 = L)
    (hs : 2 * s + 1 = n) (d : Fin m × ZMod 4) : 2 ∣ square (codeMap hc) h i s d := by
  have e1 := T.half rfl i s (by omega) (by omega)
  have e2 := T.half rfl (i + 1) s (by omega) (by omega)
  rw [show L - i = i + 1 by omega, show n - s = s + 1 by omega] at e1
  rw [show L - (i + 1) = i by omega, show n - s = s + 1 by omega] at e2
  simp only [square, e1, e2, (codeMap hc).rot_four]
  omega

/-- **A symmetric box of the development of a bigon is even.** -/
theorem Tile.two_dvd_box (T : Tile hc A h L n 2) {a b : ℕ} (hab : a + b = n)
    (d : Fin m × ZMod 4) : 2 ∣ box (codeMap hc) h 0 L a b d := by
  rcases Nat.lt_or_ge b a with hba | hba
  · simp [box, Ico_eq_empty (Nat.not_lt.2 hba.le)]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  simp only [box, Int.cast_sum, ← sum_product']
  have hmirror : ∀ i s, i < L → s < n →
      square (codeMap hc) h (L - (i + 1)) (n - (s + 1)) d = square (codeMap hc) h i s d := by
    intro i s hi hs
    have e1 := T.half rfl i s hi.le hs.le
    have e2 := T.half rfl (i + 1) s hi hs.le
    have e3 := T.half rfl (i + 1) (s + 1) hi hs
    have e4 := T.half rfl i (s + 1) hi.le hs
    simp only [square, show L - (i + 1) + 1 = L - i by omega,
      show n - (s + 1) + 1 = n - s by omega, e1, e2, e3, e4, (codeMap hc).rot_four]
    ring
  refine sum_involution (fun q _ => (L - (q.1 + 1), n - (q.2 + 1))) (fun q hq => ?_)
    (fun q hq hne e => hne ?_) (fun q hq => ?_) (fun q hq => ?_)
  · simp only [mem_product, mem_Ico] at hq
    rw [hmirror _ _ hq.1.2 (by omega)]
    exact CharTwo.add_self_eq_zero _
  · simp only [mem_product, mem_Ico] at hq
    simp only [Prod.ext_iff] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
      (T.two_dvd_square (by omega) (by omega) d)
  · simp only [mem_product, mem_Ico] at hq ⊢
    omega
  · simp only [mem_product, mem_Ico] at hq
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

end FloerTheory.BorderedUniqueness.CodeSquare
