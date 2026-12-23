/-
Closed webs in which all colourings of a web in a rectangle are seen.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue

/-!
# Closing off a web in a rectangle of bricks

A rectangle of bricks is unfolded twice.  So a web in it, no edge of which leaves it on the left, is
joined to its mirror images, and every family of heights on the rectangle is part of one on the
closed web.

* `FoamCat.Sl2.IsNearBrick`: neighbours.
* `FoamCat.Sl2.exists_closure_of_rectangle`: **the closed web.**
-/

namespace FoamCat.Sl2

open GlFoam GlFoam.Brick

/-- Two bricks are neighbours or the same. -/
def IsNearBrick (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs ≤ 1 ∧ (p.2 - q.2).natAbs ≤ 1 ∧ (p.1 - q.1 + (p.2 - q.2)).natAbs ≤ 1

/-- The bricks on the two sides of a segment are neighbours. -/
theorem isNearBrick_of_segment (s : Segment) : IsNearBrick (leftBrick s) (rightBrick s) := by
  obtain ⟨p, k⟩ := s
  fin_cases k <;> simp [IsNearBrick, leftBrick, rightBrick]

/-- Different neighbours have a segment between them. -/
theorem IsNearBrick.exists_segment {p q : ℤ × ℤ} (h : IsNearBrick p q) (hpq : p ≠ q) :
    ∃ s, leftBrick s = p ∧ rightBrick s = q ∨ leftBrick s = q ∧ rightBrick s = p := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  simp only [IsNearBrick, ne_eq, Prod.mk.injEq] at h hpq
  have h1 : (i = i' ∧ j' = j - 1) ∨ (i = i' ∧ j' = j + 1) ∨ (i' = i - 1 ∧ j = j') ∨
    (i' = i + 1 ∧ j = j') ∨ (i' = i - 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j - 1) := by omega
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨((i, j), 0), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨((i, j + 1), 0), .inr ⟨rfl, by simp [rightBrick]⟩⟩
  · exact ⟨((i, j), 1), .inr ⟨rfl, rfl⟩⟩
  · exact ⟨((i + 1, j), 1), .inl ⟨by simp [leftBrick], rfl⟩⟩
  · exact ⟨((i, j), 2), .inr ⟨rfl, rfl⟩⟩
  · exact ⟨((i + 1, j - 1), 2), .inl ⟨by simp [leftBrick], rfl⟩⟩

/-- The plane is folded along two mirror lines that miss the square of size `n`. -/
def foldBrick (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (min p.1 (3 * n - p.1 - max p.2 (-(3 * n) - p.1 - p.2)), max p.2 (-(3 * n) - p.1 - p.2))

/-- Neighbours are folded onto neighbours. -/
theorem IsNearBrick.foldBrick {p q : ℤ × ℤ} (h : IsNearBrick p q) (n : ℕ) :
    IsNearBrick (foldBrick n p) (foldBrick n q) := by
  simp only [IsNearBrick, Sl2.foldBrick] at h ⊢
  omega

/-- Neighbours have nearest bricks in a rectangle that are neighbours. -/
theorem IsNearBrick.clamp {p q : ℤ × ℤ} (h : IsNearBrick p q) (c d : ℤ × ℤ) :
    IsNearBrick (c ⊔ d ⊓ p) (c ⊔ d ⊓ q) := by
  simp only [IsNearBrick, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf] at h ⊢
  omega

/-- On a rectangle in the square the plane is not folded. -/
theorem foldBrick_eq {n : ℕ} {p : ℤ × ℤ} (h : |p.1| ≤ n) (h' : |p.2| ≤ n) : foldBrick n p = p := by
  rw [abs_le] at h h'
  simp only [foldBrick, Prod.ext_iff]
  omega

/-- Only few bricks are folded onto bricks that do not lie to the left of the square. -/
theorem mem_Icc_of_foldBrick {n : ℕ} {p : ℤ × ℤ} (h : -(n : ℤ) < (foldBrick n p).1) :
    p ∈ Finset.Icc (-(20 * n : ℤ)) (20 * n) ×ˢ Finset.Icc (-(20 * n : ℤ)) (20 * n) := by
  simp only [foldBrick] at h
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- **Every web in a rectangle of bricks is seen in a closed web** to which all its families of
heights extend, if no edge leaves the rectangle on the left. -/
theorem exists_closure_of_rectangle {N : ℕ} {W : ℤ × ℤ → ℤ} {c d : ℤ × ℤ} (hcd : c ≤ d)
    (hW : ∀ s, leftBrick s ∈ Set.Icc c d → rightBrick s ∈ Set.Icc c d →
      (W (leftBrick s) - W (rightBrick s)).natAbs ≤ N)
    (h0 : ∀ p ∈ Set.Icc c d, p.1 = c.1 → W p = 0) :
    ∃ H : ℤ × ℤ →₀ ℤ, IsBounded N H ∧ (∀ p ∈ Set.Icc c d, H p = W p) ∧
      ∀ (b : Fin N → ℤ × ℤ → ℤ) (k : ℤ), (∀ p ∈ Set.Icc c d, ∑ x, b x p = k + W p) →
        (∀ x s, leftBrick s ∈ Set.Icc c d → rightBrick s ∈ Set.Icc c d →
          b x (leftBrick s) - b x (rightBrick s) = 0 ∨
            b x (leftBrick s) - b x (rightBrick s) = (W (leftBrick s) - W (rightBrick s)).sign) →
        ∃ b' : HeightFamily H N, ∀ x, ∀ p ∈ Set.Icc c d, ∀ q ∈ Set.Icc c d, q.1 = c.1 →
          b'.1 x p = b x p - b x q := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (-(n : ℤ), -(n : ℤ)) ≤ c ∧ d ≤ ((n : ℤ), (n : ℤ)) := by
    refine ⟨c.1.natAbs + c.2.natAbs + d.1.natAbs + d.2.natAbs, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      dsimp only <;> omega
  -- the nearest brick of the rectangle in the folded plane
  let g (p : ℤ × ℤ) : ℤ × ℤ := c ⊔ d ⊓ foldBrick n p
  have hgm (p : ℤ × ℤ) : g p ∈ Set.Icc c d := ⟨le_sup_left, sup_le hcd inf_le_left⟩
  have hg {p : ℤ × ℤ} (hp : p ∈ Set.Icc c d) : g p = p := by
    have h1 := hn.trans hp.1
    have h2 := hp.2.trans hn'
    have : foldBrick n p = p := foldBrick_eq (abs_le.2 ⟨h1.1, h2.1⟩) (abs_le.2 ⟨h1.2, h2.2⟩)
    simp only [g, this, inf_eq_right.2 hp.2, sup_eq_right.2 hp.1]
  have hnear (s : Segment) : IsNearBrick (g (leftBrick s)) (g (rightBrick s)) :=
    ((isNearBrick_of_segment s).foldBrick n).clamp c d
  have hfin (f : ℤ × ℤ → ℤ) (hf : ∀ p ∈ Set.Icc c d, p.1 = c.1 → f p = 0) (p : ℤ × ℤ)
      (hp : f (g p) ≠ 0) :
      p ∈ Finset.Icc (-(20 * n : ℤ)) (20 * n) ×ˢ Finset.Icc (-(20 * n : ℤ)) (20 * n) :=
    mem_Icc_of_foldBrick (hn.1.trans_lt (not_le.1 fun h => hp (hf _ (hgm p)
      (sup_eq_left.2 (inf_le_right.trans h)))))
  refine ⟨Finsupp.onFinset _ (fun p => W (g p)) (hfin W h0), fun s => ?_,
    fun p hp => congrArg W (hg hp), fun b k hk hb => ?_⟩
  · change (W (g (leftBrick s)) - W (g (rightBrick s))).natAbs ≤ N
    by_cases h : g (leftBrick s) = g (rightBrick s)
    · simp [h]
    · obtain ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hnear s).exists_segment h <;>
        have := hW t (h1 ▸ hgm _) (h2 ▸ hgm _) <;> rw [h1, h2] at this <;> omega
  -- the heights do not change along the left side of the rectangle
  have hcol (x : Fin N) (j : ℕ) (hj : c.2 + j ≤ d.2) : b x (c.1, c.2 + j) = b x c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hm (i : ℕ) (hi : c.2 + i ≤ d.2) : (c.1, c.2 + i) ∈ Set.Icc c d :=
        ⟨⟨le_rfl, by simp⟩, hcd.1, hi⟩
      have h1 := hb x ((c.1, c.2 + (j + 1 : ℕ)), 0)
      have h2 : c.2 + (j + 1 : ℕ) - 1 = c.2 + j := by push_cast; ring
      simp only [leftBrick, rightBrick, h2] at h1
      have h3 := h1 (hm _ hj) (hm _ (by omega))
      rw [h0 _ (hm _ hj) rfl, h0 _ (hm _ (by omega)) rfl, sub_self, Int.sign_zero, or_self,
        sub_eq_zero] at h3
      rw [h3, ih (by omega)]
  have hd (x : Fin N) (p : ℤ × ℤ) (hp : p ∈ Set.Icc c d) (h1 : p.1 = c.1) : b x p = b x c := by
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hp.1.2)
    have h2 : p.2 = c.2 + j := by omega
    rw [← hcol x j (h2 ▸ hp.2.2), ← h1, ← h2]
  refine ⟨⟨fun x => Finsupp.onFinset _ (fun p => b x (g p) - b x c)
    (hfin (fun p => b x p - b x c) fun p hp h => sub_eq_zero.2 (hd x p hp h)),
      Finsupp.ext fun p => ?_, fun x s => ?_⟩, fun x p hp q hq hq' => ?_⟩
  · have hc : c ∈ Set.Icc c d := ⟨le_rfl, hcd⟩
    rw [Finsupp.finsetSum_apply]
    change ∑ x, (b x (g p) - b x c) = W (g p)
    rw [Finset.sum_sub_distrib, hk _ (hgm _), hk _ hc, h0 c hc rfl]
    ring
  · change b x (g (leftBrick s)) - b x c - (b x (g (rightBrick s)) - b x c) = 0 ∨
      b x (g (leftBrick s)) - b x c - (b x (g (rightBrick s)) - b x c) =
        (W (g (leftBrick s)) - W (g (rightBrick s))).sign
    rw [sub_sub_sub_cancel_right]
    by_cases h : g (leftBrick s) = g (rightBrick s)
    · exact .inl (by rw [h, sub_self])
    obtain ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hnear s).exists_segment h
    · have := hb x t (h1 ▸ hgm _) (h2 ▸ hgm _)
      rwa [h1, h2] at this
    · have := hb x t (h1 ▸ hgm _) (h2 ▸ hgm _)
      rwa [h1, h2, ← neg_sub, neg_eq_zero, ← neg_sub (W _), Int.sign_neg, neg_inj] at this
  · change b x (g p) - b x c = b x p - b x q
    rw [hg hp, hd x q hq hq']

end FoamCat.Sl2
