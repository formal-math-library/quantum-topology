/-
The colour matrix of the switch relation has trivial kernel.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchWindow
import Mathlib.Logic.Equiv.Defs

/-!
# The kernel of the switch relation

Two foams lead into the square that raises the brick `p` first: one from the opposite square, by a
step of two units at `p`, and, for each power of its variable, one from the web without rungs, by a
step of one unit.  In the first matrix a pair of families may have an entry only if they differ by
a step at `p`; between `γ - c'` and `γ + c` the entry is a multiple of `1 / (x_c - x_{c'})`.  The
matrix of both kinds of rows has trivial kernel.

* `GlFoam.Brick.IsStep`: two families differ by a step at `p`.
* `GlFoam.Brick.IsSwitchWindow.eq_zero_of_rows`: the kernel is trivial.
* `GlFoam.Brick.mirror`, `GlFoam.Brick.IsSwitchWindow.mirror`: the reflection that exchanges the
  two squares.
-/

namespace GlFoam

namespace Brick

open MvPolynomial (X C)

variable {N : ℕ}

/-- The second family is the first with some pigments raised by one at `p`. -/
def IsStep (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) : Prop :=
  ∀ x, (∀ q, q ≠ p → a x q = b x q) ∧ (a x p = b x p ∨ a x p = b x p + 1)

/-- A right mover is raised to the family of the raised height. -/
noncomputable def IsSwitchWindow.raised {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (γ : HeightFamily H N) (c : rightMovers p γ.1) :
    HeightFamily (H + Finsupp.single p 1) N :=
  ⟨_, hw.raise_rightMover γ.2 c.2⟩

/-- Different right movers give different families. -/
theorem IsSwitchWindow.raised_injective {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}
    (hw : IsSwitchWindow N H p) (γ : HeightFamily H N) : Function.Injective (hw.raised γ) := by
  intro c d h
  have := congrArg (fun a : HeightFamily (H + Finsupp.single p 1) N => a.1 c.1 p) h
  simp [IsSwitchWindow.raised, Pi.single_apply] at this
  exact this

variable {k K : Type*} [CommRing k] [IsDomain k] [Field K]

/-- **The kernel of the switch.**  A vector on the families of the raised height that the rows from
the lowered height and, for `t < n`, the rows from the height itself annihilate is zero, `n` being
the difference of the thicknesses of the two strands. -/
theorem IsSwitchWindow.eq_zero_of_rows {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (f : MvPolynomial (Fin N) k →+* K) (hf : Function.Injective f) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)))
    (M : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily (H + Finsupp.single p 1) N → K)
    (T : Fin n → HeightFamily H N → HeightFamily (H + Finsupp.single p 1) N → K)
    (U : ∀ γ : HeightFamily H N, rightMovers p γ.1 → K)
    (V : ∀ γ : HeightFamily H N, leftMovers p γ.1 → K)
    (hU : ∀ γ c, U γ c ≠ 0) (hV : ∀ γ c, V γ c ≠ 0)
    (hM₀ : ∀ b a, ¬ IsStep p b.1 a.1 → M b a = 0)
    (hM₁ : ∀ b a, IsStep p b.1 a.1 → (∃ x, a.1 x (below p) ≠ a.1 x (above p)) → M b a ≠ 0)
    (hM₂ : ∀ (γ : HeightFamily H N) (q : leftMovers p γ.1) (hl : H (lowerRight p) < H p) c,
      ∃ s : k, s ≠ 0 ∧ M ⟨_, hw.lower_leftMover γ.2 hl q.2⟩ (hw.raised γ c) =
        V γ q * U γ c * f (C s) / (f (X c.1) - f (X q.1)))
    (hT₀ : ∀ t γ a, a ∉ Set.range (hw.raised γ) → T t γ a = 0)
    (hT : ∀ t γ c, T t γ (hw.raised γ c) = U γ c * f (X c.1) ^ (t : ℕ))
    (w : HeightFamily (H + Finsupp.single p 1) N → K) (h₁ : ∀ b, ∑ a, M b a * w a = 0)
    (h₂ : ∀ t γ, ∑ a, T t γ a * w a = 0) : w = 0 := by
  classical
  have hb : below p ≠ p := by simp [below, Prod.ext_iff]
  -- the families with different heights below and above are met by one row each
  have hoff : ∀ a : HeightFamily (H + Finsupp.single p 1) N,
      (∃ x, a.1 x (below p) ≠ a.1 x (above p)) → w a = 0 := fun a hne => by
    obtain ⟨c, d, hcd, -, hd⟩ := hw.exists_raised a.2
    have hne' : c ≠ d := fun he => by
      subst he
      obtain ⟨x, hx⟩ := hne
      have := hcd x
      omega
    obtain ⟨-, hB⟩ := hw.lower_raised_of_ne a.2 hne' hcd hd
    set b : HeightFamily (H + Finsupp.single p (-1)) N := ⟨_, hB⟩
    have hstep : IsStep p b.1 a.1 := fun x => ⟨fun q hq => (raise_apply_of_ne _ _ x hq).symm, by
      simp only [b, raise_apply_self, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> omega⟩
    have h := h₁ b
    rw [Fintype.sum_eq_single a fun a' ha' => ?_, mul_eq_zero] at h
    · exact h.resolve_left (hM₁ b a hstep hne)
    · rw [hM₀ b a' fun hs => ha' (Subtype.ext ?_).symm, zero_mul]
      exact hw.eq_of_raised a.2 a'.2
        (fun x q hq => ((hstep x).1 q hq).trans ((hs x).1 q hq).symm) hne
  -- for each family of the height the others are those of a switch matrix
  have hdiag : ∀ γ : HeightFamily H N, (fun c => w (hw.raised γ c)) = 0 := fun γ => by
    have hcard : (leftMovers p γ.1).card + n = (rightMovers p γ.1).card := by
      have := hw.card_movers γ.2
      omega
    have hl : ∀ q : leftMovers p γ.1, H (lowerRight p) < H p := fun q =>
      hw.lt_of_leftMover γ.2 q.2
    refine eq_zero_of_switch_rows f hf (disjoint_movers p γ.1) hcard
      (fun q c => M ⟨_, hw.lower_leftMover γ.2 (hl q) q.2⟩ (hw.raised γ c)) (U γ) (V γ) (hU γ)
      (hV γ) (fun q c => hM₂ γ q (hl q) c) _ (fun q => ?_) fun t => ?_
    · have hinj := hw.raised_injective γ
      rw [Fintype.sum_of_injective (hw.raised γ) hinj _
        (fun a => M ⟨_, hw.lower_leftMover γ.2 (hl q) q.2⟩ a * w a) (fun a ha => ?_) fun c => rfl]
      · exact h₁ _
      by_cases hs : IsStep p (Brick.raise γ.1 p (Pi.single q.1 (-1))) a.1
      · obtain ⟨c, d, hcd, hc, -⟩ := hw.exists_raised a.2
        have hout : ∀ x r, r ≠ p → a.1 x r = γ.1 x r := fun x r hr =>
          ((hs x).1 r hr).trans (raise_apply_of_ne _ _ x hr)
        have hflat : ∀ x, a.1 x (below p) = γ.1 x p ∧ a.1 x (above p) = γ.1 x p := fun x => by
          rw [hout x _ hb, hout x _ (by simp [above, Prod.ext_iff])]
          exact hw.flat γ.2 x
        obtain rfl : c = d := by
          by_contra hne
          have := hcd c
          rw [if_pos rfl, if_neg hne] at this
          have := hflat c
          omega
        have hcm : c ∈ rightMovers p γ.1 := by
          have hl' := hout c (lowerLeft p) (by simp [lowerLeft, Prod.ext_iff])
          have hr' := hout c (lowerRight p) (by simp [lowerRight, Prod.ext_iff])
          have hc₀ := (hflat c).1
          simp only [rightMovers, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        refine absurd ⟨⟨c, hcm⟩, Subtype.ext (funext fun x => Finsupp.ext fun r => ?_)⟩ ha
        rcases eq_or_ne r p with rfl | hr
        · simp only [IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]
          rw [(hcd x).1, (hflat x).1]
        · exact (raise_apply_of_ne _ _ x hr).trans (hout x r hr).symm
      · rw [hM₀ _ _ hs, zero_mul]
    · rw [Fintype.sum_of_injective (hw.raised γ) (hw.raised_injective γ) _
        (fun a => T t γ a * w a) (fun a ha => by rw [hT₀ t γ a ha, zero_mul])
        fun c => by rw [hT]]
      exact h₂ t γ
  funext a
  by_cases hne : ∃ x, a.1 x (below p) ≠ a.1 x (above p)
  · exact hoff a hne
  simp only [not_exists, not_not] at hne
  obtain ⟨c, d, hcd, hc, -⟩ := hw.exists_raised a.2
  obtain rfl : c = d := by
    by_contra h
    have := hcd c
    rw [if_pos rfl, if_neg h] at this
    have := hne c
    omega
  obtain ⟨hγ, hcm, hrec⟩ := hw.lower_raised_of_eq a.2 hcd hc
  rw [show a = hw.raised ⟨_, hγ⟩ ⟨c, hcm⟩ from Subtype.ext hrec.symm]
  exact congrFun (hdiag ⟨_, hγ⟩) ⟨c, hcm⟩

section Mirror

/-- The reflection of the bricks that exchanges the columns `i` and `-i`. -/
def mirrorBrick : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (-q.1, q.1 + q.2)
  invFun q := (-q.1, q.1 + q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- A height reflected and negated: strands that run upwards again run upwards. -/
noncomputable def mirror (g : ℤ × ℤ →₀ ℤ) : ℤ × ℤ →₀ ℤ :=
  -Finsupp.equivMapDomain mirrorBrick g

/-- The values of a reflected height. -/
@[simp]
theorem mirror_apply (g : ℤ × ℤ →₀ ℤ) (q : ℤ × ℤ) : mirror g q = -g (mirrorBrick q) := rfl

/-- Reflecting twice gives back the height. -/
@[simp]
theorem mirror_mirror (g : ℤ × ℤ →₀ ℤ) : mirror (mirror g) = g := by
  ext q
  simp [mirrorBrick]

/-- Reflection is additive. -/
theorem mirror_add (g g' : ℤ × ℤ →₀ ℤ) : mirror (g + g') = mirror g + mirror g' := by
  ext q
  simp; ring

/-- The reflection of a change at one brick. -/
theorem mirror_single (p : ℤ × ℤ) (m : ℤ) :
    mirror (Finsupp.single p m) = Finsupp.single (mirrorBrick p) (-m) := by
  rw [mirror, Finsupp.equivMapDomain_single, Finsupp.single_neg]

/-- Reflection carries the jumps to jumps, each up to one sign. -/
theorem exists_jump_mirror (s : Segment) :
    ∃ (s' : Segment) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ g, jump (mirror g) s = ε * jump g s' := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  match k with
  | 0 =>
    refine ⟨((-i, i + j), 0), -1, Or.inr rfl, fun g => ?_⟩
    simp [jump, leftBrick, rightBrick, mirrorBrick]
    ring_nf
  | 1 =>
    refine ⟨((-i + 1, i + j - 1), 2), 1, Or.inl rfl, fun g => ?_⟩
    simp [jump, leftBrick, rightBrick, mirrorBrick]
    ring_nf
  | 2 =>
    refine ⟨((-i + 1, i + j), 1), 1, Or.inl rfl, fun g => ?_⟩
    simp [jump, leftBrick, rightBrick, mirrorBrick]
    ring_nf

/-- Reflection carries families to families. -/
theorem IsHeightFamily.mirror {H : ℤ × ℤ →₀ ℤ} {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily H h) : IsHeightFamily (Brick.mirror H) fun a => Brick.mirror (h a) := by
  refine ⟨?_, fun a s => ?_⟩
  · ext q
    simp only [Finsupp.finsetSum_apply, mirror_apply, Finset.sum_neg_distrib]
    rw [← hh.1, Finsupp.finsetSum_apply]
  · obtain ⟨s', ε, hε, hj⟩ := exists_jump_mirror s
    rw [hj, hj, Int.sign_mul]
    rcases hh.2 a s' with h0 | h0
    · exact Or.inl (by rw [h0, mul_zero])
    · refine Or.inr ?_
      rw [h0]
      rcases hε with rfl | rfl <;> simp

/-- The families of a reflected height are the reflected families. -/
noncomputable def mirrorEquiv {H H' : ℤ × ℤ →₀ ℤ} (e : Brick.mirror H = H') :
    HeightFamily H N ≃ HeightFamily H' N where
  toFun h := ⟨fun a => Brick.mirror (h.1 a), e ▸ h.2.mirror⟩
  invFun h := ⟨fun a => Brick.mirror (h.1 a), by
    have := h.2.mirror
    rwa [show Brick.mirror H' = H by rw [← e, mirror_mirror]] at this⟩
  left_inv h := Subtype.ext (funext fun a => mirror_mirror _)
  right_inv h := Subtype.ext (funext fun a => mirror_mirror _)

/-- A window whose right strand is not empty and whose left strand is not full reflects to a
window. -/
theorem IsSwitchWindow.mirror {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (hl : H (lowerRight p) < H p) (hk : H (lowerLeft p) - H p < N) :
    IsSwitchWindow N (Brick.mirror H) (mirrorBrick p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [below, above, lowerLeft, upperLeft, lowerRight, upperRight, mirrorBrick] <;>
    ring_nf at * <;> omega

end Mirror

end Brick

end GlFoam
