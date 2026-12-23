/-
Parallels of a marked strand on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Planar

/-!
# Parallels of a marked strand

Doubling the chord of a marked strand, or erasing it, carries the operation of one strand to that
of two parallel strands, or of none.  Hence a closed marked strand with a dotted unknot of its own
cancels, and a neighbour slides over a closed marked strand.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.marked_parallels`: doubling and erasing.
* `HandleCalculus.FreeBP.LayeredLaws.ringedClosure_sem`, `slid_sem`: cancel and slide.
-/

open Kirby Kirby.KirbyDiagram

namespace HandleCalculus.FreeBP

namespace LayeredOps

variable (O : LayeredOps)

theorem op_realize_side {l r l' r' : ℕ} (f : KirbyDiagram l l') (g : KirbyDiagram r r')
    (k l₀ : ℕ) (s : O.St) :
    O.op ((MarkedStrand.side f g).realize k) l₀ s =
      O.op g (l₀ + (l' + k)) (O.op f l₀ s) := by
  simp only [MarkedStrand.realize, op_tensor, op_id]

theorem op_realize_passRight (l r : ℕ) (o : Bool) (k l₀ : ℕ) (s : O.St) :
    O.op ((MarkedStrand.passRight l r o).realize k) l₀ s =
      O.run (bundleProg o k 1) (l₀ + l) s := by
  simp only [MarkedStrand.realize, op_comp, op_tensor, op_strands, op_id]
  rw [op, diagProg_bundleCrossing]

theorem op_realize_passLeft (l r : ℕ) (o : Bool) (k l₀ : ℕ) (s : O.St) :
    O.op ((MarkedStrand.passLeft l r o).realize k) l₀ s =
      O.run (bundleProg (!o) 1 k) (l₀ + l) s := by
  simp only [MarkedStrand.realize, op_comp, op_tensor, op_strands, op_id]
  rw [op, diagProg_bundleCrossing]

theorem op_bundleKink (b : Bool) (k l : ℕ) (s : O.St) :
    O.op (bundleKink b k) l s =
      O.run (nestedCapProg k) (l + k)
        (O.run (bundleProg b k k) l (O.run (nestedCupProg k) (l + k) s)) := by
  simp only [bundleKink, op_comp, op_tensor, op_strands, op_id]
  simp only [op, diagProg_bundleCrossing, diagProg_nestedCap, diagProg_nestedCup]

theorem op_realize_kink (l r : ℕ) (b : Bool) (k l₀ : ℕ) (s : O.St) :
    O.op ((MarkedStrand.kink l r b).realize k) l₀ s = O.op (bundleKink b k) (l₀ + l) s := by
  simp only [MarkedStrand.realize, op_tensor, op_id]

theorem op_realize_ring (l i j r k l₀ : ℕ) (s : O.St) :
    O.op ((MarkedStrand.ring l i j r).realize k) l₀ s =
      O.op (KirbyDiagram.ring (i + k + j)) (l₀ + l) s := by
  simp only [MarkedStrand.realize, op_comp, op_tensor, op_strands, op_id]

end LayeredOps

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem marked_kink (b : Bool) (p q : ℕ) (s : O.St) (hpq : p < q) (hq : q < O.size s)
    (hm : O.mate s p = q) :
    O.mate (O.op (bundleKink b 1) p s) p = q ∧
      O.dbl p (O.op (bundleKink b 1) p s) = O.op (bundleKink b 2) p (O.dbl p s) ∧
      O.erase p (O.op (bundleKink b 1) p s) = O.op (bundleKink b 0) p (O.erase p s) := by
  have k1 : O.op (bundleKink b 1) p s = O.cap (p + 1) (O.cross b p (O.cup (p + 1) s)) := by
    rw [O.op_bundleKink, O.runProg_nestedCap_one, O.runProg_bundle_one_one]
    rfl
  have hu := L.size_cup (i := p + 1) (s := s) (by omega)
  have hu₁ := (L.mate_cup (p + 1) s (by omega)).1
  have hu₂ := L.mate_act_apart .cup (p + 1) s p (by simp only [Gen.arity]; omega) (by omega)
    (by simp only [Apart, Gen.arity]; omega)
  simp only [genShift, Gen.arity, Gen.coarity, hm] at hu₂
  rw [if_pos (by omega), if_neg (by omega), show q + 2 - 0 = q + 2 by omega] at hu₂
  have hu₃ := L.mate_mate (O.cup (p + 1) s) (x := p + 1) (by omega)
  rw [hu₁] at hu₃
  have hv := L.size_cross b (i := p) (s := O.cup (p + 1) s) (by omega)
  have hv₁ := L.mate_cross b p (O.cup (p + 1) s) p (by omega) (by omega)
  rw [hu₂, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hv₁
  have hv₂ := L.mate_cross b p (O.cup (p + 1) s) (p + 1 + 1) (by omega) (by omega)
  rw [hu₃, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_right] at hv₂
  have hv₃ := L.mate_mate (O.cross b p (O.cup (p + 1) s)) (x := p + 1 + 1) (by omega)
  rw [hv₂] at hv₃
  have hw := L.mate_cap (p + 1) (O.cross b p (O.cup (p + 1) s)) (by omega) (by omega)
  rw [hv₁, hv₂] at hw
  simp only [genShift, Gen.arity, Gen.coarity] at hw
  rw [if_neg (by omega), if_pos (by omega), show q + 2 + 0 - 2 = q by omega] at hw
  have hw' := L.size_cap (i := p + 1) (s := O.cross b p (O.cup (p + 1) s)) (by omega)
  have hw'' := L.mate_mate (O.cap (p + 1) (O.cross b p (O.cup (p + 1) s))) (x := q) (by omega)
  rw [hw] at hw''
  refine ⟨by rw [k1]; exact hw'', ?_, ?_⟩
  · rw [k1, L.dbl_merge_linked p (p + 1) _ (by omega) hv₂ (by omega) (by omega),
      L.dbl_cross_left' b p _ ⟨by omega, by omega⟩ (by omega), L.dbl_cup (p + 1) s (by omega)]
    have hs₂ := L.size_dbl p s ⟨by omega, by omega⟩
    have hU := L.size_nestedCup (n := 2) (l := p + 1) (s := s) (by omega)
    have hU₁ := L.mate_run_outside (fits_nestedCupProg 2) (p + 1) p s (by omega) (by omega)
      (by omega) (by omega)
    rw [hm, if_pos (by omega), if_neg (by omega), show q + (2 + 2) - 0 = q + 4 by omega] at hU₁
    have e₀ := L.dbl_run (fits_nestedCupProg 2) (p + 1) p s (by omega) ⟨by omega, by omega⟩
      (by omega) (by omega)
    rw [hm, if_pos (by omega), show dblGap p q (p + 1) = p + 2 by
      simp only [dblGap]; split_ifs <;> omega] at e₀
    rw [show O.cup (p + 1 + 1) (O.cup (p + 1) s) = O.run (nestedCupProg 2) (p + 1) s from rfl]
    generalize O.run (nestedCupProg 2) (p + 1) s = U at hU hU₁ e₀ ⊢
    have hc₁ := L.mate_cross b p U p (by omega) (by omega)
    rw [hU₁, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hc₁
    have hcs := L.size_cross b (i := p) (s := U) (by omega)
    rw [show p + 1 + 1 = p + 1 + 1 from rfl,
      L.dbl_cross_left b (p + 1) _ ⟨by omega, by omega⟩ (by omega),
      L.dbl_cross_left b p U ⟨by omega, by omega⟩ (by omega), e₀,
      O.op_bundleKink, O.runProg_nestedCap_two, O.runProg_bundle_succ, O.runProg_bundle_one_left]
    have hX := L.size_nestedCup (n := 2) (l := p + 2) (s := O.dbl p s) (by omega)
    generalize O.run (nestedCupProg 2) (p + 2) (O.dbl p s) = X at hX ⊢
    have hx1 := L.size_cross b (i := p + 1) (s := X) (by omega)
    have ec := L.act_act (.cross b) (.cross b) p (p + 2) (O.cross b (p + 1) X)
      (by simp only [Gen.arity]; omega) (by simp only [Gen.arity]; omega)
    simp only [Gen.arity, Gen.coarity, Nat.add_sub_cancel] at ec
    simp only [O.runProg_passProg_succ, show O.run (passProg b 0) = fun _ t => t from rfl,
      Nat.add_zero]
    rw [show p + 1 + 1 = p + 2 from rfl, show p + 1 + 2 = p + 2 + 1 by omega]
    exact congrArg (fun t => O.cap (p + 2) (O.cap (p + 2 + 1) (O.cross b (p + 1) t))) ec
  · rw [k1, L.erase_merge_linked p (p + 1) _ (by omega) hv₂ (by omega) (by omega),
      L.erase_cross_left' b p _ ⟨by omega, by omega⟩ (by omega), L.erase_cup (p + 1) s (by omega),
      Nat.add_sub_cancel, O.op_bundleKink]
    rfl

theorem marked_ring (i j l : ℕ) (q : ℕ) (s : O.St) (hq : l + i + 1 + j ≤ q)
    (hs : q < O.size s) (hm : O.mate s (l + i) = q) :
    O.mate (O.op (KirbyDiagram.ring (i + 1 + j)) l s) (l + i) = q ∧
      O.dbl (l + i) (O.op (KirbyDiagram.ring (i + 1 + j)) l s) =
        O.op (KirbyDiagram.ring (i + 2 + j)) l (O.dbl (l + i) s) ∧
      O.erase (l + i) (O.op (KirbyDiagram.ring (i + 1 + j)) l s) =
        O.op (KirbyDiagram.ring (i + 0 + j)) l (O.erase (l + i) s) := by
  have hN : i + 1 + j = j + 1 + i := by omega
  have hB := L.size_band (k := i + 1 + j) (l := l) (s := s) (by omega)
  have hB₁ := L.mate_band_inside (k := i + 1 + j) (l := l) (j := i) (s := s) (by omega) (by omega)
  rw [show l + (2 * (i + 1 + j) - 1 - i) = l + (i + 1 + j) + j by omega] at hB₁
  have hB₂ := L.mate_band_outside (k := i + 1 + j) (l := l) (x := l + i) (s := s) (by omega)
    (by omega)
  rw [hm, insertShift, if_neg (by omega), insertShift, if_neg (by omega)] at hB₂
  have hCi := fits_nestedCapProg i
  have hCj := fits_nestedCapProg j
  have hu := L.size_nestedCap (n := i) (l := l + (i + 1 + j) + j + 1)
    (s := O.band (i + 1 + j) l s) (by omega)
  have hu₁ := L.mate_run_outside hCi (l + (i + 1 + j) + j + 1) (l + i) (O.band (i + 1 + j) l s)
    (by omega) (by omega) (by omega) (by omega)
  rw [hB₁, if_pos (by omega), if_pos (by omega)] at hu₁
  have hu₂ := L.mate_run_outside hCi (l + (i + 1 + j) + j + 1) (l + i + 2 * (i + 1 + j))
    (O.band (i + 1 + j) l s) (by omega) (by omega) (by omega) (by omega)
  rw [hB₂, if_neg (by omega), if_neg (by omega),
    show l + i + 2 * (i + 1 + j) + 0 - (i + i) = l + (i + 1 + j) + j + 1 by omega] at hu₂
  have hu₃ := L.mate_mate
    (O.run (nestedCapProg i) (l + (i + 1 + j) + j + 1) (O.band (i + 1 + j) l s)) (x := l + i)
    (by omega)
  rw [hu₁] at hu₃
  have hw := L.size_cap (i := l + (i + 1 + j) + j)
    (s := O.run (nestedCapProg i) (l + (i + 1 + j) + j + 1) (O.band (i + 1 + j) l s)) (by omega)
  have hw₁ := L.mate_cap (l + (i + 1 + j) + j)
    (O.run (nestedCapProg i) (l + (i + 1 + j) + j + 1) (O.band (i + 1 + j) l s)) (by omega)
    (by omega)
  rw [hu₃, hu₂] at hw₁
  simp only [genShift, Gen.arity, Gen.coarity] at hw₁
  rw [if_pos (by omega), if_neg (by omega)] at hw₁
  have ht : O.op (KirbyDiagram.ring (i + 1 + j)) l s =
      O.run (nestedCapProg j) (l + (i + 1 + j)) (O.cap (l + (i + 1 + j) + j)
        (O.run (nestedCapProg i) (l + (i + 1 + j) + j + 1) (O.band (i + 1 + j) l s))) := by
    rw [O.op_ring]
    nth_rewrite 1 [hN]
    rw [O.runProg_nestedCap_add, O.runProg_nestedCap_succ]
    rfl
  have hp : O.IsLeftEnd s (l + i) := ⟨by omega, by omega⟩
  have hp' : O.IsLeftEnd (O.band (i + 1 + j) l s) (l + i) :=
    L.isLeftEnd_band (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have e := L.mate_run_outside hCj (l + (i + 1 + j)) (l + i) _ (by rw [hw]; omega)
      (by rw [hw]; omega) (by omega) (by rw [hw₁]; omega)
    rw [if_pos (by omega), hw₁, if_neg (by omega)] at e
    rw [ht, e]
    omega
  · have e₁ := L.dbl_run hCj (l + (i + 1 + j)) (l + i) _ (by rw [hw]; omega)
      ⟨by rw [hw₁]; omega, by rw [hw₁, hw]; omega⟩ (by omega) (by rw [hw₁]; omega)
    rw [if_pos (by omega), hw₁, show dblGap (l + i)
        (q + 2 * (i + 1 + j) + 0 - (i + i) + 0 - 2) (l + (i + 1 + j)) = l + (i + 1 + j) + 1 by
      simp only [dblGap]; split_ifs <;> omega] at e₁
    rw [ht, e₁, L.dbl_merge_separate (l + i) (l + (i + 1 + j) + j) _ (by omega) hu₃ (by omega)
      (by omega)]
    have e₂ := L.dbl_run hCi (l + (i + 1 + j) + j + 1) (l + i) (O.band (i + 1 + j) l s)
      (by omega) hp' (by omega) (by omega)
    rw [if_pos (by omega), hB₁, show dblGap (l + i) (l + (i + 1 + j) + j)
        (l + (i + 1 + j) + j + 1) = l + (i + 1 + j) + j + 3 by
      simp only [dblGap]; split_ifs <;> omega] at e₂
    have e₂' := L.dbl_band_chord (i + j) i l s (by omega) (by omega)
    rw [show i + j + 1 = i + 1 + j by omega] at e₂'
    rw [e₂, e₂', show i + j + 2 = i + 2 + j by omega]
    have hS := L.size_band (k := i + 2 + j) (l := l) (s := s) (by omega)
    have hS₂ := L.mate_band_outside (k := i + 2 + j) (l := l) (x := l + i) (s := s) (by omega)
      (by omega)
    rw [hm, insertShift, if_neg (by omega), insertShift, if_neg (by omega)] at hS₂
    have e₃ := L.dbl_run hCi (l + (i + 1 + j) + j + 3) (l + i + 2 * (i + 2 + j))
      (O.band (i + 2 + j) l s) (by omega) ⟨by omega, by omega⟩ (by omega) (by omega)
    rw [hS₂, if_neg (by omega),
      show l + i + 2 * (i + 2 + j) + 0 - (i + i) = l + (i + 1 + j) + j + 3 by omega,
      show dblGap (l + i + 2 * (i + 2 + j)) (q + 2 * (i + 2 + j))
        (l + (i + 1 + j) + j + 3) = l + (i + 1 + j) + j + 3 by
      simp only [dblGap]; split_ifs <;> omega] at e₃
    have e₄ := L.dbl_band (i + 2 + j) l (l + i) s (by omega) hp
    rw [hm, insertShift, if_neg (by omega), show dblGap (l + i) q l = l by
      simp only [dblGap]; split_ifs <;> omega] at e₄
    have hr : ∀ (x : ℕ) (t : O.St), O.run (nestedCapProg (i + 2 + j)) x t =
        O.run (nestedCapProg j) x
          (O.cap (x + j) (O.cap (x + j + 1) (O.run (nestedCapProg i) (x + (j + 2)) t))) :=
      fun x t => by
        rw [show i + 2 + j = j + 2 + i by omega, O.runProg_nestedCap_add,
          O.runProg_nestedCap_add j 2, O.runProg_nestedCap_two]
    rw [e₃, e₄, O.op_ring, hr, show l + (i + 2 + j) = l + (i + 1 + j) + 1 by omega,
      show l + (i + 1 + j) + j + 1 = l + (i + 1 + j) + 1 + j by omega,
      show l + (i + 1 + j) + j + 2 = l + (i + 1 + j) + 1 + j + 1 by omega,
      show l + (i + 1 + j) + j + 3 = l + (i + 1 + j) + 1 + (j + 2) by omega]
  · have e₁ := L.erase_run hCj (l + (i + 1 + j)) (l + i) _ (by rw [hw]; omega)
      ⟨by rw [hw₁]; omega, by rw [hw₁, hw]; omega⟩ (by omega) (by rw [hw₁]; omega)
    rw [if_pos (by omega), hw₁, show eraseShift (l + i)
        (q + 2 * (i + 1 + j) + 0 - (i + i) + 0 - 2) (l + (i + 1 + j)) = l + (i + j) by
      simp only [eraseShift]; split_ifs <;> omega] at e₁
    rw [ht, e₁, L.erase_merge_separate (l + i) (l + (i + 1 + j) + j) _ (by omega) hu₃ (by omega)
      (by omega)]
    have e₂ := L.erase_run hCi (l + (i + 1 + j) + j + 1) (l + i) (O.band (i + 1 + j) l s)
      (by omega) hp' (by omega) (by omega)
    rw [if_pos (by omega), hB₁, show eraseShift (l + i) (l + (i + 1 + j) + j)
        (l + (i + 1 + j) + j + 1) = l + (i + j) + j by
      simp only [eraseShift]; split_ifs <;> omega] at e₂
    have e₂' := L.erase_band_chord (i + j) i l s (by omega) (by omega)
    rw [show i + j + 1 = i + 1 + j by omega] at e₂'
    rw [e₂, e₂', show l + (i + 1 + j) + j - 1 = l + (i + j) + j by omega]
    have hS := L.size_band (k := i + j) (l := l) (s := s) (by omega)
    have hS₂ := L.mate_band_outside (k := i + j) (l := l) (x := l + i) (s := s) (by omega)
      (by omega)
    rw [hm, insertShift, if_neg (by omega), insertShift, if_neg (by omega)] at hS₂
    have e₃ := L.erase_run hCi (l + (i + j) + j) (l + i + 2 * (i + j))
      (O.band (i + j) l s) (by omega) ⟨by omega, by omega⟩ (by omega) (by omega)
    rw [hS₂, if_neg (by omega),
      show l + i + 2 * (i + j) + 0 - (i + i) = l + (i + j) + j by omega,
      show eraseShift (l + i + 2 * (i + j)) (q + 2 * (i + j)) (l + (i + j) + j) =
        l + (i + j) + j by
      simp only [eraseShift]; split_ifs <;> omega] at e₃
    have e₄ := L.erase_band (i + j) l (l + i) s (by omega) hp
    rw [hm, insertShift, if_neg (by omega), show eraseShift (l + i) q l = l by
      simp only [eraseShift]; split_ifs <;> omega] at e₄
    have hr : ∀ (x : ℕ) (t : O.St), O.run (nestedCapProg (i + j)) x t =
        O.run (nestedCapProg j) x (O.run (nestedCapProg i) (x + j) t) :=
      fun x t => by rw [Nat.add_comm i j, O.runProg_nestedCap_add]
    rw [e₃, e₄, O.op_ring, Nat.add_zero, hr]

/-- Doubling and erasing the chord of a marked strand give the parallels. -/
theorem marked_parallels {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∀ (l₀ : ℕ) (s : O.St), l₀ + l + r + 1 < O.size s → O.mate s (l₀ + l) = l₀ + l + r + 1 →
      O.mate (O.op (T.realize 1) l₀ s) (l₀ + l') = l₀ + l' + r' + 1 ∧
        O.dbl (l₀ + l') (O.op (T.realize 1) l₀ s) =
          O.op (T.realize 2) l₀ (O.dbl (l₀ + l) s) ∧
        O.erase (l₀ + l') (O.op (T.realize 1) l₀ s) =
          O.op (T.realize 0) l₀ (O.erase (l₀ + l) s) := by
  induction T with
  | @comp l r l' r' l'' r'' S T ihS ihT =>
    intro l₀ s hs hm
    obtain ⟨m₁, d₁, e₁⟩ := ihS l₀ s hs hm
    have hz := L.size_op (S.realize 1) (l := l₀) (s := s) (by omega)
    obtain ⟨m₂, d₂, e₂⟩ := ihT l₀ (O.op (S.realize 1) l₀ s) (by omega) m₁
    simp only [MarkedStrand.realize, O.op_comp]
    exact ⟨m₂, by rw [d₂, d₁], by rw [e₂, e₁]⟩
  | @side l r l' r' f g =>
    intro l₀ s hs hm
    simp only [O.op_realize_side]
    have hp : O.IsLeftEnd s (l₀ + l) := ⟨by omega, by omega⟩
    have hf := L.size_op f (l := l₀) (s := s) (by omega)
    have hfm := L.mate_run_outside (fits_diagProg f) l₀ (l₀ + l) s (by omega) (by omega)
      (by omega) (by omega)
    rw [hm, if_neg (by omega), if_neg (by omega),
      show l₀ + l + l' - l = l₀ + l' by omega] at hfm
    have df := L.dbl_run (fits_diagProg f) l₀ (l₀ + l) s (by omega) hp (by omega) (by omega)
    have ef := L.erase_run (fits_diagProg f) l₀ (l₀ + l) s (by omega) hp (by omega) (by omega)
    rw [hm, if_neg (by omega), show l₀ + l + l' - l = l₀ + l' by omega,
      show dblGap (l₀ + l) (l₀ + l + r + 1) l₀ = l₀ by
        simp only [dblGap]; split_ifs <;> omega] at df
    rw [hm, if_neg (by omega), show l₀ + l + l' - l = l₀ + l' by omega,
      show eraseShift (l₀ + l) (l₀ + l + r + 1) l₀ = l₀ by
        simp only [eraseShift]; split_ifs <;> omega] at ef
    change O.mate (O.run (diagProg f) l₀ s) _ = _ at hfm
    change O.size (O.run (diagProg f) l₀ s) = _ at hf
    simp only [LayeredOps.op] at df ef ⊢
    generalize O.run (diagProg f) l₀ s = u at hf hfm df ef ⊢
    have hp' : O.IsLeftEnd u (l₀ + l') := ⟨by omega, by omega⟩
    have hgm := L.mate_run_outside (fits_diagProg g) (l₀ + (l' + 1)) (l₀ + l') u (by omega)
      (by omega) (by omega) (by omega)
    have dg := L.dbl_run (fits_diagProg g) (l₀ + (l' + 1)) (l₀ + l') u (by omega) hp' (by omega)
      (by omega)
    have eg := L.erase_run (fits_diagProg g) (l₀ + (l' + 1)) (l₀ + l') u (by omega) hp'
      (by omega) (by omega)
    rw [hfm, if_pos (by omega), if_neg (by omega)] at hgm
    rw [hfm, if_pos (by omega), df,
      show dblGap (l₀ + l') (l₀ + l + r + 1 + l' - l) (l₀ + (l' + 1)) = l₀ + (l' + 2) by
        simp only [dblGap]; split_ifs <;> omega] at dg
    rw [hfm, if_pos (by omega), ef,
      show eraseShift (l₀ + l') (l₀ + l + r + 1 + l' - l) (l₀ + (l' + 1)) = l₀ + (l' + 0) by
        simp only [eraseShift]; split_ifs <;> omega] at eg
    exact ⟨by rw [hgm]; omega, dg, eg⟩
  | passRight l r o =>
    intro l₀ s hs hm
    simp only [O.op_realize_passRight, O.runProg_bundle_two_one, O.runProg_bundle_one_one,
      O.runProg_bundle_zero_left]
    have e := L.mate_cross o (l₀ + l) s (l₀ + l) (by omega) (by omega)
    rw [hm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at e
    refine ⟨?_, ?_, ?_⟩
    · rw [show l₀ + (l + 1) = l₀ + l + 1 from rfl, e]; omega
    · exact L.dbl_cross_left o (l₀ + l) s ⟨by omega, by omega⟩ (by omega)
    · exact L.erase_cross_left o (l₀ + l) s ⟨by omega, by omega⟩ (by omega)
  | passLeft l r o =>
    intro l₀ s hs hm
    simp only [O.op_realize_passLeft, O.runProg_bundle_one_left, O.runProg_passProg_succ,
      show ∀ (b : Bool) (x : ℕ) (t : O.St), O.run (passProg b 0) x t = t from fun _ _ _ => rfl,
      Nat.add_zero]
    rw [show l₀ + (l + 1) = l₀ + l + 1 from rfl] at hm ⊢
    have e := L.mate_cross (!o) (l₀ + l) s (l₀ + l + 1) (by omega) (by omega)
    rw [hm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at e
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; omega
    · exact L.dbl_cross_left' (!o) (l₀ + l) s ⟨by omega, by omega⟩ (by omega)
    · exact L.erase_cross_left' (!o) (l₀ + l) s ⟨by omega, by omega⟩ (by omega)
  | kink l r b =>
    intro l₀ s hs hm
    simp only [O.op_realize_kink]
    exact L.marked_kink b (l₀ + l) (l₀ + l + r + 1) s (by omega) (by omega) hm
  | ring l i j r =>
    intro l₀ s hs hm
    simp only [O.op_realize_ring]
    rw [show l₀ + (l + i) = l₀ + l + i by omega] at hm ⊢
    exact L.marked_ring i j (l₀ + l) _ s (by omega) (by omega) hm

/-- A closed marked strand with a dotted unknot of its own cancels. -/
theorem ringedClosure_sem {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    O.Sem T.ringedClosure (T.realize 0) := by
  intro l₀ s h
  have hc := L.size_cup (i := l₀ + l) (s := s) (by omega)
  obtain ⟨m, -, e⟩ := L.marked_parallels T l₀ (O.cup (l₀ + l) s) (by omega)
    (L.mate_cup (l₀ + l) s (by omega)).1
  have ht := L.size_op (T.realize 1) (l := l₀) (s := O.cup (l₀ + l) s) (by omega)
  have he := L.size_erase (l₀ + l') (O.op (T.realize 1) l₀ (O.cup (l₀ + l) s))
    ⟨by omega, by omega⟩
  simp only [MarkedStrand.ringedClosure, O.op_comp, O.op_tensor, O.op_id, O.op_cup, O.op_cap,
    O.op_ring, O.runProg_nestedCap_one, O.band_one, Nat.add_zero]
  rw [show l₀ + (l' + 1) = l₀ + l' + 1 from rfl, show l₀ + l' + 1 + 1 = l₀ + l' + 2 from rfl,
    L.lam_absorb (l₀ + l') _ (by omega) (by omega), L.cap_lam _ _ (by omega), e,
    L.erase_cup _ _ (by omega)]

/-- A neighbour slides over a closed marked strand. -/
theorem slid_sem {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    O.Sem (T.closure.tensor (KirbyDiagram.id 1)) T.slid := by
  intro l₀ s h
  have hc := L.size_cup (i := l₀ + l) (s := s) (by omega)
  obtain ⟨m, d, -⟩ := L.marked_parallels T l₀ (O.cup (l₀ + l) s) (by omega)
    (L.mate_cup (l₀ + l) s (by omega)).1
  rw [L.dbl_cup (l₀ + l) s (by omega)] at d
  have ht := L.size_op (T.realize 1) (l := l₀) (s := O.cup (l₀ + l) s) (by omega)
  simp only [MarkedStrand.closure, MarkedStrand.slid, O.op_comp, O.op_tensor, O.op_id, O.op_cup,
    O.op_cap, O.op_strands] at d m ht ⊢
  simp only [LayeredOps.op, diagProg_nestedCap, diagProg_nestedCup,
    O.runProg_nestedCap_two] at d m ht ⊢
  rw [show O.run (nestedCupProg 2) (l₀ + l) s = O.cup (l₀ + l + 1) (O.cup (l₀ + l) s) from rfl,
    ← d, show l₀ + (l' + 2 + 0) + 1 = l₀ + l' + 3 by omega]
  generalize O.run (diagProg (T.realize 1)) l₀ (O.cup (l₀ + l) s) = t at m ht ⊢
  have hp : O.IsLeftEnd t (l₀ + l') := ⟨by omega, by omega⟩
  have hv := L.size_dbl _ t hp
  have hcl := L.dbl_close (l₀ + l') t (by omega) (by omega)
  have ht' := L.size_cap (i := l₀ + l') (s := t) (by omega)
  generalize O.dbl (l₀ + l') t = v at hv hcl ⊢
  have hw := L.size_cap (i := l₀ + l' + 3) (s := v) (by omega)
  have e₁ := L.act_act .cap .cup (l₀ + l' + 1) (l₀ + l' + 3) (O.cap (l₀ + l' + 3) v)
    (by simp only [Gen.arity]; omega) (by simp only [Gen.arity]; omega)
  have e₂ := L.act_act .cap .cap (l₀ + l' + 1) (l₀ + l' + 3) v
    (by simp only [Gen.arity]; omega) (by simp only [Gen.arity]; omega)
  simp only [Gen.arity, Gen.coarity] at e₁ e₂
  rw [show l₀ + l' + 3 + 0 - 2 = l₀ + l' + 1 by omega] at e₁ e₂
  have hz := L.size_cap (i := l₀ + l' + 1) (s := O.cap (l₀ + l' + 3) v) (by omega)
  refine Eq.symm ((congrArg (O.cap (l₀ + l')) e₁.symm).trans ?_)
  rw [show O.act .cup (l₀ + l' + 1) = O.cup (l₀ + l' + 1) from rfl,
    show O.act .cap (l₀ + l' + 1) = O.cap (l₀ + l' + 1) from rfl,
    L.zigzag_right (l₀ + l') _ (by omega)]
  refine (e₂.symm.trans (congrArg (O.cap (l₀ + l' + 1)) hcl)).trans ?_
  exact L.zigzag_left (l₀ + l') _ (by omega)

end LayeredLaws

end HandleCalculus.FreeBP
