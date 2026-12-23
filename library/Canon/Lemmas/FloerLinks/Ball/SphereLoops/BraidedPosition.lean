/-
A closed braid in the class of a link, with a chosen component outermost.
-/
import Canon.Knot.LinkIsotopy
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# Closed braids with a chosen component outermost

By Alexander's theorem every link is isotopic to the closed braid of a word.  A letter and its
inverse added at the end of the word and one cyclic rotation move the slot in which a component
starts down by one, so that any chosen component may be assumed to start in the slot `0`, the
outermost one.

## Main results

* `Braid.IsClosedBraidFrom.exists_slot_zero`: the slot of a chosen component becomes `0`.
* `Knot.Link.exists_isotopy_closedBraid_slot_zero`: an isotopy carries a chosen component of a
  link to the outermost component of a closed braid.
-/

open scoped ContDiff Manifold
open Braid

/-- Euclidean space of three dimensions. -/
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

namespace Braid

variable {n : ℕ}

/-- The closed braid of a word is isotopic to one in which a chosen component starts in the slot
`0`. -/
theorem IsClosedBraidFrom.exists_slot_zero {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) E₃ m} (hL : IsClosedBraidFrom w f L) (c : Fin m) :
    ∃ (w' : List (Fin (n - 1) × Bool)) (f' : Fin m → Fin n) (L' : Knot.Link (𝓡 3) E₃ m),
      IsClosedBraidFrom w' f' L' ∧ (f' c : ℕ) = 0 ∧ L'.IsotopicB L := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (f c : ℕ) = k := ⟨_, rfl⟩
  induction k generalizing w f L with
  | zero => exact ⟨w, f, L, hL, hk, Knot.Link.IsotopicB.refl L⟩
  | succ k ih =>
    have hlt : k + 1 < n := hk ▸ (f c).isLt
    let l : Fin (n - 1) := ⟨k, by omega⟩
    obtain ⟨L₁, hL₁, h₁⟩ := hL.exists_isotopic_append_cancel l true
    rw [show w ++ [(l, true), (l, !true)] = (w ++ [(l, true)]) ++ [(l, !true)] by simp] at hL₁
    obtain ⟨L₂, hL₂, h₂⟩ := hL₁.exists_isotopic_rotate
    have hslot : (BraidGroup.adjSwap n l (f c) : ℕ) = k := by
      rw [BraidGroup.adjSwap, show f c = ⟨l.val + 1, hlt⟩ from Fin.ext hk, Equiv.swap_apply_right]
    obtain ⟨w', f', L', hL', hf', h'⟩ := ih hL₂ hslot
    exact ⟨w', f', L', hL', hf', h'.trans (h₂.trans h₁.symm)⟩

end Braid

namespace Knot.Link

variable {m : ℕ}

/-- A link isotopic, with numbered components, to a renumbering of a second one is joined to it
by an isotopy that renumbers so. -/
theorem exists_isotopy_endPerm {L L' : Link (𝓡 3) E₃ m} {σ : Equiv.Perm (Fin m)}
    (h : L.IsotopicB (L'.reindex σ)) : ∃ g : Isotopy L L', ∀ i, g.endPerm i = σ i := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hone : F (TangleB.Curve.smoothStep 1) = L'.reindex σ := by
    rw [TangleB.Curve.smoothStep_of_ge (by norm_num), h1]
  let g : Isotopy L L' :=
    { toFun := fun t => F (TangleB.Curve.smoothStep t)
      contMDiff' := fun i => (hF i).comp
        (((contMDiff_iff_contDiff.2 TangleB.Curve.smoothStep_contDiff).comp
          contMDiff_fst).prodMk contMDiff_snd)
      start' := ⟨1 / 3, by norm_num, fun t ht => by
        rw [TangleB.Curve.smoothStep_of_le ht.le, h0]⟩
      finish' := ⟨1 / 3, by norm_num, fun t ht => by
        rw [TangleB.Curve.smoothStep_of_ge (show (2 : ℝ) / 3 ≤ t by linarith),
          TangleB.Curve.smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]⟩
      isReparametrization' := ⟨σ, fun _ => id, fun i =>
        ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by rw [hone]; rfl⟩⟩ }
  refine ⟨g, fun i => ?_⟩
  have hi := (g.endParam_spec i).2.2.2 0
  rw [show g.toFun 1 = L'.reindex σ from hone] at hi
  exact (L'.injective hi).1.symm

/-- **Braided position.** An isotopy carries a chosen component of a link to the component of a
closed braid that starts in the outermost slot. -/
theorem exists_isotopy_closedBraid_slot_zero (K : Link (𝓡 3) E₃ m) (i : Fin m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n) (L : Link (𝓡 3) E₃ m)
      (g : Isotopy K L), IsClosedBraidFrom w f L ∧ (f (g.endPerm i) : ℕ) = 0 := by
  obtain ⟨K₁, h01, hbr⟩ := K.exists_isotopic_braided
  obtain ⟨n, β, w, C, -, ⟨f, hf⟩, hC⟩ := IsBraided.exists_isClosure (K := K₁) hbr
  obtain ⟨w', f', L, hL, hzero, hLC⟩ := hf.exists_slot_zero i
  obtain ⟨g, hg⟩ := exists_isotopy_endPerm (σ := Equiv.refl (Fin m))
    (h01.trans (hLC.trans hC).symm)
  exact ⟨n, w', f', L, g, hL, by rw [hg i]; exact hzero⟩

end Knot.Link
