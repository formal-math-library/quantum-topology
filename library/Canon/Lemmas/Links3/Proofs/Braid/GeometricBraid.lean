import Canon.Bridge.Proofs.Clasper.BraidBallBack

/-!
# The geometric braid of a word: two drawings of one braid

Some proofs draw a word in Artin's generators by strands `Canon.BraidWord.strand` that slide past
each other; the official strands `Braid.strand` make half turns. The slots are `1, …, n` in the one
drawing and `0, …, n - 1` in the other. Moved by one along the line of the slots, the two braids of
a word are isotopic through braids with fixed end points.

## Main results

* `Published3.Links.exists_isotopy_geometricBraid`: the isotopy between the two drawings.
* `Published3.Links.isGeometricBraidOf_image_geometricBraid`: the braid of the proofs represents
  the official element of the braid group that its word represents.
-/

open Set Clasper.BraidBall
open scoped ContDiff

namespace Published3.Links

variable {n : ℕ}

/-- For every word `w` the official geometric braid and the one of the proofs, moved by one to the
left, are the first and the last stage of an isotopy through braids. At the time `v` the strand
from the slot `k` is over the point `Γ v k s` of the plane at the height `1 - s`. The end points
do not move, the strands stay apart, and they stay in the standard box of braids. -/
theorem exists_isotopy_geometricBraid (w : Canon.BraidWord n) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ,
      (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s k,
        -1 / 2 < (Γ v k s).re ∧ (Γ v k s).re < n - 1 / 2 ∧ |(Γ v k s).im| < 1) ∧
      Braid.geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      (fun x => x - !₂[1, 0, 0]) '' Canon.BraidWord.geometricBraid w =
        {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  have hend : ∀ (u : ℝ) (k : Fin n) {t : ℝ}, (t ≤ 0 ∨ (w.length : ℝ) ≤ t) →
      blend w u k t = blend w 1 k t := fun u k t ht => by
    obtain ⟨h₀, h₁⟩ := blend_re_im w u k t
    obtain ⟨h₀', h₁'⟩ := blend_re_im w 1 k t
    have h : Braid.ClosedBraid.blendPoint w u k t = Braid.ClosedBraid.blendPoint w 1 k t := by
      rcases ht with ht | ht
      · rw [Braid.ClosedBraid.blendPoint_before w u k ht,
          Braid.ClosedBraid.blendPoint_before w 1 k ht]
      · rw [Braid.ClosedBraid.blendPoint_after w u k ht,
          Braid.ClosedBraid.blendPoint_after w 1 k ht]
    exact Complex.ext (by rw [h₀, h₀', h]) (by rw [h₁, h₁', h])
  refine ⟨fun v k s => blend w (1 - v) k ((w.length : ℝ) * s), fun k => ?_, fun v k => ⟨?_, ?_⟩,
    fun v hv s => ?_, fun v hv s k => ?_, ?_, ?_⟩
  · exact (contDiff_blend w k).comp
      ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  · dsimp only
    rw [hend _ k (Or.inl (by simp)), blend_one, mul_zero, Braid.strand_zero]
  · dsimp only
    rw [hend _ k (Or.inr (by simp)), hend (1 - 0) k (Or.inr (by simp))]
  · exact blend_injective w ⟨by linarith [hv.2], by linarith [hv.1]⟩ _
  · exact blend_mem w ⟨by linarith [hv.2], by linarith [hv.1]⟩ k _
  · simp only [sub_zero, blend_one]
    rfl
  · have h := image_shift_paths (n := n) (f := fun k s => blend w (1 - 1) k ((w.length : ℝ) * s))
      (G := Canon.BraidWord.strand w) fun k z _ => by simp [blend, Canon.BraidWord.strand]
    rw [Canon.BraidWord.geometricBraid, ← h, ← image_comp]
    simp [shift]

/-- The braid that the proofs draw for the word `w`, moved by one to the left, is a geometric braid
of the official element of the braid group represented by `w`. -/
theorem isGeometricBraidOf_image_geometricBraid (w : Canon.BraidWord n) :
    Braid.IsGeometricBraidOf (Braid.BraidGroup.mk n (FreeGroup.mk w))
      ((fun x => x - !₂[1, 0, 0]) '' Canon.BraidWord.geometricBraid w) := by
  obtain ⟨Γ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_isotopy_geometricBraid w
  exact ⟨w, Γ, rfl, h₁, fun v _ => h₂ v, fun v hv s _ => h₃ v hv s, fun v hv s _ => h₄ v hv s, h₅,
    h₆⟩

end Published3.Links
