import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerAnalysis.SURG.DiscLabel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.DualMap

/-!
# Jumps across the dual circle

The map to the circle of an index turns on no lower circle and on no circle of a winding of a set
with the index, and once on the translate of its dual circle.  So the labels of a triangle of the
triple balance its jump across the dual circle, and those of a disc of the winding balance
themselves: two triangles with the same last two corners over joined generators jump alike across
the dual circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.hasJump_dual_eq`:
  the two jumps are equal. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- **The jumps across the dual circle agree.** -/
theorem hasJump_dual_eq (hs : F.IsThetaShift A j n h η ψ) {x g y v : SymmetricProductSpace X d}
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h)) x g)
    {e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) x y v}
    {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) g y v}
    {f f₀ : X → ℤ}
    (hf : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f)
    (hf₀ : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ f₀) {t : ℝ} {m m₀ : ℤ}
    (htl : F.dual j (t, -3 / 4) ∉ Manifold3.circleSet F.lower)
    (htA : F.dual j (t, -3 / 4) ∉ Manifold3.circleSet (F.family A n h))
    (hm : HasJump f (F.family (A.erase j) n (F.shiftHeights j h η ψ) (F.idx j)) t m)
    (hm₀ : HasJump f₀ (F.family (A.erase j) n (F.shiftHeights j h η ψ) (F.idx j)) t m₀) :
    m = m₀ := by
  classical
  have ha := F.isCurveFamily_lower
  have hb := hs.small.isCurveFamily A
  have hc := hs.small_shift.isCurveFamily (A.erase j)
  obtain ⟨u, hfl, hfam⟩ := F.exists_dualMap j
  choose Hb hHb using fun l => exists_isCircleLift u (hb.continuous l)
  choose Hc hHc using fun l => exists_isCircleLift u (hc.continuous l)
  have hnb : ∀ l θ, Hb l (θ + 2 * π) = Hb l θ + ((0 : ℤ) : ℝ) * (2 * π) := fun l θ => by
    rw [hfam A n h (fun l => (hs.small.contDiff l).continuous) hs.small.periodic l _ (hHb l) θ,
      if_neg fun e => e.2 hs.mem]
  set nc : Fin d → ℤ := fun l => if l = F.idx j then 1 else 0 with hnc'
  have hnc : ∀ l θ, Hc l (θ + 2 * π) = Hc l θ + (nc l : ℝ) * (2 * π) := fun l θ => by
    rw [hfam _ n _ (fun l => (hs.small_shift.contDiff l).continuous) hs.small_shift.periodic l _
      (hHc l) θ, hnc']
    simp
  have hcoff : ∀ l, nc l ≠ 0 → ∀ i,
      F.family (A.erase j) n (F.shiftHeights j h η ψ) l (Circle.exp t) ∉ range (F.lower i) ∧
      F.family (A.erase j) n (F.shiftHeights j h η ψ) l (Circle.exp t) ∉
        range (F.family A n h i) := fun l hl i => by
    obtain rfl : l = F.idx j := by_contra fun e => hl (if_neg e)
    rw [hs.erase_idx_exp]
    exact ⟨fun e => htl (mem_iUnion.2 ⟨i, e⟩), fun e => htA (mem_iUnion.2 ⟨i, e⟩)⟩
  have hcut : ∀ H : Fin d → ℝ → ℝ, (fun l => cutLift (H l) 0 0) = H := fun H =>
    funext fun l => funext fun θ => by simp [cutLift]
  -- the balance of a triangle
  have key : ∀ {p : SymmetricProductSpace X d}
      (c : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) p y v) {f : X → ℤ}
      {m : ℤ}, HS.IsTriangleMultiplicities F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) c f →
      HasJump f (F.family (A.erase j) n (F.shiftHeights j h η ψ) (F.idx j)) t m →
      (pointSum (F.family (A.erase j) n (F.shiftHeights j h η ψ))
            (fun l => cutLift (Hc l) (nc l) t) y -
          pointSum (F.family (A.erase j) n (F.shiftHeights j h η ψ))
            (fun l => cutLift (Hc l) (nc l) t) v) +
        (pointSum (F.family A n h) Hb p - pointSum (F.family A n h) Hb y) +
        (m : ℝ) * (2 * π) = 0 := by
    intro p c f m hf hm
    induction c using Quot.ind with
    | mk w =>
      have e := triangle_label_identity ha hb hc w.2 (φ := f)
        (fun q h₁ h₂ h₃ => hf.hasWindingAt q (fun i hi => h₁ (mem_iUnion.2 ⟨i, hi⟩))
          (fun i hi => h₂ (mem_iUnion.2 ⟨i, hi⟩)) fun i hi => h₃ (mem_iUnion.2 ⟨i, hi⟩))
        hfl hHb hHc hnb hnc (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => m)
        (fun _ h0 => absurd rfl h0) hcoff (fun _ h0 => absurd rfl h0) fun l hl => by
          obtain rfl : l = F.idx j := by_contra fun e => hl (if_neg e)
          exact hm
      simpa [hcut, hnc'] using e
  obtain ⟨g', hg'⟩ := exists_isDomain φ
  have hdisc := disc_label_identity ha hb hg' u (Ha := fun _ => 0)
    (fun a => isCircleLift_zero (hfl a)) hHb (na := fun _ => 0) (nb := fun _ => 0)
    (fun _ _ => by simp) hnb (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ h0 => absurd rfl h0) (fun _ h0 => absurd rfl h0) (fun _ h0 => absurd rfl h0)
    fun _ h0 => absurd rfl h0
  have h00 : ∀ p, pointSum F.lower (fun _ => (0 : ℝ → ℝ)) p = 0 := fun p => by
    rw [Surgery.pointSum]
    split_ifs <;> simp
  simp only [hcut, h00, sub_zero, zero_add, Int.cast_zero, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero] at hdisc
  have h₁ := key e hf hm
  have h₀ := key e₀ hf₀ hm₀
  exact_mod_cast mul_right_cancel₀ (b := 2 * π) Real.two_pi_pos.ne'
    (show (m : ℝ) * (2 * π) = (m₀ : ℝ) * (2 * π) by linarith)

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
