/-
The crossings of the strands with the meridian and middle circles of twisted coordinates.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralTwist
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.StrandBand

/-!
# The crossings of a strand with the twisted circles

Let the coordinates of a frame `G` be those of `F` twisted by `σ`.  A strand of the lower circles
meets the meridian of `G` on the axis, and the lower points of the middle circle on its climbing
half are the levels of the spiral curves of the strands.

## Main results

* `FloerTheory.NegativeDefinite.turn_mem_inter`: the two ends of a triangle are crossings.
* `FloerTheory.NegativeDefinite.turn_injective`: the end determines the turn.
* `FloerTheory.NegativeDefinite.existsUnique_turn_of_mem`: every crossing on the climbing half is one
  level of one strand.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F G : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (G.families hε hε' i))ᶜ)
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W L c : ℝ} {σ : ℝ → ℝ}

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [Finite ι] in
/-- **The ends of a spiral are crossings.**  The strand meets the meridian of the twisted frame
on the axis, and its middle circle at the height of a level of the spiral curve. -/
theorem turn_mem_inter
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    {w θ : ℝ} (hw : 0 < w) (hwW : w < W) (hθ : |θ| ≤ 1) {T : ℝ → ℝ} (p : ι)
    (hT : T (-(w * θ)) = c + σ (-(w * θ)) - gam p (w * θ)) {j : ℤ}
    (he : spiralCurve hε hε' w T θ = 2 * π * j) :
    F.torus (gam p 0, 0) ∈ range (G.lower (cir p)) ∩ range (G.meridianSystem (Fin.last t)) ∧
      F.torus (gam p (w * θ), w * θ) ∈
        range (G.lower (cir p)) ∩ range (G.middleSystem hε hε' (Fin.last t)) := by
  obtain ⟨η, h⟩ := hstrand p
  have hy : w * θ ∈ Ioo (-W) W := abs_lt.1 (lt_of_le_of_lt (by
    rw [abs_mul, abs_of_pos hw]; exact mul_le_of_le_one_right hw.le hθ) hwW)
  refine ⟨⟨hlow ▸ h.mem 0 ⟨by linarith, by linarith⟩, ?_⟩, hlow ▸ h.mem _ hy, ?_⟩
  · rw [TriangleFrame.meridianSystem, Fin.snoc_last, TriangleFrame.range_meridian]
    refine ⟨gam p 0 - c - σ 0, ?_⟩
    simp only [htor, neg_zero]
    congr 2
    ring
  · simp only [TriangleFrame.middleSystem, Fin.snoc_last]
    rw [G.range_longitude_graph (exists_middleHeight_add_one hε hε')]
    refine ⟨-(w * θ), ?_⟩
    rw [spiralCurve, hT, mul_right_inj' Real.two_pi_pos.ne'] at he
    simp only [htor, neg_neg]
    refine Eq.trans ?_ (by simpa using F.torus_periodic (gam p (w * θ), w * θ) j 0 :
      F.torus (gam p (w * θ) + j, w * θ) = F.torus (gam p (w * θ), w * θ))
    congr 2
    linarith

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [Finite ι] in
/-- **Every crossing on the climbing half is a level.**  A lower point of the middle circle at
`u = - w r`, `0 ≤ r ≤ 1`, is on one strand `p`, where the turns of the diagonal and of the twist
against the strand are a whole number. -/
theorem existsUnique_turn_of_mem
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    {w r : ℝ} (hw : 0 < w) (hwW : w < W) (hr : r ∈ Icc (0 : ℝ) 1)
    (hm : G.torus (-(w * r), middleHeight hε hε' (-(w * r))) ∈ circleSet G.lower) :
    ∃! p, ∃ j : ℤ, ∀ T : ℝ → ℝ, T (-(w * r)) = c + σ (-(w * r)) - gam p (w * r) →
      spiralCurve hε hε' w T r = 2 * π * j := by
  simp only [hlow, htor, neg_neg] at hm
  have hwr : |w * r| < W := lt_of_le_of_lt (by
    rw [abs_mul, abs_of_pos hw, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right hw.le hr.2) hwW
  obtain ⟨p, ⟨j, hj⟩, huniq⟩ := hlines _ hwr hm
  simp only at hj
  refine ⟨p, ⟨j, fun T hT => ?_⟩, fun q ⟨i, hi⟩ => huniq q ⟨i, ?_⟩⟩
  · rw [spiralCurve, hT]
    exact congrArg (2 * π * ·) (by linarith)
  · have h := hi (fun _ => c + σ (-(w * r)) - gam q (w * r)) rfl
    rw [spiralCurve, mul_right_inj' Real.two_pi_pos.ne'] at h
    simp only
    linarith

omit [Nonempty S] [CompactSpace S] [Finite ι] [RiemannSurface S] in
/-- **Different turns end at different points.**  The end of a spiral determines its strand, its
height and its level. -/
theorem turn_injective (hWF : W ≤ F.radius)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    {w θ θ' : ℝ} (hw : 0 < w) (hwW : w < W) (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    {T T' : ℝ → ℝ} {p p' : ι}
    (hT : T (-(w * θ)) = c + σ (-(w * θ)) - gam p (w * θ))
    (hT' : T' (-(w * θ')) = c + σ (-(w * θ')) - gam p' (w * θ')) {j j' : ℤ}
    (he : spiralCurve hε hε' w T θ = 2 * π * j) (he' : spiralCurve hε hε' w T' θ' = 2 * π * j')
    (e : F.torus (gam p (w * θ), w * θ) = F.torus (gam p' (w * θ'), w * θ')) :
    p = p' ∧ θ = θ' ∧ j = j' := by
  have hheight : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → |w * r| < W := fun {r} hr => lt_of_le_of_lt (by
    rw [abs_mul, abs_of_pos hw, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right hw.le hr.2) hwW
  have hmem : ∀ {r : ℝ} (q : ℝ), r ∈ Icc (0 : ℝ) 1 → ((q, w * r) : ℝ × ℝ) ∈ cross F.radius :=
    fun {r} q hr => mem_cross.2 (Or.inr ⟨0, by simpa using (hheight hr).trans_le hWF⟩)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := F.torus_injective _ (hmem _ hθ) _ (hmem _ hθ') e
  simp only at ha hb
  have hb0 : |((b : ℤ) : ℝ)| < 1 := by
    rw [← hb]
    obtain ⟨h1, h2⟩ := abs_lt.1 ((hheight hθ).trans_le hWF)
    obtain ⟨h3, h4⟩ := abs_lt.1 ((hheight hθ').trans_le hWF)
    exact abs_lt.2 ⟨by linarith [F.radius_lt], by linarith [F.radius_lt]⟩
  rw [show b = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast hb0), Int.cast_zero, sub_eq_zero,
    mul_right_inj' hw.ne'] at hb
  subst hb
  obtain ⟨η, h⟩ := hstrand p
  obtain ⟨q, -, huniq⟩ := hlines (gam p (w * θ), w * θ) (hheight hθ)
    (mem_iUnion.2 ⟨_, h.mem _ (abs_lt.1 (hheight hθ))⟩)
  obtain rfl := (huniq p ⟨0, by simp⟩).trans
    (huniq p' ⟨a, by simp only; linarith⟩).symm
  rw [spiralCurve, hT, mul_right_inj' Real.two_pi_pos.ne'] at he
  rw [spiralCurve, hT', mul_right_inj' Real.two_pi_pos.ne'] at he'
  exact ⟨rfl, rfl, by exact_mod_cast he.symm.trans he'⟩

end FloerTheory.NegativeDefinite

end
