/-
Matching diagrams of a planar open book.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCrossings
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeAngle
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeWrithe
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.Reading

/-!
# Matching diagrams of a planar open book

A 3-manifold is given by surgery on the closed braid of a pure braid with all framings `0`, and by a
framed Heegaard diagram with the crossings of the arcs of the page.  The diagram of the closed braid
in one-bridge position has the same crossings, and its numbers match those of the Heegaard diagram.

## Main results

* `FurtherProofs.KuperbergHennings.HasMatchingDiagrams.of_hasArcDiagram`: the two diagrams match.
-/

open scoped ContDiff Topology Manifold
open Complex (I)
open Set Braid Braid.ClosedBraid Diagram Kuperberg

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o o' : Manifold.Orientation (𝓡∂ 3) M} {n m : ℕ}
  {w : List (Fin (n - 1) × Bool)} {d : ℝ}

/-- **The diagrams of a planar open book match**: the link diagram of the closed braid in one-bridge
position and the Heegaard diagram with the crossings of the arcs of the page. -/
theorem HasMatchingDiagrams.of_hasArcDiagram (hw : strandPerm w = 1)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsClosedBraidFrom w id L) (hM : Kirby.IsSurgery ⟨L.toSphere, 0⟩ M o')
    (hd : 0 < d) (hd' : d ≤ 1 / 30)
    (h : ∀ (k j : Fin n) (s : ℝ), (underArc w 0 (k.val + d) s).re = j.val →
      (deriv (underArc w 0 (k.val + d)) s).re ≠ 0) (A : ArcCrossings w 0 d m) {α : Fin n → ℝ → ℝ}
    (hα : ∀ k, IsArcAngle w 0 d k (α k))
    (hA : HasArcDiagram A.line A.image A.lineList A.imageList
      (fun x => ⌊1 / 2 - α (A.image x) (-A.depth x) / Real.pi⌋) o) : HasMatchingDiagrams o o' := by
  have hpi := Real.pi_pos
  obtain ⟨F, H₁, H₂, α', γ, N, T, c, c', e, e', hcode, hpres, hN⟩ := hA
  obtain ⟨K, hLK, hK⟩ := exists_bridgeLink (0 : Fin n → ℤ) hw hd.le hd' hL
  obtain ⟨D, hDK, hD⟩ := exists_bridgeDiagram hw hd.le hd' h hK
  choose θ hθ hθ' hunder hover using fun k => exists_bridgeAngle hw hd.le hd' (hD k) (hα k)
  have hpar := fun x => crossing_param hw hd hd' (A.height_pos x) (A.depth_pos x) (A.underArc_eq x)
  have hpt := fun x =>
    bridgePoint_crossing hw hd hd' (A.height_pos x) (A.depth_pos x) (A.underArc_eq x)
  have hs := fun x => riseTime_mem (k := A.line x) (A.height_pos x) (hpar x).1.1.le
  have hr := fun x => riseTime_mem (k := A.image x) (A.depth_pos x) (hpar x).1.2.le
  have hne : ∀ x, ¬SameParam (A.line x) (A.image x) (riseTime n (A.line x) (A.height x))
      (-riseTime n (A.image x) (A.depth x)) := fun x ⟨_, l, h1⟩ => by
    have h2 := hpar x
    rw [show riseTime n (A.line x) (A.height x) = -riseTime n (A.image x) (A.depth x) +
      l * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi] at h2
    linarith [h2.2.1, h2.2.2, margin_pos (n := n)]
  have hmeet : ∀ x, D (A.line x) (riseTime n (A.line x) (A.height x)) =
      D (A.image x) (-riseTime n (A.image x) (A.depth x)) := fun x => by
    rw [hD, hD, (hpt x).1, (hpt x).2]
  refine HasMatchingDiagrams.of_angles (b := fun _ => -(Real.pi / 2)) (i := A.line) (j := A.image)
    (s := fun x => riseTime n (A.line x) (A.height x))
    (r := fun x => -riseTime n (A.image x) (A.depth x)) (W := fun _ => 1) (θ := θ)
    (lower := fun k => (A.lineList k).reverse) (upper := fun k => (A.imageList k).reverse)
    hcode.1 (by simpa using hcode) hpres hM hLK.toSphere hDK
    (fun k => selfWrithe_bridge hw hd hd' h hK hDK (hD k))
    (fun x => ⟨by linarith [(hs x).1], by linarith [(hs x).2]⟩)
    (fun x => ⟨by linarith [(hr x).2], by linarith [(hr x).1]⟩)
    (fun x y _ => by linarith [(hr x).1, (hs y).1]) hmeet (fun x => ?_) (fun x y hxy => ?_)
    (fun p hp => ?_) (fun k => ⟨hθ k, by simpa using hθ' k⟩) (fun _ => odd_one) (fun k => ?_)
    (fun k => ?_) c c' e e' (fun x => ?_) fun x => (hN x).2
  · exact isOver_of_sin_pos hd.le hd' hK hDK (hmeet x) (hne x)
      (by linarith [(hpar x).2.1, margin_pos (n := n)])
      (by linarith [(hpar x).2.2, margin_pos (n := n)])
  · simp only [hD, (hpt _).1] at hxy
    have h1 := planePoint_injective hxy
    exact A.label_injective x y (Fin.ext (by simpa using congrArg Complex.re h1))
      (by simpa using congrArg Complex.im h1)
  · have key : ∀ i j u v, bridgePoint w 0 d i u = bridgePoint w 0 d j v → ¬SameParam i j u v →
        0 < Real.sin u → ∃ x, D (A.line x) (riseTime n (A.line x) (A.height x)) =
          bridgePoint w 0 d i u := fun i j u v he hne hu => by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := far_of_bridgePoint_eq hw hd.le hd' he hne hu.le
      have h6 : slotPath w 0 d 1 i u = i.val + (reach n i * Real.sin u : ℝ) * I := by
        rw [slotPath_of_sin_nonneg i hu.le, offset, side_of_le h1.le, mul_zero, Complex.ofReal_zero,
          zero_add]
      rw [h6, slotPath_of_sin_le hw hd.le hd' j h3.le (by linarith),
        ← neg_neg (reach n j * Real.sin v)] at h5
      obtain ⟨x, h7, h8, -⟩ := A.exists_label i j _ _ (mul_pos (reach_pos i) hu)
        (neg_pos.2 (mul_neg_of_pos_of_neg (reach_pos j)
          (by linarith [margin_pos (n := n)]))) h5.symm
      refine ⟨x, ?_⟩
      rw [hD, (hpt x).1, bridgePoint_of_le i (by linarith), h6, h7, h8]
    obtain ⟨i, j, u, v, rfl, he, hne'⟩ := hp
    rw [hD, hD] at he
    rcases sin_pos_or_sin_pos hw hd.le hd' he.symm hne' with h1 | h1
    · obtain ⟨x, hx⟩ := key i j u v he.symm hne' h1.1
      exact ⟨x, by rw [hx, hD]⟩
    · obtain ⟨x, hx⟩ := key j i v u he (fun h2 => hne' h2.symm) h1.2
      exact ⟨x, by rw [hx, he, hD]⟩
  · refine ⟨List.pairwise_reverse.2 ((A.pairwise_lineList k).imp_of_mem fun {x y} hx hy hxy => ?_),
      fun x => by rw [List.mem_reverse, A.mem_lineList]⟩
    rw [(A.mem_lineList k x).1 hx, (A.mem_lineList k y).1 hy]
    exact riseTime_lt (A.height_pos x).le (hpar y).1.1.le hxy
  · refine ⟨List.pairwise_reverse.2 ((A.pairwise_imageList k).imp_of_mem fun {x y} hx hy hxy => ?_),
      fun x => by rw [List.mem_reverse, A.mem_imageList]⟩
    rw [(A.mem_imageList k x).1 hx, (A.mem_imageList k y).1 hy, neg_lt_neg_iff]
    exact riseTime_lt (A.depth_pos y).le (hpar x).1.2.le hxy
  · have h1 := lt_cos_riseTime (k := A.line x) (A.height_pos x) (hpar x).1.1.le
    have h2 := lt_cos_riseTime (k := A.image x) (A.depth_pos x) (hpar x).1.2.le
    rw [← Real.cos_neg] at h2
    rw [(hN x).1, hover _ _ ⟨(hs x).1.le, (hs x).2.le⟩ (hpar x).2.1 (by linarith),
      hunder _ _ ⟨by linarith [(hr x).2], by linarith [(hr x).1]⟩ (hpar x).2.2 (by linarith),
      Real.sin_neg, mul_neg, reach_mul_sin_riseTime (A.depth_pos x).le (hpar x).1.2.le]
    have h3 : (3 * Real.pi / 2 - α (A.image x) (-A.depth x) -
        (((0 : Fin n → ℤ) (A.line x) : ℤ) * (2 * Real.pi) + Real.pi)) / Real.pi =
          1 / 2 - α (A.image x) (-A.depth x) / Real.pi := by
      rw [Pi.zero_apply, Int.cast_zero]
      field_simp
      ring
    rw [h3, (Int.ceil_eq_floor_add_one_iff_notMem _).2]
    · ring
    · rintro ⟨l, hl⟩
      refine h (A.image x) (A.line x) (-A.depth x) (by rw [A.underArc_eq]; simp) ?_
      have h4 : α (A.image x) (-A.depth x) = Real.pi / 2 - l * Real.pi := by
        rw [hl]
        field_simp
        ring
      have h5 := congrArg Complex.re ((hα (A.image x)).2.1 (-A.depth x))
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h4, Real.cos_pi_div_two_sub,
        Real.sin_int_mul_pi, mul_zero] at h5
      exact h5

end FurtherProofs.KuperbergHennings

end
