/-
The generators of an analytic bordered diagram read on a code of the diagram.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.GeneratorCount.DiagramGenerators

/-!
# Generators and codes

A code read off an analytic bordered diagram of genus one boundary, with the circles and arcs
numbered in any way, has as generators exactly the generators of the diagram, and a generator
occupies the arc of a loop when one of its crossings lies on that loop.

## Main results

* `FloerTheory.BorderedUniqueness.exists_generatorEquiv`: the bijection.
-/

open Set BorderedFloer BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram W} {m g : ℕ}
  {a : Fin g → Circle → H.Surface} {b : Fin (g + 1) → Circle → H.Surface}
  {l : Fin 2 → Circle → H.Surface} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → H.Surface} {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
  {w : H.Surface} (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
  {α : Fin g ≃ Fin H.alphaCount} {β : Fin (g + 1) ≃ Fin (1 + H.alphaCount)}
  {π : Fin 2 ≃ Fin (2 * 1)} (ha : ∀ i, range (a i) = range (H.alpha (α i)))
  (hb : ∀ j, range (b j) = range (H.beta (β j))) (hl : ∀ s, range (l s) = range (H.arc (π s)))

include ha hl in
/-- The curves of the code make up the α-curves. -/
theorem alphaSet_eq : (⋃ i, range (a i)) ∪ ⋃ s, range (l s) = H.alphaSet := by
  simp only [ha, hl]
  rw [α.surjective.iUnion_comp fun i => range (H.alpha i),
    π.surjective.iUnion_comp fun i => range (H.arc i), AnalyticBorderedDiagram.alphaSet,
    union_assoc {H.puncture}, singleton_union]
  exact (insert_eq_of_mem (mem_union_right _
    ((mem_iUnion (s := fun i => range (H.arc i))).2 ⟨0, 1, (H.arc_spec.1 0).2.1⟩))).symm

include hb in
/-- The β-circles of the code make up the β-circles. -/
theorem betaSet_eq : ⋃ j, range (b j) = H.betaSet := by
  simp only [hb]
  exact β.surjective.iUnion_comp fun j => range (H.beta j)

include h hl in
/-- The extra point is the puncture. -/
theorem pt_eq_puncture : pt p₀ = H.puncture := by
  obtain ⟨-, h0, hax⟩ := h.2.2.1 p₀
  obtain ⟨hax₀, hax₁, -⟩ := hax 0 (Metric.mem_ball_self one_pos)
  rw [if_pos rfl, h0] at hax₀ hax₁
  have h₀ : pt p₀ ∈ range (H.arc (π 0)) := hl 0 ▸ hax₀.2 Complex.zero_im
  have h₁ : pt p₀ ∈ range (H.arc (π 1)) := hl 1 ▸ hax₁.2 Complex.zero_re
  exact (Set.ext_iff.1 (H.arc_spec.2 _ _ (π.injective.ne Fin.zero_ne_one)) (pt p₀)).1 ⟨h₀, h₁⟩

include h ha hb hl in
/-- **The generators of the diagram are those of the code.** -/
theorem exists_generatorEquiv :
    ∃ φ : BorderedGenerators p₀ low up ≃ H.Generator,
      (∀ x, (φ x).1 = pt '' x.1) ∧
        ∀ x s, π s ∈ H.occupied (φ x) ↔ ∃ p ∈ x.1, low p = Sum.inr s := by
  classical
  have hA := alphaSet_eq ha hl
  have hB := betaSet_eq hb
  have hp₀ := pt_eq_puncture h hl
  have hinj := h.1.1
  obtain ⟨hcirc, hrange⟩ := h.2.1, h.1.2.2.2
  have hcross : ∀ y, y ∈ (H.alphaSet \ {H.puncture}) ∩ H.betaSet ↔ ∃ p ≠ p₀, pt p = y := by
    intro y
    constructor
    · rintro ⟨⟨hyA, hy⟩, hyB⟩
      obtain ⟨p, rfl⟩ := (hrange y).2 (Or.inr ⟨hA.symm ▸ hyA, hB.symm ▸ hyB⟩)
      exact ⟨p, fun e => hy (e ▸ hp₀), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hne : pt p ≠ H.puncture := fun e => hp (hinj (e.trans hp₀.symm))
      rcases (hrange _).1 ⟨p, rfl⟩ with e | ⟨h₁, h₂⟩
      · exact absurd (hinj (e.trans h.1.2.1.symm)) hp
      · exact ⟨⟨hA ▸ h₁, hne⟩, hB ▸ h₂⟩
  have hup : ∀ p ≠ p₀, ∀ j, pt p ∈ range (H.beta (β j)) ↔ up p = j := by
    intro p hp j
    obtain ⟨u, hu⟩ := (hcirc p hp).2
    have hmem : pt p ∈ range (H.beta (β (up p))) := hb _ ▸ ⟨u, hu⟩
    refine ⟨fun hj => ?_, fun e => e ▸ hmem⟩
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 (β.injective.ne hne)) hmem hj
  have hlow : ∀ p ≠ p₀, (∀ i, pt p ∈ range (H.alpha (α i)) ↔ low p = Sum.inl i) ∧
      ∀ s, pt p ∈ range (H.arc (π s)) ↔ low p = Sum.inr s := by
    intro p hp
    obtain ⟨u, hu⟩ := (hcirc p hp).1
    have hne : pt p ≠ H.puncture := fun e => hp (hinj (e.trans hp₀.symm))
    cases hc : low p with
    | inl i₀ =>
      rw [hc] at hu
      have hmem : pt p ∈ range (H.alpha (α i₀)) := ha _ ▸ ⟨u, hu⟩
      refine ⟨fun i => ⟨fun hi => ?_, fun e => Sum.inl.inj e ▸ hmem⟩,
        fun s => ⟨fun hs => absurd hmem (disjoint_left.1 ((H.arc_spec.1 _).2.2.2 _) hs), by simp⟩⟩
      by_contra hne'
      exact disjoint_left.1 (H.circle_spec.2.2.2 (α.injective.ne fun e => hne' (congrArg _ e.symm)))
        hi hmem
    | inr s₀ =>
      rw [hc] at hu
      have hmem : pt p ∈ range (H.arc (π s₀)) := hl _ ▸ ⟨u, hu⟩
      refine ⟨fun i => ⟨fun hi => absurd hi (disjoint_left.1 ((H.arc_spec.1 _).2.2.2 _) hmem),
        by simp⟩, fun s => ⟨fun hs => ?_, fun e => Sum.inr.inj e ▸ hmem⟩⟩
      by_contra hne'
      exact hne ((Set.ext_iff.1 (H.arc_spec.2 _ _
        (π.injective.ne fun e => hne' (congrArg _ e))) (pt p)).1 ⟨hmem, hs⟩)
  exact GeneratorCount.exists_generatorEquiv_of_points hinj hp₀ hcross hup hlow

end FloerTheory.BorderedUniqueness

end
