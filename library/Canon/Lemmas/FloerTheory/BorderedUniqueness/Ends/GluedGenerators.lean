/-
The generators of a glued diagram read on a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains

/-!
# Joined generators as glued pairs

When a code with the crossings of two pieces joined is read off the glued diagram, a joined
generator is the glued generator made of the points of its two parts.

## Main results

* `FloerTheory.BorderedUniqueness.isGluedPair_of_joinGenerator`: the statement.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {hd : 0 < L.genus + H.genus} {m₁ m₂ n : ℕ} {p₁ : Fin m₁}
  {p₂ : Fin m₂} {eg : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {σ : Fin n × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart}
  {pt₁ : Fin m₁ → L.Surface} {pt₂ : Fin m₂ → H.Surface}
  (hl : ∀ p j, (σ (eg (Sum.inl p), j)).1.1 = left L H (pt₁ p.1))
  (hr : ∀ q j, (σ (eg (Sum.inr q), j)).1.1 = right L H (pt₂ q.1))

include hl hr in
/-- **Joined generators are glued pairs.** -/
theorem isGluedPair_of_joinGenerator {circ : Fin n × Bool → Fin (gluedDiagram L H hd).d}
    {e : {x : Finset (Fin n) // IsGenerator circ x} ≃ (gluedBased L H).Generator}
    (he : ∀ x d, (Cells.cellPair (gluedDiagram L H hd)).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {x₁ : Finset (Fin m₁)} {x₂ : Finset (Fin m₂)} (hx₁ : p₁ ∉ x₁) (hx₂ : p₂ ∉ x₂)
    {z : {x : Finset (Fin n) // IsGenerator circ x}} (hz : z.1 = joinGenerator eg x₁ x₂)
    {y₁ : L.Generator} {y₂ : H.Generator} (h₁ : y₁.1 = pt₁ '' x₁) (h₂ : y₂.1 = pt₂ '' x₂) :
    IsGluedPair L H (e z) y₁ y₂ := by
  intro t ht
  obtain ⟨u, hu, hut⟩ := (e z).2.1
  obtain ⟨v, hv, hvt⟩ := (e z).2.2
  have hmem : ∀ {u : Fin (gluedBased L H).d → (gluedBased L H).Surface},
      SymmetricProductSpace.mk u = (e z).1 → ∀ y, y ∈ range u ↔
        y ∈ SymmetricProductSpace.points (e z).1 := fun {u} hu y => by
    refine Iff.trans ?_ (Iff.of_eq (congrArg (fun A => y ∈ SymmetricProductSpace.points A) hu))
    exact (mem_range.trans SymmetricProductSpace.mem_points_mk.symm)
  have hpts : ∀ d, (σ d).1.1 ∈ range t ↔ d.1 ∈ z.1 := fun d => by
    rw [← he z d]
    exact hmem ht _
  ext y
  constructor
  · intro hy
    have hy' := (hmem ht y).1 hy
    obtain ⟨i, rfl⟩ := (hmem hut y).2 hy'
    obtain ⟨j, hj⟩ := (hmem hvt (u i)).2 hy'
    have hcr : u i ∈ (Cells.cellPair (gluedDiagram L H hd)).crossings :=
      ⟨mem_iUnion.2 ⟨i, hu i⟩, hj ▸ mem_iUnion.2 ⟨j, hv j⟩⟩
    obtain ⟨⟨r, k⟩, hd'⟩ := σ.surjective (⟨_, hcr⟩, 0)
    have hrz := (hpts (r, k)).1 (by rw [hd']; exact hy)
    have hval : u i = (σ (r, k)).1.1 := by rw [hd']
    rw [hval]
    obtain ⟨r, rfl⟩ := eg.surjective r
    rw [hz] at hrz
    rcases r with p | q
    · exact Or.inl ⟨_, h₁ ▸ ⟨_, (mem_joinGenerator_left p).1 hrz, rfl⟩, (hl p k).symm⟩
    · exact Or.inr ⟨_, h₂ ▸ ⟨_, (mem_joinGenerator_right q).1 hrz, rfl⟩, (hr q k).symm⟩
  · rw [h₁, h₂]
    rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · rw [← hl ⟨p, fun e => hx₁ (e ▸ hp)⟩ 0]
      exact (hpts (_, 0)).2 (hz ▸ (mem_joinGenerator_left _).2 hp)
    · rw [← hr ⟨q, fun e => hx₂ (e ▸ hq)⟩ 0]
      exact (hpts (_, 0)).2 (hz ▸ (mem_joinGenerator_right _).2 hq)

end FloerTheory.BorderedUniqueness

end
