/-
Every Kirby tangle in the cube is isotopic to one that a diagram draws.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.CubePosition
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnLevels
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnRow
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStrands

/-!
# Kirby tangles in the cube are drawn by diagrams, up to isotopy

An isotopy brings the disks of a Kirby tangle into level position.  Then diagrams draw the pieces
between the disks and those round them.

## Main results

* `Kirby.CubeTangle.exists_isMoved_of_isInductive`: level position.
* `Kirby.CubeTangle.exists_isIsotopic_draws`: every Kirby tangle in the cube is isotopic to one
  that is drawn by a diagram.
-/

open Function Metric Set TangleB Manifold StatementNotions
open RibbonGraphB (discCoords)

noncomputable section

namespace Kirby

variable {a c m : ℕ} {X Y : Finset ℝ}

namespace CubeTangle

/-- A Kirby tangle to which an isotopy of the cube carries the framed tangle and the disks of `K` is
isotopic to `K`. -/
theorem exists_isIsotopic_of_isMoved {K : CubeTangle X Y} {K' : KirbyTangle a c m}
    (hv : K'.toTangleB.HasVerticalEnds)
    (h : IsMoved K.toKirbyTangle.toFramedTangleB K.disks K'.toFramedTangleB
      (range fun i => K'.disk i '' closedBall 0 1)) :
    ∃ h₁ h₂ h₃ h₄, K.IsIsotopic ⟨K', h₁, h₂, h₃, h₄, hv⟩ := by
  obtain ⟨hw, hh, Θ, hΘ, ho, hp, hd⟩ := h
  have hc : K'.carrier = Θ 1 '' K.undotted := by
    rw [← K'.image_fst_orientedCarrier, ← ho, undotted, ← TangleB.image_fst_orientedCarrier,
      image_image, image_image]
    rfl
  have hend : ∀ p ∉ openBox K.toKirbyTangle.width K.toKirbyTangle.height,
      p ∈ K'.carrier ↔ p ∈ K.toKirbyTangle.carrier := fun p hp => by
    have e := hΘ.eq_of_notMem 1 hp
    rw [hc]
    exact ⟨fun ⟨q, hq, h⟩ => (hΘ.bijective 1).1 (h.trans e.symm) ▸ hq, fun h => ⟨p, h, e⟩⟩
  refine ⟨hw.trans K.width_eq, hh.trans K.height_eq, ?_, ?_, Θ, ?_, hp, hd.symm⟩
  · rw [← K.source_eq]
    ext x
    rw [K'.mem_source_iff, K.toKirbyTangle.mem_source_iff]
    exact hend _ fun h => h.2.2.2.2.1.false
  · rw [← K.target_eq]
    ext x
    rw [K'.mem_target_iff, K.toKirbyTangle.mem_target_iff, hh]
    exact hend _ fun h => h.2.2.2.2.2.false
  · rwa [K.width_eq, K.height_eq] at hΘ

/-- **Level position.**  An isotopy of the cube carries every Kirby tangle to a framed tangle with
disks that has all inductive properties. -/
theorem exists_isMoved_of_isInductive
    {Q : ∀ {a c : ℕ}, FramedTangleB a c → Set (Set (ℝ × ℝ × ℝ)) → Prop} (hQ : IsInductive Q)
    (K : CubeTangle X Y) : ∃ (a c : ℕ) (T : FramedTangleB a c) (𝒟 : Set (Set (ℝ × ℝ × ℝ))),
      IsMoved K.toKirbyTangle.toFramedTangleB K.disks T 𝒟 ∧ Q T 𝒟 := by
  obtain ⟨a, c, m, T, H, x, r, h, hm⟩ := K.exists_isInLevels
  refine ⟨a, c, T, _, hm, ?_⟩
  obtain ⟨hv₀, hf₀⟩ := h.isVerticalAt 0 (Or.inl rfl)
  obtain ⟨hv₁, hf₁⟩ := h.isVerticalAt T.height (Or.inr (Or.inl h.height_eq))
  rw [← image_univ, ← Finset.coe_univ]
  refine hQ.of_levels Finset.univ (hasVerticalEnds_of_isVerticalAt hv₀ hv₁) hf₀ hf₁
    h.injective.injOn fun i _ => ?_
  obtain ⟨hv, hf⟩ := h.isVerticalAt (H i) (Or.inr (Or.inr ⟨i, rfl⟩))
  rw [h.height_eq, h.width_eq]
  exact ⟨h.level_mem i, hv, hf, (h.radius_mem i).1, (h.radius_mem i).2, h.abs_sub_ne i⟩

/-- **Every Kirby tangle in the cube is isotopic to one that a diagram draws.** -/
theorem exists_isIsotopic_draws (K : CubeTangle X Y) :
    ∃ (K' : CubeTangle X Y) (D : KirbyDiagram X.card Y.card),
      K.IsIsotopic K' ∧ Draws D K'.toKirbyTangle := by
  obtain ⟨_, _, _, _, hm, p, q, D, _, _, m, K', hD, hK', hmK⟩ := K.exists_isMoved_of_isInductive
    (Q := IsDrawable) ⟨isDrawable_of_hasVerticalEnds, isDrawable_row, IsDrawable.stack⟩
  obtain ⟨h₁, h₂, h₃, h₄, hK⟩ := exists_isIsotopic_of_isMoved hK' (hm.trans hmK)
  obtain rfl : p = X.card := by rw [← hD.card_source, h₃]
  obtain rfl : q = Y.card := by rw [← hD.card_target, h₄]
  exact ⟨_, D, hK, hD⟩

end CubeTangle

end Kirby

end
