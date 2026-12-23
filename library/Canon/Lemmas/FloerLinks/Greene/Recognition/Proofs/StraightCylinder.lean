/-
A cylinder over a band, with a two-handle along the band.
-/
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.BandCylinder
import Canon.Lemmas.FloerLinks.Greene.Recognition.HandleBall

/-!
# A two-handle on a cylinder over a band

The handle along the band turns a cylinder over it with one pair of discs glued into a ball with
these two discs glued.

## Main results

* `FloerLinks.Greene.exists_ball_of_isBandCylinder`: the ball with two discs glued.
-/

open Set Metric Topology FloerAnalysis.TwoHandleLink
open scoped Real

namespace FloerLinks.Greene

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The closed unit disc. -/
private abbrev D : Set ℂ := closedBall (0 : ℂ) 1

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M] [T2Space M] {H : Set Y}
  {a : ℝ → ℝ → Y} {g : H → M} {d : D × Icc (-1 : ℝ) 1 → M} {c : Unit → Set Y}
  {Γ : BandRect × unitInterval → Y}
  {q : Unit × Bool → closedBall (0 : E2) 1 → BandRect × unitInterval}

/-- **A two-handle on a cylinder over its band is a ball with two discs glued.** -/
theorem exists_ball_of_isBandCylinder (haper : ∀ x, Function.Periodic (a · x) (2 * π))
    (hP : IsHandleAttached H a g d) (hΓ : IsBandCylinder H (frontier H) a c Γ q) :
    ∃ (Φ : E3 → M) (δ : Bool → D → E3), ContinuousOn Φ (closedBall 0 1) ∧
      (∀ b, IsEmbedding (δ b)) ∧ (∀ b z, δ b z ∈ sphere (0 : E3) 1) ∧
      Disjoint (range (δ true)) (range (δ false)) ∧
      (∀ z, Φ (δ true z) = Φ (δ false z)) ∧
      (∀ x ∈ closedBall (0 : E3) 1, ∀ y ∈ closedBall (0 : E3) 1,
        Φ x = Φ y → x = y ∨ ∃ b z, x = δ b z ∧ y = δ (!b) z) ∧
      Φ '' closedBall 0 1 = range g ∪ range d ∧
      Φ '' (sphere 0 1 \ ⋃ b, δ b '' {z | ‖(z : ℂ)‖ < 1}) = handleBoundary H a g d := by
  let L : D ≃ₜ closedBall (0 : E2) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  have hL : ∀ z, ‖(L z : E2)‖ = ‖(z : ℂ)‖ := fun z =>
    Complex.orthonormalBasisOneI.repr.norm_map z
  refine exists_ball_of_cylinder haper hP hΓ.continuous_map hΓ.range_eq hΓ.apply_bottom
    hΓ.apply_wall (q := fun b z => q ((), b) (L z)) (fun b => (((hΓ.continuous_disc _).comp
      L.continuous).isClosedEmbedding fun z z' h =>
        L.injective (hΓ.disc_injective h).2).isEmbedding)
    ?_ (fun b z => hΓ.disc_off _ _) (fun b z => hΓ.disc_mem _ _) (fun z => hΓ.apply_disc _ _)
    (fun p p' h => ?_) fun p => ?_
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    exact absurd (congrArg Prod.snd (hΓ.disc_injective h).1) Bool.false_ne_true
  · refine (hΓ.eq_or_of_apply_eq h).imp_right (Or.imp_left ?_)
    rintro ⟨⟨⟩, b, z, rfl, rfl⟩
    obtain ⟨w, rfl⟩ := L.surjective z
    exact ⟨b, w, rfl, rfl⟩
  · refine hΓ.mem_iff.trans (and_congr_right' ⟨fun h b z hz => h _ _ ((hL z).trans_lt hz), ?_⟩)
    rintro h ⟨⟨⟩, b⟩ z hz
    obtain ⟨w, rfl⟩ := L.surjective z
    exact h b w ((hL w).symm.trans_lt hz)

end FloerLinks.Greene
