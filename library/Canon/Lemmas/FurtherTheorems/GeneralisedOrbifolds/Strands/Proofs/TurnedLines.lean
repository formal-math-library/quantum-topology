/-
The lines of a special orbifold datum in the turned patterns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Bends
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.ClosedVertex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BendSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ThreeFourOpposite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ZeroOneOpposite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose

/-!
# The lines of the turned patterns

In a turned pattern two vertices of a special orbifold datum have crossed bent legs, and a line
passes between them. These vertices and the one between are a vertex with bent legs, with a weight
`ψ⁴` on the region that has gone, and a vertex.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.closedVertex_top`: the turned pattern.
* `FurtherTheorems.GeneralisedOrbifolds.closedVertex_bottom`: the turned pattern upside down.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Layers

omit [BraidedCategory C] [RightRigidCategory C]

variable {T S : C} {c₁ c₁' c₂ : T ⊗ S ⟶ T ⊗ S} {b : T ⊗ T ⟶ T ⊗ T} {l p : T ⟶ T}
  {r r' u z : S ⟶ S}

/-- Maps on the lines of an identity of three coupons and a crossing with two coupons. -/
theorem layers_top {x : S ⊗ T ⟶ T ⊗ S} {d : S ⊗ T ⟶ T ⊗ S} (hl : S ◁ l ≫ x = x ≫ l ▷ S)
    (hz : z ▷ T ≫ x = x ≫ T ◁ z) (hc : c₁ ≫ T ◁ z = T ◁ r' ≫ c₁')
    (h : 𝟙 (T ⊗ (S ⊗ T)) ⊗≫ c₁' ▷ T ⊗≫ T ◁ x ⊗≫ b ▷ S ⊗≫ T ◁ c₂ ⊗≫ 𝟙 (T ⊗ (T ⊗ S)) =
      𝟙 (T ⊗ (S ⊗ T)) ⊗≫ T ◁ d ⊗≫ b ▷ S ⊗≫ 𝟙 (T ⊗ (T ⊗ S))) :
    𝟙 (T ⊗ (S ⊗ T)) ⊗≫ (T ◁ r ≫ c₁) ▷ T ⊗≫ T ◁ x ⊗≫ (T ◁ l ≫ b ≫ p ▷ T) ▷ S ⊗≫
        T ◁ (T ◁ z ≫ c₂ ≫ T ◁ u) ⊗≫ 𝟙 (T ⊗ (T ⊗ S)) =
      𝟙 (T ⊗ (S ⊗ T)) ⊗≫ T ◁ (S ◁ l ≫ (r ≫ r') ▷ T ≫ d ≫ T ◁ u) ⊗≫ (b ≫ p ▷ T) ▷ S ⊗≫
        𝟙 (T ⊗ (T ⊗ S)) := by
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ r ≫ c₁) ▷ T ⊗≫ T ◁ (x ≫ l ▷ S) ⊗≫ ((b ≫ p ▷ T) ▷ S ≫ (T ⊗ T) ◁ z) ⊗≫
        T ◁ (c₂ ≫ T ◁ u) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ r ≫ c₁) ▷ T ⊗≫ T ◁ (S ◁ l ≫ x ≫ T ◁ z) ⊗≫ b ▷ S ⊗≫
        (p ▷ (T ⊗ S) ≫ T ◁ (c₂ ≫ T ◁ u)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← hl]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ r ▷ T ⊗≫ (c₁ ▷ T ≫ (T ⊗ S) ◁ l) ⊗≫ T ◁ (z ▷ T ≫ x) ⊗≫ b ▷ S ⊗≫
        T ◁ (c₂ ≫ T ◁ u) ⊗≫ p ▷ (T ⊗ S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hz]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (S ◁ l ≫ r ▷ T) ⊗≫ (c₁ ≫ T ◁ z) ▷ T ⊗≫ T ◁ x ⊗≫ b ▷ S ⊗≫
        T ◁ (c₂ ≫ T ◁ u) ⊗≫ p ▷ (T ⊗ S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange r l]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (S ◁ l ≫ (r ≫ r') ▷ T) ⊗≫ (𝟙 (T ⊗ (S ⊗ T)) ⊗≫ c₁' ▷ T ⊗≫ T ◁ x ⊗≫ b ▷ S ⊗≫
        T ◁ c₂ ⊗≫ 𝟙 (T ⊗ (T ⊗ S))) ⊗≫ T ◁ T ◁ u ⊗≫ p ▷ (T ⊗ S) ⊗≫ 𝟙 _ := by
      rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (S ◁ l ≫ (r ≫ r') ▷ T ≫ d) ⊗≫ (b ▷ S ≫ (T ⊗ T) ◁ u) ⊗≫ p ▷ (T ⊗ S) ⊗≫
        𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Maps on the lines of an identity of three coupons and a crossing with two, upside down. -/
theorem layers_bottom {x : T ⊗ S ⟶ S ⊗ T} {d : T ⊗ S ⟶ S ⊗ T} (hl : l ▷ S ≫ x = x ≫ S ◁ l)
    (hz : T ◁ z ≫ x = x ≫ z ▷ T) (hc : c₁ ≫ T ◁ z = T ◁ r' ≫ c₁')
    (h : 𝟙 (T ⊗ (T ⊗ S)) ⊗≫ T ◁ c₁' ⊗≫ b ▷ S ⊗≫ T ◁ x ⊗≫ c₂ ▷ T ⊗≫ 𝟙 (T ⊗ (S ⊗ T)) =
      𝟙 (T ⊗ (T ⊗ S)) ⊗≫ b ▷ S ⊗≫ T ◁ d ⊗≫ 𝟙 (T ⊗ (S ⊗ T))) :
    𝟙 (T ⊗ (T ⊗ S)) ⊗≫ T ◁ (T ◁ r ≫ c₁) ⊗≫ (p ▷ T ≫ b ≫ T ◁ l) ▷ S ⊗≫ T ◁ x ⊗≫
        (T ◁ z ≫ c₂ ≫ T ◁ u) ▷ T ⊗≫ 𝟙 (T ⊗ (S ⊗ T)) =
      𝟙 (T ⊗ (T ⊗ S)) ⊗≫ (p ▷ T ≫ b) ▷ S ⊗≫ T ◁ (T ◁ (r ≫ r') ≫ d ≫ u ▷ T ≫ S ◁ l) ⊗≫
        𝟙 (T ⊗ (S ⊗ T)) := by
  have h' : l ▷ S ≫ x ≫ z ▷ T = T ◁ z ≫ x ≫ S ◁ l := by
    rw [reassoc_of% hl, whisker_exchange, reassoc_of% hz]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ T ◁ r ⊗≫ (T ◁ c₁ ≫ p ▷ (T ⊗ S)) ⊗≫ b ▷ S ⊗≫ T ◁ (l ▷ S ≫ x ≫ z ▷ T) ⊗≫
        (c₂ ≫ T ◁ u) ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ T ◁ r ≫ p ▷ (T ⊗ S)) ⊗≫ T ◁ c₁ ⊗≫ b ▷ S ⊗≫ T ◁ (T ◁ z ≫ x) ⊗≫
        ((T ⊗ S) ◁ l ≫ (c₂ ≫ T ◁ u) ▷ T) ⊗≫ 𝟙 _ := by
      rw [h', whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (T ⊗ S) ⊗≫ T ◁ (T ◁ r ≫ c₁) ⊗≫ (b ▷ S ≫ (T ⊗ T) ◁ z) ⊗≫ T ◁ x ⊗≫
        (c₂ ≫ T ◁ u) ▷ T ⊗≫ (T ⊗ S) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (T ⊗ S) ⊗≫ T ◁ (T ◁ r ≫ c₁ ≫ T ◁ z) ⊗≫ b ▷ S ⊗≫ T ◁ x ⊗≫
        (c₂ ≫ T ◁ u) ▷ T ⊗≫ (T ⊗ S) ◁ l ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (T ⊗ S) ⊗≫ T ◁ T ◁ (r ≫ r') ⊗≫ (𝟙 (T ⊗ (T ⊗ S)) ⊗≫ T ◁ c₁' ⊗≫ b ▷ S ⊗≫
        T ◁ x ⊗≫ c₂ ▷ T ⊗≫ 𝟙 (T ⊗ (S ⊗ T))) ⊗≫ T ◁ (u ▷ T ≫ S ◁ l) ⊗≫ 𝟙 _ := by
      rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (T ⊗ S) ⊗≫ ((T ⊗ T) ◁ (r ≫ r') ≫ b ▷ S) ⊗≫ T ◁ (d ≫ u ▷ T ≫ S ◁ l) ⊗≫
        𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Layers

section Close

variable {T : C} (h : T ⟶ T) (f : T ⊗ T ⟶ T ⊗ T)

/-- A map below the bent leg of a coupon with crossed bent legs. -/
theorem crossClose_pre_snd (ov : Bool) :
    crossClose ov θ (T ◁ h ≫ f) = crossClose ov θ f ≫ T ◁ (hᘁ) := by
  cases ov
  · rw [← crossedCap_eq, ← crossedCap_eq, crossedCap_pre_snd]
  · rw [← crossedCup_eq, ← crossedCup_eq, crossedCup_pre_snd]

/-- A map above the bent leg of a coupon with crossed bent legs. -/
theorem crossClose_post_snd (ov : Bool) :
    crossClose ov θ (f ≫ T ◁ h) = T ◁ (hᘁ) ≫ crossClose ov θ f := by
  cases ov
  · rw [← crossedCap_eq, ← crossedCap_eq, crossedCap_post_snd]
  · rw [← crossedCup_eq, ← crossedCup_eq, crossedCup_post_snd]

omit [BraidedCategory C] in
/-- A map beside the second output of a coupon with its first output and second input bent. -/
theorem bentLeftTop_post_snd : bentLeftTop (f ≫ T ◁ h) = bentLeftTop f ≫ h ▷ (Tᘁ : C) := by
  simp only [bentLeftTop]
  calc
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ T) ◁ η_ T (Tᘁ : C) ⊗≫ (Tᘁ : C) ◁ f ▷ (Tᘁ : C) ⊗≫
        (((Tᘁ : C) ⊗ T) ◁ (h ▷ (Tᘁ : C)) ≫ ε_ T (Tᘁ : C) ▷ (T ⊗ (Tᘁ : C))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map beside the second input of a coupon with its first input and second output bent. -/
theorem bentLeftBottom_pre_snd :
    bentLeftBottom θ (T ◁ h ≫ f) = h ▷ (Tᘁ : C) ≫ bentLeftBottom θ f := by
  let c := TensorCat.coevaluationTwisted θ T
  simp only [bentLeftBottom]
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ (T ⊗ (Tᘁ : C)) ≫ ((Tᘁ : C) ⊗ T) ◁ (h ▷ (Tᘁ : C))) ⊗≫
        (Tᘁ : C) ◁ f ▷ (Tᘁ : C) ⊗≫ ((Tᘁ : C) ⊗ T) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      simp only [c]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [c]; monoidal

end Close

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (D : SpecialOrbifoldDatum k θ) (i : Fin 2)

/-- The turned pattern without weights, `ψ²` on its inner region. -/
theorem alpha_top :
    𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
        crossClose (decide (i = 0)) θ (D.T ◁ D.weightAt i ≫ ![D.alphaBar, D.alpha] i) ▷ D.T ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom ⊗≫
        ![D.alphaBar, D.alpha] i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ crossClose (decide (i.rev = 0)) θ (![D.alphaBar, D.alpha] i.rev) ⊗≫
        𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ D.T ◁ bentLeftTop (![D.alphaBar, D.alpha] i) ⊗≫
        ![D.alphaBar, D.alpha] i.rev ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 𝟙 _ ⊗≫ crossClose true θ (D.T ◁ D.weightAt 0 ≫ D.alphaBar) ▷ D.T ⊗≫
        D.T ◁ (β_ D.T (D.Tᘁ : C)).inv ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ crossClose false θ D.alpha ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ D.T ◁ bentLeftTop D.alphaBar ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _
    rw [← crossedCap_eq, ← crossedCup_eq, ← turnBefore_crossedCap (θ := θ) D.alpha,
      ← turnBefore_crossedCup (θ := θ) (D.T ◁ D.weightAt 0 ≫ D.alphaBar)]
    simp only [bentLeftTop]
    refine Eq.trans ?_ ((alpha_zeroOne_opposite D).trans (by monoidal))
    calc
      _ = 𝟙 _ ⊗≫ (D.T ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫
          D.T ◁ ((β_ (D.Tᘁ : C) D.T).hom ≫ D.weightAt 0 ▷ (D.Tᘁ : C)) ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
          D.alphaBar ▷ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
          D.T ◁ evaluationTwisted θ D.T ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
          D.T ◁ (β_ D.T (D.Tᘁ : C)).inv ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫
          ((D.T ⊗ D.T) ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
          (D.T ⊗ D.T) ◁ (β_ D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ⊗≫
          D.T ◁ D.alpha ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
          (D.T ⊗ D.T) ◁ evaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← BraidedCategory.braiding_naturality_right]; monoidal
  · change 𝟙 _ ⊗≫ crossClose false θ (D.T ◁ D.weightAt 1 ≫ D.alpha) ▷ D.T ⊗≫
        D.T ◁ (β_ (D.Tᘁ : C) D.T).hom ⊗≫ D.alphaBar ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ crossClose true θ D.alphaBar ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ D.T ◁ bentLeftTop D.alpha ⊗≫ D.alphaBar ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _
    rw [← crossedCap_eq, ← crossedCup_eq, ← turnAfter_crossedCup (θ := θ) D.alphaBar]
    simp only [crossedCap, bentLeftTop]
    exact Eq.trans (by monoidal) ((alpha_threeFour D).trans (by monoidal))

/-- The turned pattern upside down without weights, `ψ²` on its inner region. -/
theorem alpha_bottom :
    𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        D.T ◁ crossClose (decide (i = 0)) θ (D.T ◁ D.weightAt i ≫ ![D.alphaBar, D.alpha] i) ⊗≫
        ![D.alphaBar, D.alpha] i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).inv ⊗≫
        crossClose (decide (i.rev = 0)) θ (![D.alphaBar, D.alpha] i.rev) ▷ D.T ⊗≫
        𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) =
      𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ ![D.alphaBar, D.alpha] i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bentLeftBottom θ (![D.alphaBar, D.alpha] i.rev) ⊗≫
        𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 𝟙 _ ⊗≫ D.T ◁ crossClose true θ (D.T ◁ D.weightAt 0 ≫ D.alphaBar) ⊗≫
        D.alphaBar ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ (β_ D.T (D.Tᘁ : C)).hom ⊗≫
        crossClose false θ D.alpha ▷ D.T ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ D.alphaBar ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ bentLeftBottom θ D.alpha ⊗≫ 𝟙 _
    rw [← crossedCap_eq, ← crossedCup_eq,
      ← turnAfter_crossedCup (θ := θ) (D.T ◁ D.weightAt 0 ≫ D.alphaBar)]
    simp only [crossedCap, bentLeftBottom]
    exact Eq.trans (by monoidal) ((alpha_zeroOne D).trans (by monoidal))
  · change 𝟙 _ ⊗≫ D.T ◁ crossClose false θ (D.T ◁ D.weightAt 1 ≫ D.alpha) ⊗≫
        D.alpha ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ (β_ (D.Tᘁ : C) D.T).inv ⊗≫
        crossClose true θ D.alphaBar ▷ D.T ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ bentLeftBottom θ D.alphaBar ⊗≫ 𝟙 _
    rw [← crossedCap_eq, ← crossedCup_eq, ← turnBefore_crossedCup (θ := θ) D.alphaBar,
      ← turnBefore_crossedCap (θ := θ) (D.T ◁ D.weightAt 1 ≫ D.alpha)]
    simp only [bentLeftBottom]
    refine Eq.trans ?_ ((alpha_threeFour_opposite D).trans (by monoidal))
    calc
      _ = 𝟙 _ ⊗≫ (D.T ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ η_ D.T (D.Tᘁ : C)) ⊗≫
          (D.T ⊗ D.T) ◁ ((β_ D.T (D.Tᘁ : C)).inv ≫ D.weightAt 1 ▷ (D.Tᘁ : C)) ▷ (D.Tᘁ : C) ⊗≫
          D.T ◁ D.alpha ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
          (D.T ⊗ D.T) ◁ evaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫
          D.T ◁ (β_ (D.Tᘁ : C) D.T).inv ⊗≫ (D.T ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫
          D.T ◁ (β_ (D.Tᘁ : C) D.T).hom ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
          D.alphaBar ▷ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
          D.T ◁ evaluationTwisted θ D.T ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← BraidedCategory.braiding_inv_naturality_right]; monoidal

/-- The weights of the sheets commute. -/
theorem sheetWeight_comm (j : Fin 2) : (D.sheetWeight i).hom ≫ (D.sheetWeight j).hom =
    (D.sheetWeight j).hom ≫ (D.sheetWeight i).hom :=
  actRightBy_naturality (D.actAt_sheetWeight j i) _

/-- The weight of a turn of the line commutes with that of the left region. -/
theorem leftWeight_lineWeight : D.leftWeight.hom ≫ (lineWeight D).hom =
    (lineWeight D).hom ≫ D.leftWeight.hom := by
  rw [lineWeight_hom D 0, Iso.hom_inv_id_assoc]
  simp only [Category.assoc, ← D.leftWeight_sheetWeight]
  rw [← reassoc_of% D.leftWeight_sheetWeight, Iso.inv_hom_id_assoc]

/-- The weight of a turn of the line is that of its sheets over that of its left region. -/
theorem lineWeight_leftWeight : (lineWeight D).hom ≫ D.leftWeight.hom =
    (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom := by
  rw [← leftWeight_lineWeight, lineWeight_hom D i, Iso.hom_inv_id_assoc]

/-- The region between the incoming legs of a vertex. -/
theorem sheetWeight_alphaAt : (D.sheetWeight i).hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i =
    D.T ◁ D.leftWeight.hom ≫ ![D.alphaBar, D.alpha] i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_ac D _
  · exact alpha_edge_bd D _

/-- The region between the outgoing legs of a vertex. -/
theorem alphaAt_sheetWeight : ![D.alphaBar, D.alpha] i ≫ (D.sheetWeight i.rev).hom ▷ D.T =
    ![D.alphaBar, D.alpha] i ≫ D.T ◁ D.leftWeight.hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_bd D D.isCentralEnd_psi
  · exact alpha_edge_ac D D.isCentralEnd_psi

/-- The region of a vertex beside both second legs. -/
theorem whiskerLeft_sheetWeight_alphaAt :
    D.T ◁ (D.sheetWeight i.rev).hom ≫ ![D.alphaBar, D.alpha] i =
      ![D.alphaBar, D.alpha] i ≫ D.T ◁ (D.sheetWeight i).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_bc D _
  · exact alpha_edge_bc D _

/-- The region of a vertex beside its second incoming and its first outgoing leg. -/
theorem whiskerLeft_sheetWeight_alphaAt' :
    D.T ◁ (D.sheetWeight i).hom ≫ ![D.alphaBar, D.alpha] i =
      ![D.alphaBar, D.alpha] i ≫ (D.sheetWeight i).hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_ab D _
  · exact alpha_edge_cd D _

/-- The region of a vertex beside its first incoming and its second outgoing leg. -/
theorem sheetWeight_alphaAt' : (D.sheetWeight i.rev).hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i =
    ![D.alphaBar, D.alpha] i ≫ D.T ◁ (D.sheetWeight i.rev).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_cd D _
  · exact alpha_edge_ab D _

/-- The region of a vertex left of its first legs. -/
theorem leftWeight_alphaAt : D.leftWeight.hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i =
    ![D.alphaBar, D.alpha] i ≫ D.leftWeight.hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact alphaBar_edge_ad D _
  · exact alpha_edge_ad D _

/-- The weighted vertices. -/
theorem vertexAt_eq : vertexAt D i = (D.sheetWeight i).hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i ≫
    (D.sheetWeight i.rev).hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

/-- A vertex between two turns of its second legs. -/
theorem lineWeight_vertexAt :
    D.T ◁ (lineWeight D).hom ≫ vertexAt D i ≫ D.T ◁ (lineWeight D).hom =
      D.T ◁ ((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom) ≫ ![D.alphaBar, D.alpha] i ≫
        D.T ◁ ((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom) := by
  rw [vertexAt_eq, ← lineWeight_leftWeight]
  have h1 := sheetWeight_alphaAt D i
  have h2 := alphaAt_sheetWeight D i
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← MonoidalCategory.whiskerLeft_comp, leftWeight_lineWeight,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- A vertex with its first output and its second input bent. -/
theorem bendTop_vertexAt : bendTop (lineCap D) (lineCup D) (vertexAt D i) =
    bentLeftTop (D.T ◁ (D.sheetWeight i.rev).hom ≫ ![D.alphaBar, D.alpha] i ≫
      D.leftWeight.hom ▷ D.T) := by
  have h1 := sheetWeight_alphaAt D i
  have h2 := whiskerLeft_sheetWeight_alphaAt' D i
  have h3 : (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom ≫ (lineWeight D).inv =
      D.leftWeight.hom := by
    rw [← reassoc_of% lineWeight_leftWeight D i, ← reassoc_of% leftWeight_lineWeight D]
    simp
  have h : D.T ◁ (lineWeight D).hom ≫ vertexAt D i ≫ (lineWeight D).inv ▷ D.T =
      D.T ◁ (D.sheetWeight i.rev).hom ≫ ![D.alphaBar, D.alpha] i ≫ D.leftWeight.hom ▷ D.T := by
    rw [vertexAt_eq]
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, lineWeight_leftWeight D i,
      sheetWeight_comm, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2,
      ← comp_whiskerRight, ← comp_whiskerRight, h3]
  rw [← h, bendTop, bentLeftTop, lineCap, lineCup]
  monoidal

/-- A vertex with its first input and its second output bent. -/
theorem bendBottom_vertexAt : bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i) =
    bentLeftBottom θ (D.leftWeight.hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i ≫
      D.T ◁ (D.sheetWeight i).hom) := by
  have h1 := alphaAt_sheetWeight D i
  have h2 := sheetWeight_alphaAt' D i
  have h3 : (lineWeight D).inv ≫ (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom =
      D.leftWeight.hom := by
    rw [← lineWeight_leftWeight D i, Iso.inv_hom_id_assoc]
  have h : (lineWeight D).inv ▷ D.T ≫ vertexAt D i ≫ D.T ◁ (lineWeight D).hom =
      D.leftWeight.hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i ≫ D.T ◁ (D.sheetWeight i).hom := by
    rw [vertexAt_eq]
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp, leftWeight_lineWeight,
      lineWeight_leftWeight D i, sheetWeight_comm, MonoidalCategory.whiskerLeft_comp,
      ← reassoc_of% h2, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h3]
  rw [← h, bendBottom, bentLeftBottom, lineCapRight, lineCupRight]
  monoidal

/-- A closed vertex, the weights on its bent legs. -/
theorem closedVertex_eq_weights : closedVertex D i =
    D.T ◁ (((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom)ᘁ) ≫
      crossClose (decide (i = 0)) θ (![D.alphaBar, D.alpha] i) ≫
        D.T ◁ (((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom)ᘁ) := by
  rw [closedVertex_eq_crossClose, lineWeight_vertexAt, ← Category.assoc, crossClose_post_snd,
    crossClose_pre_snd]

/-- The weight `ψ²` of a sheet. -/
theorem weightAt_eq : D.weightAt i = (D.sheetWeight i).hom ≫ (D.sheetWeight i).hom := rfl

/-- The weight `ψ²` of the region beside both second legs of a vertex. -/
theorem alphaAt_weightAt : ![D.alphaBar, D.alpha] i ≫ D.T ◁ D.weightAt i =
    D.T ◁ D.weightAt i.rev ≫ ![D.alphaBar, D.alpha] i := by
  have h := whiskerLeft_sheetWeight_alphaAt D i
  rw [weightAt_eq, weightAt_eq, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% h, ← h,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The weights of a closed vertex beside a second one. -/
theorem alphaAt_closed : D.T ◁ (((D.sheetWeight i.rev).hom ≫ (D.sheetWeight i).hom) ≫
      (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom) ≫ ![D.alphaBar, D.alpha] i =
    (D.T ◁ D.weightAt i ≫ ![D.alphaBar, D.alpha] i) ≫ D.T ◁ D.weightAt i := by
  have h := sheetWeight_comm D i i.rev
  rw [Category.assoc (D.T ◁ D.weightAt i), alphaAt_weightAt,
    ← MonoidalCategory.whiskerLeft_comp_assoc, weightAt_eq, weightAt_eq, ← h]
  simp only [Category.assoc]
  rw [← reassoc_of% h]

/-- The weights of a vertex between two turned vertices. -/
theorem alphaAt_top : D.leftWeight.hom ▷ D.T ≫
      D.T ◁ ((D.sheetWeight i.rev).hom ≫ (D.sheetWeight i).hom) ≫ ![D.alphaBar, D.alpha] i ≫
        (D.weightAt i ≫ (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom) ▷ D.T =
    D.T ◁ (D.sheetWeight i.rev).hom ≫ ![D.alphaBar, D.alpha] i ≫ D.leftWeight.hom ▷ D.T ≫
      (D.weightAt i ≫ D.weightAt i) ▷ D.T ≫ D.T ◁ D.leftWeight.hom := by
  have h1 := leftWeight_alphaAt D i
  have h2 := whiskerLeft_sheetWeight_alphaAt' D i
  have h3 := alphaAt_sheetWeight D i
  have h4 : D.leftWeight.hom ≫ (D.sheetWeight i).hom ≫ D.weightAt i ≫ (D.sheetWeight i).hom ≫
      (D.sheetWeight i.rev).hom =
        (D.sheetWeight i.rev).hom ≫ D.leftWeight.hom ≫ D.weightAt i ≫ D.weightAt i := by
    change _ ≫ _ ≫ ((D.sheetWeight i).hom ≫ (D.sheetWeight i).hom) ≫ _ = _ ≫ _ ≫
      ((D.sheetWeight i).hom ≫ (D.sheetWeight i).hom) ≫ (D.sheetWeight i).hom ≫
        (D.sheetWeight i).hom
    have h := sheetWeight_comm D i i.rev
    rw [← reassoc_of% D.leftWeight_sheetWeight i.rev]
    simp only [Category.assoc, h]
    rw [reassoc_of% h, reassoc_of% h, reassoc_of% h]
  rw [← whisker_exchange, ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← reassoc_of% h3,
    reassoc_of% h1, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2]
  simp only [← comp_whiskerRight]
  rw [← reassoc_of% D.leftWeight_sheetWeight i, h4]

/-- **The lines of the turned pattern.** -/
theorem closedVertex_top :
    𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ closedVertex D i ▷ D.T ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ closedVertex D i.rev ⊗≫
        𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ D.T ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ D.T ⊗≫
        D.T ◁ bendTop (lineCap D) (lineCup D) (vertexAt D i) ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) := by
  have e := closedVertex_eq_weights D i.rev
  have e3 := vertexAt_eq D i.rev
  have e4 := sheetWeight_alphaAt D i.rev
  rw [Fin.rev_rev] at e e3
  rw [closedVertex_eq_weights D i, e, e3, reassoc_of% e4]
  refine (layers_top (r' := (D.weightAt i)ᘁ) ?_ ?_ ?_ (alpha_top D i)).trans ?_
  · exact crossLeftwards_naturality _ _ _
  · exact crossLeftwards_natural_snd _ _ _
  · rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate,
      ← crossClose_pre_snd, ← crossClose_post_snd, alphaAt_closed]
  · have h : (D.Tᘁ : C) ◁ D.leftWeight.hom ≫
        ((((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom)ᘁ) ≫ ((D.weightAt i)ᘁ)) ▷ D.T ≫
          bentLeftTop (![D.alphaBar, D.alpha] i) ≫
            D.T ◁ (((D.sheetWeight i.rev).hom ≫ (D.sheetWeight i).hom)ᘁ) =
        ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ D.T ≫ bendTop (lineCap D) (lineCup D) (vertexAt D i) ≫
          D.leftWeight.hom ▷ (D.Tᘁ : C) := by
      rw [bendTop_vertexAt, ← comp_rightAdjointMate, ← bentLeftTop_pre_snd, ← bentLeftTop_post_fst,
        ← bentLeftTop_pre_fst, ← bentLeftTop_post_snd, ← bentLeftTop_post_fst]
      refine congrArg bentLeftTop (Eq.trans ?_ ((alphaAt_top D i).trans ?_))
      · simp only [Category.assoc]
      · simp only [Category.assoc, whisker_exchange]
    rw [h]
    monoidal

/-- The weights of a vertex below a turned one. -/
theorem alphaAt_bottom : ((D.sheetWeight i.rev).hom ≫ (D.sheetWeight i).hom) ▷ D.T ≫
      ![D.alphaBar, D.alpha] i.rev ≫ D.leftWeight.hom ▷ D.T ≫
        D.T ◁ (D.weightAt i ≫ (D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom) =
    D.T ◁ D.leftWeight.hom ≫ D.leftWeight.hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i.rev ≫
      D.T ◁ (D.sheetWeight i.rev).hom ≫ D.T ◁ (D.weightAt i ≫ D.weightAt i) := by
  have h1 := leftWeight_alphaAt D i.rev
  have h2 := sheetWeight_alphaAt' D i.rev
  have h3 := sheetWeight_alphaAt D i.rev
  have h4 : (D.sheetWeight i).hom ≫ D.weightAt i ≫ (D.sheetWeight i).hom ≫
      (D.sheetWeight i.rev).hom = (D.sheetWeight i.rev).hom ≫ D.weightAt i ≫ D.weightAt i := by
    have h := sheetWeight_comm D i i.rev
    simp only [weightAt_eq, Category.assoc, h]
    rw [reassoc_of% h, reassoc_of% h, reassoc_of% h]
  rw [Fin.rev_rev] at h2
  rw [comp_whiskerRight_assoc, reassoc_of% h2, reassoc_of% h3, whisker_exchange_assoc,
    ← reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp, h4, MonoidalCategory.whiskerLeft_comp]

/-- **The lines of the turned pattern upside down.** -/
theorem closedVertex_bottom :
    𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ D.T ◁ closedVertex D i ⊗≫ vertexAt D i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).inv ⊗≫
        closedVertex D i.rev ▷ D.T ⊗≫ 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) =
      𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ D.T ◁ D.T ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) ⊗≫
        vertexAt D i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i.rev) ⊗≫
        𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) := by
  have e := closedVertex_eq_weights D i.rev
  rw [Fin.rev_rev] at e
  rw [closedVertex_eq_weights D i, e, vertexAt_eq D i, alphaAt_sheetWeight]
  refine (layers_bottom (r' := (D.weightAt i)ᘁ) ?_ ?_ ?_ (alpha_bottom D i)).trans ?_
  · rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, crossLeftwards_naturality]
  · exact crossLeftwards_inv_natural_snd _ _ _
  · rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate,
      ← crossClose_pre_snd, ← crossClose_post_snd, alphaAt_closed]
  · have h : D.T ◁ ((((D.sheetWeight i).hom ≫ (D.sheetWeight i.rev).hom)ᘁ) ≫
        ((D.weightAt i)ᘁ)) ≫ bentLeftBottom θ (![D.alphaBar, D.alpha] i.rev) ≫
          (((D.sheetWeight i.rev).hom ≫ (D.sheetWeight i).hom)ᘁ) ▷ D.T ≫
            (D.Tᘁ : C) ◁ D.leftWeight.hom =
        D.T ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) ≫ D.leftWeight.hom ▷ (D.Tᘁ : C) ≫
          bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i.rev) := by
      rw [bendBottom_vertexAt, ← comp_rightAdjointMate, ← bentLeftBottom_pre_snd,
        ← bentLeftBottom_post_snd, ← reassoc_of% bentLeftBottom_pre_fst, ← bentLeftBottom_post_fst,
        ← bentLeftBottom_post_snd]
      refine congrArg (bentLeftBottom θ) (Eq.trans ?_ ((alphaAt_bottom D i).trans ?_))
      · simp only [Category.assoc]
      · simp only [Category.assoc]
    rw [h]
    calc
      _ = 𝟙 _ ⊗≫ (((D.sheetWeight i).hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i) ▷ (D.Tᘁ : C) ≫
          (D.T ⊗ D.T) ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ)) ⊗≫ D.T ◁ (D.leftWeight.hom ▷ (D.Tᘁ : C) ≫
            bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i.rev)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

end FurtherTheorems.GeneralisedOrbifolds

end
