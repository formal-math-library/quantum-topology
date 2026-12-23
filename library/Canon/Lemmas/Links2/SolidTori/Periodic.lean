/-
Open solid tori parametrised by an angle and a point of the unit disc.
-/
import Canon.Published2.SolidTori.OpenFamily
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Open solid tori in periodic coordinates

Solid tori around the components of a link are often given by maps `κ i : ℝ × ℂ → M` that have the
period `2π` in the first coordinate, an angle, and are used for points of the open unit disc in the
second one.  They are the same as open solid tori `S¹ × ℂ → M`.
-/

namespace Published2.SolidTori

open Metric Topology

variable {M ι : Type*} [TopologicalSpace M]

/-- Disjoint open solid tori, given by maps of `ℝ × D` with the open unit disc `D` that have the
period `2π` in the first coordinate, give disjoint open solid tori `S¹ × ℂ → M`. -/
theorem isOpenFamily_of_periodic {κ : ι → ℝ × ℂ → M}
    (hc : ∀ i, ContinuousOn (κ i) (Set.univ ×ˢ ball 0 1))
    (ho : ∀ i (W : Set (ℝ × ℂ)), IsOpen W → W ⊆ Set.univ ×ˢ ball 0 1 → IsOpen (κ i '' W))
    (hinj : ∀ i j, ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) 1, ∀ q ∈ Set.univ ×ˢ ball (0 : ℂ) 1,
      κ i p = κ j q ↔ i = j ∧ p.2 = q.2 ∧ Circle.exp p.1 = Circle.exp q.1) :
    IsOpenFamily fun i (p : Circle × ℂ) => κ i (Complex.arg p.1, Homeomorph.unitBall p.2) := by
  have hm : ∀ t (v : ℂ), (t, (Homeomorph.unitBall v : ℂ)) ∈ (Set.univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
    fun t v => ⟨trivial, (Homeomorph.unitBall v).2⟩
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.prodMap .id
  have hb : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) fun v : ℂ => (Homeomorph.unitBall v : ℂ)) :=
    .prodMap .id (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 : (fun p : Circle × ℂ => κ i (Complex.arg p.1, Homeomorph.unitBall p.2)) ∘
        Prod.map Circle.exp (id : ℂ → ℂ) = fun q => κ i (q.1, Homeomorph.unitBall q.2) :=
      funext fun q => (hinj i i _ (hm _ _) _ (hm _ _)).2 ⟨rfl, rfl, Circle.exp_arg _⟩
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · rw [← hq.continuous_comp_iff, h1]
      exact (hc i).comp_continuous (by fun_prop) fun q => hm _ _
    · rintro ⟨z, v⟩ ⟨w, u⟩ h
      obtain ⟨-, h2, h3⟩ := (hinj i i _ (hm _ _) _ (hm _ _)).1 h
      simp only [Circle.exp_arg] at h3
      exact Prod.ext h3 (Homeomorph.unitBall.injective (Subtype.ext h2))
    · refine .of_comp hq.continuous hq.surjective ?_
      rw [h1]
      intro U hU
      have h2 : (fun q : ℝ × ℂ => κ i (q.1, Homeomorph.unitBall q.2)) '' U =
          κ i '' (Prod.map id (fun v : ℂ => (Homeomorph.unitBall v : ℂ)) '' U) := by
        rw [← Set.image_comp]
        rfl
      rw [h2]
      refine ho i _ (hb.isOpenMap U hU) ?_
      rintro _ ⟨q, -, rfl⟩
      exact hm _ _
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij ((hinj j i _ (hm _ _) _ (hm _ _)).1 hq).1.symm

end Published2.SolidTori
