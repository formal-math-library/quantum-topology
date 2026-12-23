/-
Surgery on the circles of a tangle whose bottom arcs have been slid about near the floor.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidDig
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidTangle

/-!
# Surgery after a slide

The circles lie above the floor, so straightening the cube keeps them.  Hence surgery on them turns
the slid arcs into the slid tangle.
-/

open Set FiniteTypeFoundations
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' k : ℕ} {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}
  {S : FramedTangleB (g + f') k} {K : ArcIndex g f' → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}
  {ζ : ℝ} {μ : C(ℝ, I)} {B : BottomTopTangle g f'}

/-- **Surgery after a slide** gives the slid tangle. -/
theorem SlidesFeet.isFilledBy (h : SlidesFeet Φ d e) (hT : AreTubesOf S K J)
    (hζ : HasStraightFloor K J ζ) (h0 : μ (-1) = 0) (h1 : μ 1 = 1)
    (hμ : ∀ z, ζ - 1 ≤ z → μ z = 1) (hF : IsFilledBy K J B) :
    IsFilledBy (slidTube d μ e K) J (h.slidTangle h0 h1 B) := by
  obtain ⟨F, ν, hi, hν, hc, hm, hp, ha, ht⟩ := hF
  -- straightening keeps the points of the open tubes of the circles
  have hJ : ∀ (q : standardCube) (j : Fin k) (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 →
      ((q : Space) = J j (t, w) ∨ (h.straighten μ q : Space) = J j (t, w)) →
        h.straighten μ q = q := fun q j t w hw hq => by
    have hz := hζ.circle j t w hw
    refine h.straighten_of_eq_one μ (hμ _ ?_)
    rcases hq with hq | hq
    · rwa [hq]
    · rwa [← h.straighten_two μ, hq]
  have hext : ∀ q : standardCube, (h.straighten μ q : Space) ∈ cubeExterior J ↔
      (q : Space) ∈ cubeExterior J := fun q => by
    refine ⟨fun hq => ⟨q.2, fun hJq => hq.2 ?_⟩, fun hq => ⟨Subtype.prop _, fun hJq => hq.2 ?_⟩⟩ <;>
      obtain ⟨j, ⟨t, w⟩, hw, e1⟩ := mem_iUnion.1 hJq
    · rw [hJ q j t w ((le_of_lt hw).trans one_le_two) (Or.inl e1.symm)]
      exact hJq
    · rw [hJ q j t w ((le_of_lt hw).trans one_le_two) (Or.inr e1.symm)] at hJq
      exact hJq
  let E : C(cubeExterior J, cubeExterior J) :=
    ⟨fun q => ⟨h.straighten μ ⟨q, q.2.1⟩, (hext _).2 q.2⟩, by fun_prop⟩
  have hEi : Function.Injective E := fun q q' hq => by
    have e1 : (h.straighten μ ⟨q, q.2.1⟩ : Space) = h.straighten μ ⟨q', q'.2.1⟩ :=
      congrArg (fun r : cubeExterior J => (r : Space)) hq
    exact Subtype.ext (congrArg (fun r : standardCube => (r : Space))
      ((h.straighten μ).injective (Subtype.ext e1)))
  have hEs : Function.Surjective E := fun q => by
    let r := (h.straighten μ).symm ⟨q, q.2.1⟩
    have hr : h.straighten μ r = ⟨q, q.2.1⟩ := (h.straighten μ).apply_symm_apply _
    exact ⟨⟨r, (hext r).1 (by rw [hr]; exact q.2)⟩,
      Subtype.ext (congrArg (fun r : standardCube => (r : Space)) hr)⟩
  refine ⟨F.comp E, ν, hi.comp hEi, hν, ?_, fun q j p => hm (E q) j p, fun q q' hq => ?_,
    fun q a p hq => ?_, fun q j t θ hq => ?_⟩
  · exact (congrArg (· ∪ ⋃ j, range (ν j)) (hEs.range_comp F)).trans hc
  · exact hp (E q) (h.straightenBoundary μ q')
      (h.coe_straightenBoundary μ (q := ⟨q, q.2.1⟩) hq).symm
  · obtain ⟨hr, e1⟩ := h.exists_straighten_tube hT hζ hμ a p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
    refine ha (E q) (renameBottom g e a) p (Eq.trans ?_ e1)
    exact congrArg (fun r => (h.straighten μ r : Space)) (Subtype.ext hq)
  · refine (congrArg F (Subtype.ext ?_)).trans (ht q j t θ hq)
    exact congrArg (fun r : standardCube => (r : Space))
      (hJ ⟨q, q.2.1⟩ j t _ (by rw [Circle.norm_coe]; norm_num) (Or.inl hq))

end FurtherTheory.FootSlide

end
