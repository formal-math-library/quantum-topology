/-
The places of the darts after a finger.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerLines

/-!
# The darts after a finger

A finger in a chart changes the map of a system as `poke` does (`Sutured.Nice.nonempty_pokeIso`).
Here the renaming is the one that the chart gives: old darts stay at their crossings, and the new
ones are told by the crossing, by the side of the crossed line and by the side of the finger.

## Main results

* `FurtherProofs.BorderedSlides.exists_pokeIso`.
-/

noncomputable section

open Set Function Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Sutured.Nice
open scoped Manifold ContDiff

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {G : H.CurveFrame o}
  {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame G H' i j u₁ u₂ v v') {t a : H.Dart}
  (h : G.toSquareMap.CanPush t fun _ : Fin 1 => a)

/-- A finger in a chart pokes the map, with the darts of the finger in their places. -/
theorem exists_pokeIso (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion) (ht : G.OnEdge false i u₁ v t)
    (ha : G.OnEdge true j u₂ v' a) (A B : S → Prop)
    (hA : ∀ z ∈ H.circle true j, ∀ z' ∈ H.circle true j, (A z ↔ A z'))
    (hB : ∀ z ∈ H'.circle false i, ¬ B z) :
    ∃ P : LineMap.Iso (LineMap.poke ⟨G.toSquareMap, fun d => A d.1, fun d => B d.1⟩ h)
      ⟨FF.frame.toSquareMap, fun d => A d.1, fun d => B d.1⟩,
      ∀ x, P.toEquiv x = FF.dartMap (G.toSquareMap.parity t) x := by
  set M := G.toSquareMap
  set ε := M.parity t
  have hflip : ∀ e, (ε == !(!e)) = (!(ε == !e)) := fun e => by cases ε <;> cases e <;> rfl
  have hoff : ∀ {b : Bool} {l : Fin m} {u : ℝ} {w : Bool} {d d' : H.Dart},
      G.OnEdge b l u w d → (∀ w', G.OnEdge b l u w' d' → d' = d ∨ d' = G.edgeStep b d ∨
        d' = H.flipDart b d ∨ d' = G.edgeStep b (H.flipDart b d)) := by
    intro b l u w d d' hd w' hd'
    by_cases hw' : w' = w
    · subst hw'
      exact (hd.eq_or_eq_edgeStep hd').imp id Or.inl
    · obtain rfl : w' = !w := Bool.eq_not.2 hw'
      exact Or.inr (Or.inr (hd.flip_side.eq_or_eq_edgeStep hd'))
  refine ⟨{
    toEquiv := Equiv.ofBijective (FF.dartMap ε) (FF.bijective_dartMap ε)
    sA := ?_, sB := ?_, fA := ?_, fB := ?_, parity := ?_
    marked := marked_iff FF h hf hw hR ht ha
    fixedA := ?_, fixedB := ?_ }, fun _ => rfl⟩
  · intro x
    show FF.frame.edgeStep true (FF.dartMap ε x) =
      FF.dartMap ε (SquareMap.pushSA (M := M) t (fun _ : Fin 1 => a) x)
    rcases x with x | ⟨q, e, f, _ | _⟩
    · by_cases hx : ∃ p, SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) p = x
      · obtain ⟨⟨q, e, f⟩, rfl⟩ := hx
        obtain rfl : q = 0 := Fin.ext (by omega)
        simp only [SquareMap.pushSA, h.alphaEnd_injective.extend_apply]
        exact edgeStep_old_alphaEnd FF h ha e f
      · simp only [SquareMap.pushSA, extend_apply' _ _ _ hx]
        refine FF.insertion_alpha.edgeStep_of_not_onEdge fun w hon => hx ?_
        rcases hoff ha w hon with rfl | rfl | rfl | rfl
        exacts [⟨(0, false, false), rfl⟩, ⟨(0, true, false), rfl⟩, ⟨(0, false, true), rfl⟩,
          ⟨(0, true, true), (CurveSystem.CurveFrame.edgeStep_flipDart true a).symm⟩]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep true (FF.new (ε == !e, f, false)) =
        FF.old (SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) (0, e, f))
      rw [← edgeStep_old_alphaEnd FF h ha e f, FF.frame.involutive_edgeStep true]
    · show FF.frame.edgeStep true (FF.new (ε == !e, f, true)) = FF.new (ε == !(!e), f, true)
      rw [FF.edgeStep_true_new, hflip e]
  · intro x
    show FF.frame.edgeStep false (FF.dartMap ε x) =
      FF.dartMap ε (SquareMap.pushSB (M := M) t (fun _ : Fin 1 => a) x)
    rcases x with x | ⟨q, e, _ | _, l⟩
    · by_cases hx : ∃ p, SquareMap.betaEnd (M := M) t p = x
      · obtain ⟨⟨e, l⟩, rfl⟩ := hx
        simp only [SquareMap.pushSB, (SquareMap.betaEnd_injective (M := M) t).extend_apply]
        exact edgeStep_old_betaEnd FF ht e l
      · simp only [SquareMap.pushSB, extend_apply' _ _ _ hx]
        refine FF.insertion_beta.edgeStep_of_not_onEdge fun w hon => hx ?_
        rcases hoff ht w hon with rfl | rfl | rfl | rfl
        exacts [⟨(true, false), rfl⟩, ⟨(false, false), rfl⟩, ⟨(true, true), rfl⟩,
          ⟨(false, true), (CurveSystem.CurveFrame.edgeStep_flipDart false t).symm⟩]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep false (FF.new (ε == !e, false, l)) =
        FF.old (SquareMap.betaEnd (M := M) t (e, l))
      rw [← edgeStep_old_betaEnd FF ht e l, FF.frame.involutive_edgeStep false]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep false (FF.new (ε == !e, true, l)) = FF.new (ε == !(!e), true, l)
      rw [FF.edgeStep_false_new, hflip e]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [(FF.old_flipDart true x).symm, FF.flipDart_true_new _ f l]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [(FF.old_flipDart false x).symm, FF.flipDart_false_new _ f l]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [parity_old FF x, parity_new FF h ha e f l]
  · rintro (x | ⟨q, e, f, l⟩)
    · exact iff_of_eq (congrArg A (FF.coe_old x))
    · have hz : ((FF.new (ε == !e, f, l)).1 : S) ∈ H.circle true j := by
        rw [(FF.dartAt_alpha (ε == !e) f l).1]
        have := FF.frame.core_mem_circle true j (FF.timeA (ε == !e))
        rwa [show H'.circle true j = H.circle true j from congrFun hf.alpha_eq j] at this
      obtain ⟨-, x, σ, -, -, hd⟩ := ha
      exact hA _ hz _ (by rw [hd.1]; exact G.core_mem_circle true j x)
  · rintro (x | ⟨q, e, f, l⟩)
    · exact iff_of_eq (congrArg B (FF.coe_old x))
    · refine iff_of_false (hB _ ?_) id
      show ((FF.new (ε == !e, f, l)).1 : S) ∈ H'.circle false i
      rw [(FF.dartAt_beta (ε == !e) f l).1]
      exact FF.frame.core_mem_circle false i _

end FurtherProofs.BorderedSlides
