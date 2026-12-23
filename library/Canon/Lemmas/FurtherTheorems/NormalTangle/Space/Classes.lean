/-
Every class of framed tangles in space is the class of framed curves.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Crossing
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Cup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Sides
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Stacks
import Canon.Lemmas.Tangle.Ribbon.Generation

/-!
# Every class of framed tangles in space has a tangle

## Main statements

* `FurtherTheorems.FramedCurves.exists_of_framedHom`
-/

open Set TangleB

namespace FurtherTheorems.FramedCurves

/-- **Every class of framed tangles in space has a tangle.**  Crossings, cups and caps generate the
classes. -/
theorem exists_of_framedHom {a b : List Bool} (g : FramedHom a b) :
    ∃ M : FramedCurves 1 a b, M.HasClass g := by
  have hcap : ∀ s : Bool, ∃ M : FramedCurves 1 [!s, s] [], M.HasClass (FramedHom.cap s)
    | true => let ⟨_, N, _, _, _, hN⟩ := exists_isCup false; ⟨N, hN⟩
    | false => let ⟨_, N, _, _, _, hN⟩ := exists_isCup true; ⟨N, hN⟩
  induction FramedHom.isGenerated g with
  | strands v =>
    obtain ⟨U, hU⟩ := exists_isUpright 1 v
    exact ⟨U, hasClass_of_isUpright hU⟩
  | crossing p s t =>
    cases p
    · obtain ⟨-, N, -, -, -, hN⟩ := exists_isCrossing t s
      exact ⟨N, hN⟩
    · obtain ⟨M, -, -, hM, -⟩ := exists_isCrossing s t
      exact ⟨M, hM⟩
  | cup s =>
    obtain ⟨M, -, -, hM, -⟩ := exists_isCup s
    exact ⟨M, hM⟩
  | cap s => exact hcap s
  | comp _ _ ihf ihg =>
    obtain ⟨M, hM⟩ := ihf
    obtain ⟨N, hN⟩ := ihg
    obtain ⟨L, M', N', hMM', hNN', hL⟩ := exists_isStack M N
    exact ⟨L, (hM.of_isIsotopic hMM').isStack (hN.of_isIsotopic hNN') hL⟩
  | tensor _ _ ihf ihg =>
    obtain ⟨M, hM⟩ := ihf
    obtain ⟨N, hN⟩ := ihg
    obtain ⟨L, M', N', hMM', hNN', hL⟩ := exists_isBeside M N
    exact ⟨L, (hM.of_isIsotopic hMM').isBeside (hN.of_isIsotopic hNN') hL⟩

end FurtherTheorems.FramedCurves
