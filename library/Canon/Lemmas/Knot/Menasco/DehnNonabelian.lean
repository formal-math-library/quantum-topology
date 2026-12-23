/-
The Dehn group of a code that is no necklace is not commutative.
-/
import Canon.Lemmas.Knot.Menasco.DehnPeripheral

/-!
# The Dehn group of a code that is no necklace is not commutative

If the black regions are not all bigons there are three white regions.  Words in white letters
without repetition are in normal form in the cover of the square complex, so the quotients of the
generators of three white regions do not commute.

## Main results

* `Knot.Menasco.ArcData.exists_three_wh`: three white regions;
* `Knot.DehnGroup.exists_not_commute`: two elements that do not commute.
-/

namespace Knot

open Diagram

namespace Menasco.ArcData

variable {H V K : Type*} (S : ArcData H V K)

/-- If a black region is no bigon, there are three white regions. -/
theorem exists_three_wh (h : ¬S.BlackBigons) :
    ∃ k₁ k₂ k₃, S.wh k₁ ≠ S.wh k₂ ∧ S.wh k₁ ≠ S.wh k₃ ∧ S.wh k₂ ≠ S.wh k₃ := by
  obtain ⟨k, hk⟩ : ∃ k, S.mate (S.nb k) ≠ S.nb (S.mate k) := not_forall.1 h
  refine ⟨k, S.mate (S.nb k), S.nb (S.mate k), ?_, ?_, fun e => hk (S.ext _ _ ?_ e ?_)⟩
  · rw [S.wh_mate]
    exact (S.wh_nb_ne k).symm
  · have := S.wh_nb_ne (S.mate k)
    rw [S.wh_mate] at this
    exact this.symm
  · rw [S.side_mate, S.side_nb, S.side_nb, S.side_mate]
  · rw [S.bl_mate, S.bl_nb, S.bl_nb, S.bl_mate]

end Menasco.ArcData

namespace DehnGroup

variable {D : PD} {d₀ : D.Dart}

open Menasco in
/-- **The Dehn group of a connected reduced prime alternating code that is no necklace of bigons
is not commutative.** -/
theorem exists_not_commute (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hp : D.IsPrime) (hN : ¬(arcData D hc hr ha hp d₀).IsNecklace) :
    ∃ g h : DehnGroup D d₀, ¬Commute g h := by
  obtain ⟨k₁, k₂, k₃, h₁₂, h₁₃, h₂₃⟩ :=
    (arcData D hc hr ha hp d₀).exists_three_wh fun h => hN (.inl h)
  set S := squareData D hp
  -- the corner of each white region that passes over
  have hover : ∀ k, ∃ d, letter D d = .inl (S.wh k) := fun k => by
    cases hk : D.isOver k
    · refine ⟨D.rot k, ?_⟩
      have h : D.isOver (D.rot k) = true := by rw [PD.isOver_rot_eq_not, hk]; rfl
      simp [S, squareData, letter, hk, h]
    · exact ⟨k, by simp [S, squareData, letter, hk]⟩
  obtain ⟨a, hA⟩ := hover k₁
  obtain ⟨b, hB⟩ := hover k₂
  obtain ⟨c, hC⟩ := hover k₃
  have hb : ∀ x y, dehnAction D d₀ hp ha (of D d₀ x * (of D d₀ y)⁻¹) S.base =
      S.step (letter D y) (S.step (letter D x) S.base) := fun x y => by
    rw [map_mul, map_inv, dehnAction_of, dehnAction_of, generatorPerm_mul_inv_base]
  refine ⟨of D d₀ a * (of D d₀ b)⁻¹, of D d₀ a * (of D d₀ c)⁻¹, fun h => ?_⟩
  have e := congrArg (fun g => (dehnAction D d₀ hp ha g S.base).1) h.eq
  simp only [map_mul _ (of D d₀ a * (of D d₀ b)⁻¹), map_mul _ (of D d₀ a * (of D d₀ c)⁻¹),
    Equiv.Perm.mul_apply, hb, hA, hB, hC] at e
  have hs : ∀ g x w, dehnAction D d₀ hp ha g (S.step x w) = S.step x (dehnAction D d₀ hp ha g w) :=
    dehnAction_step D d₀ hp ha
  erw [hs, hs, hs, hs, hb, hb, hA, hB, hC] at e
  change SquareData.stepH (S.wh k₃) (SquareData.stepH (S.wh k₁)
      (SquareData.stepH (S.wh k₂) (SquareData.stepH (S.wh k₁) []))) =
    SquareData.stepH (S.wh k₂) (SquareData.stepH (S.wh k₁)
      (SquareData.stepH (S.wh k₃) (SquareData.stepH (S.wh k₁) []))) at e
  have h₁₂' : S.wh k₁ ≠ S.wh k₂ := h₁₂
  have h₁₃' : S.wh k₁ ≠ S.wh k₃ := h₁₃
  simp only [SquareData.stepH, if_neg h₁₂', if_neg h₁₂'.symm, if_neg h₁₃', if_neg h₁₃'.symm,
    List.cons.injEq, Sum.inl.injEq] at e
  exact h₂₃ e.1.symm

end DehnGroup

end Knot
