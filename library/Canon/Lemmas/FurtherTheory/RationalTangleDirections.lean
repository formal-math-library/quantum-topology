/-
Directions on rational tangles with given directions at the four ends.
-/
import Canon.Lemmas.Diagram.RationalTangleJones
import Mathlib.Tactic.LinearCombination

/-!
# Directions on rational tangles

The parities of the entries of a fraction decide which directions at the four ends of its rational
tangle extend to directions along the strands.  One half is
`Diagram.RationalJones.hasClosedValue_rationalAux`: directions along the strands fit the
parities.  Here is the other half: every fitting choice at the ends extends.

## Main results

* `FurtherTheory.exists_isDirection_rationalAux`: fitting directions at the ends extend.
* `FurtherTheory.exists_hasValue`: every reduced fraction is the value of a continued fraction.
-/

open Diagram Diagram.RationalJones
open Sum (inl inr)

namespace FurtherTheory

/-- Directions on a tangle extend over one crossing more, given directions `v` at the four darts
of the new crossing that continue them. -/
theorem exists_isDirection_addCrossing {T : TangleB.PD 2 2} {κ : ZMod 4 → ZMod 4}
    {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    {pos : Bool} {hP} (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcover : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂) (f : Fin 2 ⊕ Fin 2 → Bool)
    (v : ZMod 4 → Bool) (hv : ∀ i, v (i + 2) = !v i) (h₁ : v i₁ = !f b₁) (h₂ : v i₂ = !f b₂)
    {old : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool} (hold : IsDirection T old)
    (ho₁ : old (inr b₁) = v (κ i₁)) (ho₂ : old (inr b₂) = v (κ i₂))
    (hof : ∀ e, e ≠ b₁ → e ≠ b₂ → old (inr e) = f e) :
    ∃ out, IsDirection (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) out ∧
      ∀ e, out (inr e) = f e := by
  obtain ⟨K, hK, hKslot, hKend, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let out : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool :=
    Sum.elim (fun d => Fin.lastCases (v d.2) (fun c => old (inl (c, d.2))) d.1) f
  have hnew : ∀ i, out (inl (Fin.last _, i)) = v i := fun i => by simp [out]
  have hold' : ∀ c i, out (inl (Fin.castSucc c, i)) = old (inl (c, i)) := fun c i => by simp [out]
  have hout : ∀ x, out (K x) = old x := by
    rintro (⟨c, i⟩ | e)
    · simp [hKslot, out]
    rcases eq_or_ne e b₁ with rfl | e₁
    · simp [hK₁, ho₁, out]
    rcases eq_or_ne e b₂ with rfl | e₂
    · simp [hK₂, ho₂, out]
    simp [hKend e e₁ e₂, hof e e₁ e₂, out]
  have hstep : ∀ {z w}, D.edge z = w → out w = (!out z) → out (D.edge z) = !out z := by
    rintro z w rfl h; exact h
  have hthread : ∀ x, out (D.edge (K x)) = !out (K x) := fun x =>
    hstep (hK x) (by rw [hout, hout, hold.1])
  have hlast : ∀ {i b}, D.edge (inl (Fin.last _, i)) = inr b → v i = (!f b) →
      out (D.edge (inl (Fin.last _, i))) = !out (inl (Fin.last _, i)) ∧
        out (D.edge (inr b)) = !out (inr b) := fun {i b} hD h =>
    ⟨hstep hD (((Bool.not_not (f b)).symm.trans (congrArg (!·) h.symm)).trans
        (congrArg (!·) (hnew i).symm)),
      hstep ((congrArg D.edge hD.symm).trans (D.edge_edge _)) ((hnew i).trans h)⟩
  refine ⟨out, ⟨?_, fun c i => ?_⟩, fun e => rfl⟩
  · rintro (⟨c, i⟩ | e)
    · induction c using Fin.lastCases with
      | last =>
        rcases hcover i with rfl | rfl | rfl | rfl
        · exact (hlast hD₁ h₁).1
        · exact (hlast hD₂ h₂).1
        · exact hK₁ ▸ hthread _
        · exact hK₂ ▸ hthread _
      | cast c => exact hKslot c i ▸ hthread _
    · rcases eq_or_ne e b₁ with rfl | e₁
      · exact (hlast hD₁ h₁).2
      rcases eq_or_ne e b₂ with rfl | e₂
      · exact (hlast hD₂ h₂).2
      exact hKend e e₁ e₂ ▸ hthread _
  · induction c using Fin.lastCases with
    | last => exact (hnew _).trans ((hv i).trans (congrArg (!·) (hnew i).symm))
    | cast c => exact (hold' c _).trans ((hold.2 c i).trans (congrArg (!·) (hold' c i).symm))

/-- Every choice of directions at the ends that fits `x / y` extends to directions along the
strands of the tangle `T`. -/
def ExtendsDirections (T : TangleB.PD 2 2) (x y : ZMod 12) : Prop :=
  ∀ f : Fin 2 ⊕ Fin 2 → Bool, endsFit x y (f endNW) (f endNE) (f endSW) (f endSE) = true →
    ∃ out, IsDirection T out ∧ ∀ e, out (inr e) = f e

/-- Directions that fit after a horizontal twist fit before it with the right ends exchanged. -/
theorem endsFit_of_hTwist : ∀ (x y : ZMod 12) (pos nw ne sw se : Bool),
    endsFit (x + twistSign pos * y) y nw ne sw se = true → endsFit x y nw se sw ne = true := by
  decide +kernel

/-- Directions that fit after a vertical twist fit before it with the top ends exchanged. -/
theorem endsFit_of_vTwist : ∀ (x y : ZMod 12) (pos nw ne sw se : Bool),
    endsFit x (y + twistSign pos * x) nw ne sw se = true → endsFit x y ne nw sw se = true := by
  decide +kernel

/-- Fitting directions extend over a horizontal twist. -/
theorem ExtendsDirections.hTwist {T : TangleB.PD 2 2} {x y : ZMod 12}
    (h : ExtendsDirections T x y) (pos : Bool) :
    ExtendsDirections (hTwist pos T) (x + twistSign pos * y) y := by
  intro f hf
  obtain ⟨old, hold, ho⟩ := h (f ∘ Equiv.swap endNE endSE)
    (by simpa [Equiv.swap_apply_of_ne_of_ne] using endsFit_of_hTwist x y pos _ _ _ _ hf)
  refine exists_isDirection_addCrossing (T := T) (by decide) (by decide) (by decide) (by decide) f
    (![f endSE, f endNE, !f endSE, !f endNE] : Fin 4 → Bool) ?_ rfl rfl hold ?_ ?_ ?_
  · intro i; revert i
    generalize f endNE = a, f endSE = b
    revert a b; decide
  · rw [ho]; simp
  · rw [ho]; simp
    rfl
  · intro e h₁ h₂
    rw [ho, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Fitting directions extend over a vertical twist. -/
theorem ExtendsDirections.vTwist {T : TangleB.PD 2 2} {x y : ZMod 12}
    (h : ExtendsDirections T x y) (pos : Bool) :
    ExtendsDirections (vTwist pos T) x (y + twistSign pos * x) := by
  intro f hf
  obtain ⟨old, hold, ho⟩ := h (f ∘ Equiv.swap endNW endNE)
    (by simpa [Equiv.swap_apply_of_ne_of_ne] using endsFit_of_vTwist x y pos _ _ _ _ hf)
  refine exists_isDirection_addCrossing (T := T) (by decide) (by decide) (by decide) (by decide) f
    (![!f endNW, f endNE, f endNW, !f endNE] : Fin 4 → Bool) ?_ rfl rfl hold ?_ ?_ ?_
  · intro i; revert i
    generalize f endNE = a, f endNW = b
    revert a b; decide
  · rw [ho]; simp
  · rw [ho]; simp
    rfl
  · intro e h₁ h₂
    rw [ho, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Fitting directions extend over a band of twists. -/
theorem ExtendsDirections.iterate {T : TangleB.PD 2 2} {x y : ZMod 12}
    (h : ExtendsDirections T x y) (pos : Bool) : ∀ m : ℕ,
    ExtendsDirections ((Diagram.hTwist pos)^[m] T) (x + twistSign pos * m * y) y ∧
      ExtendsDirections ((Diagram.vTwist pos)^[m] T) x (y + twistSign pos * m * x)
  | 0 => by simpa using h
  | m + 1 => by
    obtain ⟨h₁, h₂⟩ := h.iterate pos m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(show x + twistSign pos * m * y + twistSign pos * y =
        x + twistSign pos * ((m + 1 : ℕ) : ZMod 12) * y by push_cast; ring) ▸ h₁.hTwist pos,
      (show y + twistSign pos * m * x + twistSign pos * x =
        y + twistSign pos * ((m + 1 : ℕ) : ZMod 12) * x by push_cast; ring) ▸ h₂.vTwist pos⟩

/-- Directions at the four ends of a rational tangle that fit its fraction extend to directions
along its strands. -/
theorem exists_isDirection_rationalAux : ∀ (b : Bool) (l : List ℤ),
    ExtendsDirections (rationalAux b l) (auxFraction b l).1 (auxFraction b l).2
  | true, [] => fun f hf => by
    refine ⟨Sum.elim (fun d => d.1.elim0) f, ⟨?_, fun c => c.elim0⟩, fun e => rfl⟩
    simp only [auxFraction, fraction, Int.cast_one, Int.cast_zero] at hf
    rintro (⟨c, -⟩ | e)
    · exact c.elim0
    show f (Sum.swap e) = !f e
    revert hf e
    generalize hg : f = g
    clear hg
    revert g
    decide
  | false, [] => fun f hf => by
    refine ⟨Sum.elim (fun d => d.1.elim0) f, ⟨?_, fun c => c.elim0⟩, fun e => rfl⟩
    simp only [auxFraction, fraction, Prod.swap, Int.cast_one, Int.cast_zero] at hf
    rintro (⟨c, -⟩ | e)
    · exact c.elim0
    show f (Sum.map Fin.rev Fin.rev e) = !f e
    revert hf e
    generalize hg : f = g
    clear hg
    revert g
    decide
  | true, a :: l => by
    have h := ((exists_isDirection_rationalAux false l).iterate (decide (0 < a)) a.natAbs).1
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [twistSign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : ZMod 12) * _)]
  | false, a :: l => by
    have h := ((exists_isDirection_rationalAux true l).iterate (decide (0 < a)) a.natAbs).2
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [twistSign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : ZMod 12) * _)]

/-- Every reduced fraction is the value of a continued fraction. -/
theorem exists_hasValue {x y : ℤ} (h : IsCoprime x y) :
    ∃ a : List ℤ, (fraction a).1 * y = (fraction a).2 * x := by
  induction hn : y.natAbs using Nat.strong_induction_on generalizing x y with
  | _ m ih =>
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨[], by simp [fraction]⟩
    have hr : (x % y).natAbs < m := by
      rw [← hn]
      have := Int.emod_lt x hy
      have := Int.emod_nonneg x hy
      omega
    have hd : x % y + y * (x / y) = x := Int.emod_add_mul_ediv x y
    obtain ⟨a, ha⟩ := ih _ hr (x := y) (y := x % y)
      ((IsCoprime.of_add_mul_left_left (by rw [hd]; exact h)).symm) rfl
    refine ⟨x / y :: a, ?_⟩
    simp only [fraction]
    linear_combination -ha + (fraction a).1 * hd

end FurtherTheory
