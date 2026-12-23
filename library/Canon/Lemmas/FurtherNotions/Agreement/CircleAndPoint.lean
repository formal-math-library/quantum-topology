import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# A circle and a point, side by side

The map of a circle and a point, side by side, to two points is bijective on path components and on
the homotopy groups at the point, but not on the fundamental group at the points of the circle.

## Main results

* `FurtherNotions.circleAndPoint`: the map.
* `FurtherNotions.bijective_onPathComponents_circleAndPoint`,
  `FurtherNotions.bijective_onHomotopyGroup_circleAndPoint`,
  `FurtherNotions.not_injective_onHomotopyGroup_circleAndPoint`: its properties.
-/

open Topology Topology.Homotopy unitInterval

namespace FurtherNotions

/-- The map that sends a circle and a point side by side to two points. -/
def circleAndPoint : C(Circle ⊕ Unit, Unit ⊕ Unit) :=
  ⟨Sum.map (fun _ => ()) id, continuous_const.sumMap continuous_id⟩

/-- The map of a circle and a point to two points is bijective on path components. -/
theorem bijective_onPathComponents_circleAndPoint :
    Function.Bijective circleAndPoint.onPathComponents := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨γ⟩ : Joined (circleAndPoint p) (circleAndPoint q) := Quotient.exact hab
    have h := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
    rw [γ.source, γ.target] at h
    rcases p with p | p <;> rcases q with q | q
    · exact Quotient.sound ((PathConnectedSpace.joined p q).map continuous_inl)
    · exact absurd h (by simp [circleAndPoint])
    · exact absurd h (by simp [circleAndPoint])
    · rfl
  · obtain ⟨p | p, rfl⟩ := ZerothHomotopy.mk_surjective a
    exacts [⟨ZerothHomotopy.mk (Sum.inl 1), rfl⟩, ⟨ZerothHomotopy.mk (Sum.inr p), rfl⟩]

/-- A generalized loop at an isolated point is constant. -/
theorem genLoop_eq_of_isOpen {A : Type*} [TopologicalSpace A] [T1Space A] {a : A}
    (ha : IsOpen {a}) {n : ℕ} (γ : Ω^ (Fin (n + 1)) A a) (z : Fin (n + 1) → I) : γ z = a := by
  have h : γ.1 ⁻¹' {a} = Set.univ := IsClopen.eq_univ
    ⟨isClosed_singleton.preimage γ.1.continuous, ha.preimage γ.1.continuous⟩
    ⟨0, γ.2 0 ⟨0, Or.inl rfl⟩⟩
  exact Set.eq_univ_iff_forall.1 h z

/-- The homotopy groups of positive dimension at an isolated point are trivial. -/
theorem subsingleton_homotopyGroup_of_isOpen {A : Type*} [TopologicalSpace A] [T1Space A] {a : A}
    (ha : IsOpen {a}) (n : ℕ) : Subsingleton (π_ (n + 1) A a) := ⟨fun b c => by
  induction b using Quotient.inductionOn with | _ γ => ?_
  induction c using Quotient.inductionOn with | _ δ => ?_
  exact congrArg _ (GenLoop.ext _ _ fun z =>
    (genLoop_eq_of_isOpen ha γ z).trans (genLoop_eq_of_isOpen ha δ z).symm)⟩

/-- The map of a circle and a point to two points is bijective on the homotopy groups at the
point. -/
theorem bijective_onHomotopyGroup_circleAndPoint (n : ℕ) :
    Function.Bijective (circleAndPoint.onHomotopyGroup (Fin n) (Sum.inr ())) := by
  cases n with
  | zero =>
    refine (Function.Bijective.of_comp_iff' HomotopyGroup.pi0EquivZerothHomotopy.bijective _).1 ?_
    have h : HomotopyGroup.pi0EquivZerothHomotopy ∘
          circleAndPoint.onHomotopyGroup (Fin 0) (Sum.inr ()) =
        circleAndPoint.onPathComponents ∘ HomotopyGroup.pi0EquivZerothHomotopy :=
      funext fun a => Quotient.inductionOn' a fun _ => rfl
    rw [h]
    exact bijective_onPathComponents_circleAndPoint.comp
      HomotopyGroup.pi0EquivZerothHomotopy.bijective
  | succ n =>
    have h₁ := subsingleton_homotopyGroup_of_isOpen (a := (Sum.inr () : Circle ⊕ Unit))
      (by simpa using isOpenMap_inr _ (isOpen_discrete {()})) n
    have h₂ := subsingleton_homotopyGroup_of_isOpen (isOpen_discrete {(Sum.inr () : Unit ⊕ Unit)}) n
    exact ⟨fun a b _ => h₁.elim a b, fun a => ⟨Quotient.mk' GenLoop.const, h₂.elim _ a⟩⟩

/-- The map of a circle and a point to two points is not injective on the fundamental group at a
point of the circle. -/
theorem not_injective_onHomotopyGroup_circleAndPoint :
    ¬ Function.Injective (circleAndPoint.onHomotopyGroup (Fin 1) (Sum.inl 1)) := fun h => by
  have h₁ : Subsingleton (π_ 1 (Unit ⊕ Unit) (circleAndPoint (Sum.inl 1))) :=
    subsingleton_homotopyGroup_of_isOpen (isOpen_discrete _) 0
  have h₂ : Subsingleton (π_ 1 (Circle ⊕ Unit) (Sum.inl 1)) := h.subsingleton
  let r : C(Circle ⊕ Unit, Circle) :=
    ⟨Sum.elim id fun _ => 1, continuous_id.sumElim continuous_const⟩
  have h₃ : Function.Surjective (r.onHomotopyGroup (Fin 1) (Sum.inl 1)) := fun c => by
    induction c using Quotient.inductionOn with | _ γ => ?_
    exact ⟨Quotient.mk' ⟨(⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Unit)).comp γ.1,
      fun t ht => congrArg Sum.inl (γ.2 t ht)⟩, congrArg _ (GenLoop.ext _ _ fun _ => rfl)⟩
  have h₄ : Subsingleton (π_ 1 Circle 1) := h₃.subsingleton
  exact not_subsingleton (Multiplicative ℤ) ((Circle.fundamentalGroupEquiv 1).toEquiv.symm.trans
    HomotopyGroup.pi1EquivFundamentalGroup.symm).subsingleton

end FurtherNotions
