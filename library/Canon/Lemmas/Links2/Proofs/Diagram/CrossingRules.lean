/-
The rules for colouring a crossing by involutions and by integers.
-/
import Canon.Bridge.Proofs.Montesinos.TangleColouring
import Canon.Published2.SymmetricQuandle.Colouring

/-!
# Colourings of crossings by involutions and by integers

The proofs about rational tangles colour the darts of a diagram by involutions of a group or by
integers, with a rule at every crossing.  On a link diagram these are colourings by a quandle with a
good involution: by a group with conjugation as operation and the inverse as good involution, and by
the dihedral quandle of the integers with the identity as good involution.

## Main results

* `Published2.Links.Diagram.exists_colouring_iff_isCrossingColours`: colourings by involutions.
* `Published2.Links.Diagram.exists_colouring_iff_isCrossingExponents`: colourings by integers.
-/

open Quandles

namespace Published2.Links.Diagram

open _root_.Diagram Published2.SymmetricQuandle

/-- A family of elements that the good involution fixes, one for each dart of a link diagram, is a
colouring exactly when it is the same at the two ends of every arc, the over strand of every
crossing keeps its colour, and this colour acts on that of the under strand. -/
theorem exists_colouring_iff {X : Type*} [Quandle X] [Nonempty X] (ρ : GoodInvolution X) (D : PD)
    {c : D.Dart → X} (hc : ∀ d, ρ (c d) = c d) :
    (∃ κ : Colouring D ρ, κ.dart = c) ↔ (∀ d, c (D.edge d) = c d) ∧ ∀ k,
      c (k, 3 + if D.oddOver k then 0 else 1) = c (k, 1 + if D.oddOver k then 0 else 1) ∧
      c (k, 2 + if D.oddOver k then 0 else 1) =
        c (k, 1 + if D.oddOver k then 0 else 1) ◃ c (k, if D.oddOver k then 0 else 1) := by
  have hact : ∀ d e, ρ (c d ◃ c e) = c d ◃ c e := fun d e => by rw [ρ.map_act, hc]
  constructor
  · rintro ⟨κ, rfl⟩
    refine ⟨fun d => (κ.dart_edge d).trans (hc d), fun k => ?_⟩
    cases hb : D.oddOver k
    · exact ⟨(κ.dart_over (k, 2) (by rw [D.isOver_eq, hb]; decide)).trans (hc _),
        (κ.dart_under (k, 1) (by rw [D.isOver_eq, hb]; decide)).trans (hact _ _)⟩
    · exact ⟨(κ.dart_over (k, 1) (by rw [D.isOver_eq, hb]; decide)).trans (hc _),
        (κ.dart_under (k, 0) (by rw [D.isOver_eq, hb]; decide)).trans (hact _ _)⟩
  · rintro ⟨he, hk⟩
    have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hback : ∀ d e, c d ◃ c d ◃ c e = c e := fun d e => by
      have h := ρ.act_map (c d ◃ c e) (c d)
      rwa [hc, Rack.invAct_act_eq] at h
    refine ⟨⟨c, fun _ => Classical.arbitrary X, fun d => (he d).trans (hc d).symm, ?_, ?_⟩, rfl⟩
    · rintro ⟨k, i⟩ hi
      rw [hc]
      have h := (hk k).1
      rw [D.isOver_eq] at hi
      cases hb : D.oddOver k <;> rw [hb] at h hi <;> rcases h4 i with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hi (by decide)
        | exact h
        | exact h.symm
    · rintro ⟨k, i⟩ hi
      rw [hact]
      obtain ⟨h, h'⟩ := hk k
      rw [D.isOver_eq] at hi
      cases hb : D.oddOver k <;> rw [hb] at h h' hi <;> rcases h4 i with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hi (by decide)
        | exact h'
        | exact ((congrArg₂ (fun y x => y ◃ x) h h').trans (hback _ _)).symm

/-- The inverse is a good involution of a group with conjugation as operation. -/
def conjInversion (G : Type*) [Group G] : GoodInvolution (Quandle.Conj G) where
  toFun x := (x⁻¹ : G)
  involutive x := inv_inv (x : G)
  map_act x y := show (y * x * y⁻¹ : G)⁻¹ = y * x⁻¹ * y⁻¹ by group
  act_map x y := show (y⁻¹ * x * (y⁻¹)⁻¹ : G) = y⁻¹ * x * y by group

/-- A family of involutions of a group, one for each dart of a link diagram, is a colouring by the
group with conjugation as operation and the inverse as good involution exactly when it is the same
at the two ends of every arc and obeys the rule of the proofs at every crossing. -/
theorem exists_colouring_iff_isCrossingColours {G : Type*} [Group G] (D : PD) {c : D.Dart → G}
    (hc : ∀ d, c d * c d = 1) :
    (∃ κ : Colouring D (conjInversion G), κ.dart = c) ↔
      (∀ d, c (D.edge d) = c d) ∧ ∀ k, IsCrossingColours (D.oddOver k) fun i => c (k, i) := by
  have hinv : ∀ d, (c d)⁻¹ = c d := fun d => inv_eq_of_mul_eq_one_left (hc d)
  refine (exists_colouring_iff (conjInversion G) D hinv).trans (and_congr_right fun _ =>
    forall_congr' fun k => and_congr_right fun _ => ?_)
  change _ = (c _ * c _ * (c _)⁻¹ : G) ↔ _
  rw [hinv]

/-- The identity is a good involution of the dihedral quandle of the integers. -/
def dihedralIdentity : GoodInvolution (Quandle.Dihedral 0) where
  toFun x := x
  involutive _ := rfl
  map_act _ _ := rfl
  act_map _ _ := rfl

/-- A family of integers, one for each dart of a link diagram, is a colouring by the dihedral
quandle of the integers with the identity as good involution exactly when it is the same at the two
ends of every arc and obeys the rule of the proofs at every crossing. -/
theorem exists_colouring_iff_isCrossingExponents (D : PD) (c : D.Dart → ℤ) :
    (∃ κ : Colouring D dihedralIdentity, κ.dart = c) ↔
      (∀ d, c (D.edge d) = c d) ∧ ∀ k, IsCrossingExponents (D.oddOver k) fun i => c (k, i) :=
  haveI : Nonempty (Quandle.Dihedral 0) := ⟨(0 : ℤ)⟩
  exists_colouring_iff dihedralIdentity D fun _ => rfl

end Published2.Links.Diagram
