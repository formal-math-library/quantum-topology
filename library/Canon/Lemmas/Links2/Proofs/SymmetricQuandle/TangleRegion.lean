/-
Colourings of tangle diagrams and of their regions by the involutions of a group.
-/
import Canon.Bridge.Proofs.Montesinos.TangleRegion
import Canon.Lemmas.Links2.Proofs.Diagram.CrossingRules
import Canon.Lemmas.Links2.SymmetricQuandle.RationalTangle
import Canon.Published2.SymmetricQuandle.Tangle

/-!
# Tangle diagrams coloured by involutions

The proofs about Montesinos links colour the darts of a tangle diagram by involutions of a group and
its regions by elements of the group.  Officially these are colourings by a symmetric quandle, the
group with conjugation as operation and the inverse as good involution, and colourings of the
regions by the group, on which this quandle acts by multiplication.  The regions are compared for
connected diagrams, as those of the rational tangles are, to which the proofs apply them.

## Main results

* `Published2.Links.SymmetricQuandle.isTangleColouring_iff`: colourings of the arcs.
* `Published2.Links.SymmetricQuandle.isTangleRegion_iff`: colourings of the regions.
* `Published2.Links.SymmetricQuandle.isTangleRegion_rationalTangle_iff`: the regions of a rational
  tangle.
-/

open Quandles Diagram Published2.SymmetricQuandle
open Published2.Links.Diagram (conjInversion)

namespace Published2.Links.SymmetricQuandle

variable {G : Type*} [Group G] {T : TangleB.PD 2 2}

/-- The point before the next point is the given one, at the crossings and on the boundary. -/
theorem prevPoint_rotPerm {n : ℕ} (x : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    prevPoint (TangleB.PD.rotPerm n 2 2 x) = x := by
  rcases x with x | z | z
  · rw [TangleB.PD.rotPerm_apply_inl]
    exact congrArg (fun i => Sum.inl (x.1, i)) (add_sub_cancel_right x.2 1)
  all_goals fin_cases z <;> rfl

/-- The rule of the proofs at a crossing, for involutions: an end on the upper strand has the colour
of the opposite end, and an end on the lower strand that of the opposite end, conjugated by the
colour of the upper strand. -/
theorem isCrossingColours_iff {b : Bool} {f : ZMod 4 → G} (hf : ∀ i, f i * f i = 1) :
    IsCrossingColours b f ↔ ∀ i, f (i + 2) =
      if (decide (i = 1 ∨ i = 3) == b) = true then f i else f (i + 1) * f i * f (i + 1) := by
  have h : ∀ i j, f i * (f i * f j * f i) * f i = f j := fun i j => by
    rw [← mul_assoc, ← mul_assoc, hf, one_mul, mul_assoc, hf, mul_one]
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i <;>
      cases b
    exacts [h1.symm, h2, h2, h1, h1, ((congrArg₂ (fun y x => y * x * y) h1 h2).trans (h 1 0)).symm,
      ((congrArg₂ (fun y x => y * x * y) h1 h2).trans (h 2 1)).symm, h1.symm]
  · intro hi
    cases b
    · exact ⟨hi 2, hi 1⟩
    · exact ⟨hi 1, hi 0⟩

/-- A group with conjugation as operation acts on itself by multiplication: the element `x` carries
`r` to `r x⁻¹`. -/
def mulAction (G : Type*) [Group G] : SetAction (conjInversion G) G where
  toPerm x := Equiv.mulRight (x⁻¹ : G)
  map_good x := Equiv.ext fun r => rfl
  map_act x y := Equiv.ext fun r => by
    change r * (y * x * y⁻¹ : G)⁻¹ = r * (y⁻¹ : G)⁻¹ * x⁻¹ * y⁻¹
    group

/-- **Colourings by involutions.**  A family of elements of a class of involutions, one for each
point of a tangle diagram, is a colouring in the sense of the proofs exactly when it is an official
colouring by the group with conjugation as operation and the inverse as good involution. -/
theorem isTangleColouring_iff {M : Canon.InvolutionClass G} {c : T.Dart → G} :
    IsTangleColouring M T c ↔
      (∀ d, c d ∈ M.carrier) ∧ ∃ C : TangleColouring T (conjInversion G), C.dart = c := by
  have hsq : (∀ d, c d ∈ M.carrier) → ∀ d, c d * c d = 1 := fun h d => M.mul_self _ (h d)
  have hinv : (∀ d, c d ∈ M.carrier) → ∀ d, (c d)⁻¹ = c d := fun h d =>
    inv_eq_of_mul_eq_one_left (hsq h d)
  have hact : (∀ d, c d ∈ M.carrier) → ∀ d e, (c d * c e * (c d)⁻¹)⁻¹ = c d * c e * c d :=
    fun h d e => by rw [mul_inv_rev, mul_inv_rev, inv_inv, hinv h, hinv h, mul_assoc]
  constructor
  · rintro ⟨hm, he, hk⟩
    refine ⟨hm, ⟨c, fun _ => (1 : G), fun d => (he d).trans (hinv hm d).symm, fun x hx => ?_,
      fun x hx => ?_⟩, rfl⟩
    · have h := (isCrossingColours_iff fun i => hsq hm _).1 (hk x.1) x.2
      exact (h.trans (if_pos hx)).trans (hinv hm _).symm
    · have h := (isCrossingColours_iff fun i => hsq hm _).1 (hk x.1) x.2
      exact (h.trans (if_neg (Bool.eq_false_iff.1 hx))).trans (hact hm _ _).symm
  · rintro ⟨hm, C, rfl⟩
    refine ⟨hm, fun d => (C.dart_edge d).trans (hinv hm d), fun k =>
      (isCrossingColours_iff fun i => hsq hm _).2 fun i => ?_⟩
    split_ifs with hi
    · exact (C.dart_over (k, i) hi).trans (hinv hm _)
    · exact (C.dart_under (k, i) (Bool.eq_false_iff.2 hi)).trans (hact hm _ _)

/-- **Colourings of the regions.**  Let a connected tangle diagram be coloured by involutions.  A
family of elements of the group, one for each point, is a family of regions in the sense of the
proofs exactly when an official colouring of the regions gives the corner at each point the element
at the point before it. -/
theorem isTangleRegion_iff (hT : TangleB.PD.numPieces T.edge + T.loops = 1)
    {C : TangleColouring T (conjInversion G)} (hC : ∀ d, (C.dart d * C.dart d : G) = 1)
    {R : T.Dart → G} :
    IsTangleRegion T C.dart R ↔
      ∃ S : TangleRegionColouring hT C (mulAction G), ∀ d, S.corner d = R (prevPoint d) := by
  have hinv : ∀ d, (C.dart d : G)⁻¹ = C.dart d := fun d => inv_eq_of_mul_eq_one_left (hC d)
  constructor
  · rintro ⟨ht, he⟩
    refine ⟨⟨fun d => R (prevPoint d), fun _ => 1, fun d => ?_, fun d => ?_⟩, fun _ => rfl⟩
    · rw [prevPoint_rotPerm, he]
    · rw [← he, T.edge_edge, ht]
      exact congrArg (R (prevPoint d) * ·) (hinv d).symm
  · rintro ⟨S, hS⟩
    have hR : ∀ d, R d = S.corner (T.edge d) := fun d => by
      rw [← S.corner_next, T.edge_edge, hS, prevPoint_rotPerm]
    refine ⟨fun d => ?_, fun d => by rw [hR, T.edge_edge, hS]⟩
    rw [hR, S.corner_edge, hS]
    exact congrArg (R (prevPoint d) * ·) (hinv d)

/-- The regions of the diagram of a rational tangle. -/
theorem isTangleRegion_rationalTangle_iff (l : List ℤ)
    {C : TangleColouring (rationalTangle l) (conjInversion G)}
    (hC : ∀ d, (C.dart d * C.dart d : G) = 1) {R : (rationalTangle l).Dart → G} :
    IsTangleRegion (rationalTangle l) C.dart R ↔
      ∃ S : TangleRegionColouring (numPieces_rationalTangle l) C (mulAction G),
        ∀ d, S.corner d = R (prevPoint d) :=
  isTangleRegion_iff _ hC

end Published2.Links.SymmetricQuandle
