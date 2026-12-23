/-
The cube of resolutions of a code that is the disjoint union of several codes.
-/
import Canon.Khovanov.Basic
import Mathlib.Data.Sigma.Basic

/-!
# The cube of a disjoint union of codes

Let the crossings and the loops of a code be distributed over several codes, so that no arc runs
from the crossings of one to those of another.  A state of the union is a state of every part, its
circles are those of the parts, and so its enhanced states are the families of enhanced states of
the parts; an edge map of the union is the edge map of the part of its crossing on one factor and
the identity on the others.

## Main definitions and results

* `Diagram.PD.Decomposition D Dc`: the code `D` is the disjoint union of the codes `Dc i`.
* `Diagram.PD.Decomposition.enhancedEquiv`: the enhanced states.
* `Diagram.PD.Decomposition.edgeIncidence_eq`: the edge maps.
-/

namespace Diagram

namespace PD

/-- The code `D` is the disjoint union of the codes `Dc i`: their crossings and their loops
correspond, the crossings of each part keep their order, and arcs and over strands are kept. -/
structure Decomposition {n : ℕ} (D : PD) (Dc : Fin n → PD) where
  /-- The crossing of `D` that a crossing of a part is. -/
  crossing : ∀ i, (Dc i).Crossing → D.Crossing
  /-- The loop of `D` that a loop of a part is. -/
  loop : (Σ i, Fin (Dc i).loops) ≃ Fin D.loops
  /-- Every crossing of `D` is a crossing of exactly one part. -/
  bijective : Function.Bijective fun z : Σ i, (Dc i).Crossing => crossing z.1 z.2
  /-- The crossings of a part keep their order. -/
  strictMono : ∀ i, StrictMono (crossing i)
  /-- The arcs are kept. -/
  edge_crossing : ∀ i (d : (Dc i).Dart),
    D.edge (crossing i d.1, d.2) = (crossing i ((Dc i).edge d).1, ((Dc i).edge d).2)
  /-- The over strands are kept. -/
  isOver_crossing : ∀ i (d : (Dc i).Dart), D.isOver (crossing i d.1, d.2) = (Dc i).isOver d

namespace Decomposition

open KhovanovB

variable {n : ℕ} {D : PD} {Dc : Fin n → PD} (E : D.Decomposition Dc)

/-- The dart of `D` that a dart of a part is. -/
def dart (i : Fin n) (d : (Dc i).Dart) : D.Dart := (E.crossing i d.1, d.2)

/-- Every dart of `D` is a dart of exactly one part. -/
theorem dart_bijective : Function.Bijective fun z : Σ i, (Dc i).Dart => E.dart z.1 z.2 := by
  constructor
  · rintro ⟨i, c, u⟩ ⟨i', c', u'⟩ h
    simp only [dart, Prod.mk.injEq] at h
    have h' := E.bijective.1 (a₁ := ⟨i, c⟩) (a₂ := ⟨i', c'⟩) h.1
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h'
    rw [eq_of_heq h', h.2]
  · rintro ⟨c, u⟩
    obtain ⟨⟨i, q⟩, rfl⟩ := E.bijective.2 c
    exact ⟨⟨i, q, u⟩, rfl⟩

/-- The darts of `D` as the darts of the parts. -/
noncomputable def dartEquiv : (Σ i, (Dc i).Dart) ≃ D.Dart :=
  Equiv.ofBijective _ E.dart_bijective

/-- The smoothings are kept. -/
theorem smooth_dart (s : D.State) (i : Fin n) (d : (Dc i).Dart) :
    D.smooth s (E.dart i d) = E.dart i ((Dc i).smooth (fun q => s (E.crossing i q)) d) := by
  unfold smooth dart
  rw [E.isOver_crossing]
  dsimp only
  split_ifs <;> rfl

/-- Darts of a part on one circle of the part lie on one circle of `D`. -/
theorem dartCircle_dart_congr (s : D.State) (i : Fin n) {d d' : (Dc i).Dart}
    (h : (Dc i).dartCircle (fun q => s (E.crossing i q)) d =
      (Dc i).dartCircle (fun q => s (E.crossing i q)) d') :
    D.dartCircle s (E.dart i d) = D.dartCircle s (E.dart i d') := by
  have h' := ((Dc i).dartCircle_eq_iff_circleSetoid _ d d').1 h
  clear h
  induction h' with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact ((congrArg (D.dartCircle s) (E.edge_crossing i a)).symm.trans
        (D.dartCircle_edge s (E.dart i a))).symm
    · rw [← E.smooth_dart, D.dartCircle_smooth]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- The part and the circle in it through a dart of `D`. -/
noncomputable def partCircle (s : D.State) (d : D.Dart) :
    Σ i, (Dc i).Circle fun q => s (E.crossing i q) :=
  ⟨(E.dartEquiv.symm d).1, (Dc _).dartCircle _ (E.dartEquiv.symm d).2⟩

/-- The part and the circle through a dart of a part. -/
theorem partCircle_dart (s : D.State) (i : Fin n) (d : (Dc i).Dart) :
    E.partCircle s (E.dart i d) = ⟨i, (Dc i).dartCircle _ d⟩ := by
  have h : E.dartEquiv.symm (E.dart i d) = ⟨i, d⟩ := (Equiv.symm_apply_eq _).2 rfl
  exact congrArg (fun z : Σ i, (Dc i).Dart =>
    (⟨z.1, (Dc z.1).dartCircle _ z.2⟩ : Σ i, (Dc i).Circle fun q => s (E.crossing i q))) h

/-- Darts on one circle of `D` give one circle of one part. -/
theorem partCircle_congr (s : D.State) {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') : E.partCircle s d = E.partCircle s d' := by
  have h' := (D.dartCircle_eq_iff_circleSetoid s d d').1 h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨⟨i, a⟩, rfl⟩ := E.dart_bijective.2 a
    dsimp only at hab ⊢
    rcases hab with rfl | rfl
    · rw [show D.edge (E.dart i a) = E.dart i ((Dc i).edge a) from E.edge_crossing i a,
        partCircle_dart, partCircle_dart, (Dc i).dartCircle_edge]
    · rw [E.smooth_dart, partCircle_dart, partCircle_dart, (Dc i).dartCircle_smooth]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- Darts of parts lie on one circle of `D` only inside one part, on one circle there. -/
theorem dartCircle_dart_eq_iff (s : D.State) (i : Fin n) (d d' : (Dc i).Dart) :
    D.dartCircle s (E.dart i d) = D.dartCircle s (E.dart i d') ↔
      (Dc i).dartCircle (fun q => s (E.crossing i q)) d =
        (Dc i).dartCircle (fun q => s (E.crossing i q)) d' := by
  refine ⟨fun h => ?_, E.dartCircle_dart_congr s i⟩
  have h' := E.partCircle_congr s h
  rw [partCircle_dart, partCircle_dart] at h'
  exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

/-- Darts of different parts lie on different circles. -/
theorem dartCircle_dart_ne (s : D.State) {i i' : Fin n} (hne : i ≠ i') (d : (Dc i).Dart)
    (d' : (Dc i').Dart) : D.dartCircle s (E.dart i d) ≠ D.dartCircle s (E.dart i' d') := by
  intro h
  have h' := E.partCircle_congr s h
  rw [partCircle_dart, partCircle_dart] at h'
  exact hne (Sigma.mk.inj_iff.1 h').1

/-- The circle of `D` that a circle of a part is. -/
def circle (s : D.State) (i : Fin n) :
    (Dc i).Circle (fun q => s (E.crossing i q)) → D.Circle s :=
  Sum.elim (fun d => D.dartCircle s (E.dart i d.1)) fun l => D.loopCircle s (E.loop ⟨i, l⟩)

/-- The circle through a dart of a part. -/
theorem circle_dartCircle (s : D.State) (i : Fin n) (d : (Dc i).Dart) :
    E.circle s i ((Dc i).dartCircle _ d) = D.dartCircle s (E.dart i d) :=
  E.dartCircle_dart_congr s i (((Dc i).dartCircle_eq_iff_circleSetoid _ _ _).2
    (Setoid.symm' _ ((Dc i).circleSetoid_circleRoot _ d)))

/-- The circle of a loop of a part. -/
theorem circle_loopCircle (s : D.State) (i : Fin n) (l : Fin (Dc i).loops) :
    E.circle s i ((Dc i).loopCircle _ l) = D.loopCircle s (E.loop ⟨i, l⟩) :=
  rfl

/-- The circles of a state of `D` are those of the parts. -/
theorem circle_bijective (s : D.State) : Function.Bijective
    fun z : Σ i, (Dc i).Circle (fun q => s (E.crossing i q)) => E.circle s z.1 z.2 := by
  constructor
  · rintro ⟨i, C⟩ ⟨i', C'⟩ h
    dsimp only at h
    rcases (Dc i).exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases (Dc i').exists_eq_dartCircle_or_eq_loopCircle _ C' with ⟨d', rfl⟩ | ⟨l', rfl⟩ <;>
        simp only [circle_dartCircle, circle_loopCircle] at h
    · have h' := E.partCircle_congr s h
      rwa [partCircle_dart, partCircle_dart] at h'
    · exact absurd h (D.dartCircle_ne_loopCircle _ _ _)
    · exact absurd h.symm (D.dartCircle_ne_loopCircle _ _ _)
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (E.loop.injective (D.loopCircle_injective s h))
      rw [eq_of_heq h']
  · intro C
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · obtain ⟨⟨i, d⟩, rfl⟩ := E.dart_bijective.2 d
      exact ⟨⟨i, _⟩, E.circle_dartCircle s i d⟩
    · obtain ⟨⟨i, l⟩, rfl⟩ := E.loop.surjective l
      exact ⟨⟨i, _⟩, E.circle_loopCircle s i l⟩

/-- The enhanced states of the parts of an enhanced state of `D`. -/
def parts (x : EnhancedState D) (i : Fin n) : EnhancedState (Dc i) :=
  ⟨fun q => x.state (E.crossing i q), fun C => x.label (E.circle x.state i C)⟩

/-- Enhanced states of `D` are families of enhanced states of the parts. -/
theorem parts_bijective : Function.Bijective E.parts := by
  constructor
  · intro x y h
    have hst : x.state = y.state := funext fun c => by
      obtain ⟨⟨i, q⟩, rfl⟩ := E.bijective.2 c
      exact congrFun (congrArg EnhancedState.state (congrFun h i)) q
    obtain ⟨s, f⟩ := x
    obtain ⟨t, g⟩ := y
    obtain rfl : s = t := hst
    congr 1
    funext C
    obtain ⟨⟨i, C⟩, rfl⟩ := (E.circle_bijective s).2 C
    have h' : (⟨_, fun C => f (E.circle s i C)⟩ : EnhancedState (Dc i)) =
        ⟨_, fun C => g (E.circle s i C)⟩ := congrFun h i
    exact congrFun (eq_of_heq (EnhancedState.mk.inj h').2) C
  · intro y
    let e := Equiv.ofBijective _ E.bijective
    let s : D.State := fun c => (y (e.symm c).1).state (e.symm c).2
    have hs : ∀ i, (y i).state = fun q => s (E.crossing i q) := fun i => funext fun q => by
      have h : e.symm (E.crossing i q) = ⟨i, q⟩ := (Equiv.symm_apply_eq _).2 rfl
      show _ = (fun z : Σ i, (Dc i).Crossing => (y z.1).state z.2) (e.symm (E.crossing i q))
      rw [h]
    have hl : ∀ i, ∃ ℓ : (Dc i).Circle (fun q => s (E.crossing i q)) → Bool,
        (⟨_, ℓ⟩ : EnhancedState (Dc i)) = y i := fun i => by
      rw [← hs i]
      exact ⟨(y i).label, rfl⟩
    choose ℓ hℓ using hl
    let ec := Equiv.ofBijective _ (E.circle_bijective s)
    refine ⟨⟨s, fun C => ℓ (ec.symm C).1 (ec.symm C).2⟩, funext fun i => (Eq.trans ?_ (hℓ i))⟩
    show (⟨_, _⟩ : EnhancedState (Dc i)) = ⟨_, _⟩
    congr 1
    funext C
    have h : ec.symm (E.circle s i C) = ⟨i, C⟩ := (Equiv.symm_apply_eq _).2 rfl
    exact congrArg (fun z : Σ i, (Dc i).Circle (fun q => s (E.crossing i q)) => ℓ z.1 z.2) h

/-- The bijection of the enhanced states. -/
noncomputable def enhancedEquiv : EnhancedState D ≃ ∀ i, EnhancedState (Dc i) :=
  Equiv.ofBijective _ E.parts_bijective

/-- The edge map at a crossing of a part is that of the part on its factor and the identity on the
others. -/
theorem edgeIncidence_eq (m Δ : Bool → Bool → Bool → ℤ) (i : Fin n) (q : (Dc i).Crossing)
    (x y : EnhancedState D) :
    edgeIncidence m Δ D (E.crossing i q) x y =
      if (∀ j, j ≠ i → E.parts x j = E.parts y j) then
        edgeIncidence m Δ (Dc i) q (E.parts x i) (E.parts y i) else 0 := by
  -- the labels through darts and loops of the parts
  have hd : ∀ (z : EnhancedState D) j d,
      (E.parts z j).label ((Dc j).dartCircle (E.parts z j).state d) =
        z.label (D.dartCircle z.state (E.dart j d)) := fun z j d =>
    congrArg z.label (E.circle_dartCircle z.state j d)
  have hl : ∀ (z : EnhancedState D) j l,
      (E.parts z j).label ((Dc j).loopCircle (E.parts z j).state l) =
        z.label (D.loopCircle z.state (E.loop ⟨j, l⟩)) := fun _ _ _ => rfl
  have hc : ∀ (z : EnhancedState D) (j : Fin n) (d d' : (Dc j).Dart),
      ((Dc j).dartCircle (E.parts z j).state d = (Dc j).dartCircle (E.parts z j).state d') ↔
        D.dartCircle z.state (E.dart j d) = D.dartCircle z.state (E.dart j d') :=
    fun z j d d' => (E.dartCircle_dart_eq_iff z.state j d d').symm
  have h0 : ∀ u, ((E.crossing i q, u) : D.Dart) = E.dart i (q, u) := fun _ => rfl
  have hiff : ((x.state (E.crossing i q) = false ∧
        y.state = Function.update x.state (E.crossing i q) true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (E.dart i (q, 0)) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (E.dart i (q, 2)) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)) ↔
      ((∀ j, j ≠ i → E.parts x j = E.parts y j) ∧
        (E.parts x i).state q = false ∧
        (E.parts y i).state = Function.update (E.parts x i).state q true ∧
        (∀ d : (Dc i).Dart,
          (Dc i).dartCircle (E.parts x i).state d ≠ (Dc i).dartCircle (E.parts x i).state (q, 0) →
          (Dc i).dartCircle (E.parts x i).state d ≠ (Dc i).dartCircle (E.parts x i).state (q, 2) →
          (E.parts y i).label ((Dc i).dartCircle (E.parts y i).state d) =
            (E.parts x i).label ((Dc i).dartCircle (E.parts x i).state d)) ∧
        ∀ l : Fin (Dc i).loops,
          (E.parts y i).label ((Dc i).loopCircle (E.parts y i).state l) =
            (E.parts x i).label ((Dc i).loopCircle (E.parts x i).state l))) := by
    simp only [hd, hl, ne_eq, hc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun j hj => ?_, h1, ?_, fun d => h3 (E.dart i d), fun l => h4 (E.loop ⟨i, l⟩)⟩
      · refine ((EnhancedState.eq_iff_label _ _).2 ⟨funext fun r => ?_, fun d => ?_, fun l => ?_⟩)
        · show x.state (E.crossing j r) = y.state (E.crossing j r)
          rw [h2, Function.update_of_ne fun h => hj (Sigma.mk.inj_iff.1
            (E.bijective.1 (a₁ := ⟨j, r⟩) (a₂ := ⟨i, q⟩) h)).1]
        · rw [hd, hd]
          exact (h3 _ (E.dartCircle_dart_ne _ hj _ _) (E.dartCircle_dart_ne _ hj _ _)).symm
        · rw [hl, hl]
          exact (h4 _).symm
      · funext r
        show y.state (E.crossing i r) = _
        rw [h2]
        exact congrFun (Function.update_comp_eq_of_injective x.state (E.strictMono i).injective
          q true) r
    · rintro ⟨h0, h1, h2, h3, h4⟩
      refine ⟨h1, funext fun c => ?_, fun d => ?_, fun l => ?_⟩
      · obtain ⟨⟨j, r⟩, rfl⟩ := E.bijective.2 c
        dsimp only
        by_cases hj : j = i
        · subst hj
          refine (congrFun h2 r).trans ?_
          exact (congrFun (Function.update_comp_eq_of_injective x.state
            (E.strictMono j).injective q true) r).symm
        · rw [Function.update_of_ne fun h => hj (Sigma.mk.inj_iff.1
            (E.bijective.1 (a₁ := ⟨j, r⟩) (a₂ := ⟨i, q⟩) h)).1]
          exact (congrFun (congrArg EnhancedState.state (h0 j hj)) r).symm
      · obtain ⟨⟨j, d⟩, rfl⟩ := E.dart_bijective.2 d
        by_cases hj : j = i
        · subst hj; exact h3 d
        · intro _ _
          have h := ((EnhancedState.eq_iff_label _ _).1 (h0 j hj)).2.1 d
          rw [hd, hd] at h
          exact h.symm
      · obtain ⟨⟨j, l⟩, rfl⟩ := E.loop.surjective l
        by_cases hj : j = i
        · subst hj; exact h4 l
        · exact (((EnhancedState.eq_iff_label _ _).1 (h0 j hj)).2.2 l).symm
  unfold edgeIncidence
  simp only [h0]
  by_cases hj : ∀ j, j ≠ i → E.parts x j = E.parts y j
  · rw [if_pos hj]
    refine if_congr (hiff.trans (and_iff_right hj)) ?_ rfl
    simp only [hd, ne_eq, hc]
  · rw [if_neg hj, if_neg fun h => hj (hiff.1 h).1]

end Decomposition

end PD

end Diagram
