import Canon.Lemmas.Links2.Proofs.VertexModel.Operator

/-!
# Regular vertex models

A vertex model of the proofs is regular if it obeys the local moves of regular isotopy, written as
equations between its weights. Officially it is regular if the operators of the two sides of each
Turaev move of framed tangles agree. The lists of moves differ: that a strand passes a minimum
follows from the other moves.

## Main results

* `Published2.Links.VertexModel.isRegular_equiv_iff`: the two conditions agree.
-/

noncomputable section

open Canon.UnorientedSlicedTangle

universe u v

namespace Published2.Links.VertexModel

variable {R : Type u} [CommRing R] {L : Type v} [Fintype L] {V : Canon.VertexModel R L}

/-- Two functionals in different variables commute. -/
private theorem functional_comm (φ ψ : (L → L → R) →ₗ[R] R) (K : L → L → L → L → R) :
    φ (fun a b => ψ (K a b)) = ψ fun c d => φ fun a b => K a b c d := by
  classical
  have key : ∀ (φ : (L → L → R) →ₗ[R] R) (g : L → L → R),
      φ g = ∑ i : L × L, g i.1 i.2 * φ (Pi.single i.1 (Pi.single i.2 1)) := by
    intro φ g
    conv_lhs => rw [show g = ∑ i : L × L, g i.1 i.2 • Pi.single i.1 (Pi.single i.2 1) by
      funext a b
      simp [Fintype.sum_prod_type, Pi.single_apply, ite_apply, Finset.sum_apply]]
    simp [map_sum]
  rw [key φ, key ψ]
  simp only [key ψ (K _ _), key φ (fun a b => K a b _ _), Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A strand passes a minimum if it passes a maximum. -/
private theorem slideCup_of (zigzagLeft : ∀ (g : L → R) x, (V.cap fun p r => V.cup r x * g p) = g x)
    (zigzagRight : ∀ (g : L → R) x, (V.cap fun q r => V.cup x q * g r) = g x)
    (crossingPair : ∀ o (f : L → L → R), V.cross (!o) (V.cross o f) = f)
    (slideCap : ∀ o (f : L → L → L → R) x,
      (V.cap fun p q => V.cross o (fun b c => V.cross o (fun a b' => f a b' c) p b) q x) =
        V.cap fun q r => f x q r) (o : Bool) (g : L → R) (p q s : L) :
    V.cross o (fun b c => V.cross o (fun a b' => V.cup b' c * g a) p b) q s = V.cup p q * g s := by
  have pair : ∀ f : L → L → R, V.cross o (V.cross (!o) f) = f := fun f => by
    simpa using crossingPair (!o) f
  have smul : ∀ (r : R) (f : L → L → R) a b,
      V.cross o (fun a b => r * f a b) a b = r * V.cross o f a b := fun r f a b =>
    congrFun (congrFun (map_smul (V.cross o) r f) a) b
  have inner : ∀ b c,
      (V.cap fun t r => V.cup p t * V.cross o (fun a b' => V.cup b' c * g a) r b) =
        V.cross (!o) (fun t r => V.cup p t * g r) b c := by
    intro b c
    have h := slideCap o (fun x y z => V.cup z c * V.cross (!o) (fun t r => V.cup p t * g r) x y) b
    rw [zigzagLeft] at h
    rw [← h]
    simp only [smul, pair, mul_left_comm _ (V.cup p _)]
  rw [← zigzagRight fun r =>
    V.cross o (fun b c => V.cross o (fun a b' => V.cup b' c * g a) r b) q s]
  refine (congrArg V.cap (funext fun t => funext fun r => (smul (V.cup p t) _ q s).symm)).trans ?_
  refine (functional_comm V.cap ((LinearMap.proj s).comp ((LinearMap.proj q).comp (V.cross o)))
    fun t r b c => V.cup p t * V.cross o (fun a b' => V.cup b' c * g a) r b).trans ?_
  simp only [inner]
  exact congrFun (congrFun (pair fun t r => V.cup p t * g r) q) s

variable (V) in
/-- **Regular vertex models.** For every finite set of labels, a vertex model of the proofs obeys
the local moves of regular isotopy exactly if the official vertex model with the same weights is
regular. -/
theorem isRegular_equiv_iff [DecidableEq L] : (equiv V).IsRegular ↔ V.IsRegular := by
  have curl₁ := operator_eq_iff V (n := 1) (m := 1)
    (w := [⟨1, .cup, 0⟩, ⟨0, .crossing true, 1⟩, ⟨1, .cap, 0⟩])
    (w' := [⟨0, .cup, 1⟩, ⟨1, .crossing true, 0⟩, ⟨0, .cap, 1⟩])
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  have curl₂ := operator_eq_iff V (n := 1) (m := 1)
    (w := [⟨1, .cup, 0⟩, ⟨0, .crossing false, 1⟩, ⟨1, .cap, 0⟩])
    (w' := [⟨0, .cup, 1⟩, ⟨1, .crossing false, 0⟩, ⟨0, .cap, 1⟩])
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  have pair₁ := operator_eq_iff V (n := 2) (m := 2) (w' := [])
    (w := [⟨0, .crossing false, 0⟩, ⟨0, .crossing true, 0⟩]) ⟨rfl, rfl, rfl⟩ rfl
  have pair₂ := operator_eq_iff V (n := 2) (m := 2) (w' := [])
    (w := [⟨0, .crossing true, 0⟩, ⟨0, .crossing false, 0⟩]) ⟨rfl, rfl, rfl⟩ rfl
  have triangle := operator_eq_iff V (n := 3) (m := 3)
    (w := [⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩])
    (w' := [⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩])
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  have zigzag₁ := operator_eq_iff V (n := 1) (m := 1) (w' := [])
    (w := [⟨1, .cup, 0⟩, ⟨0, .cap, 1⟩]) ⟨rfl, rfl, rfl⟩ rfl
  have zigzag₂ := operator_eq_iff V (n := 1) (m := 1) (w' := [])
    (w := [⟨0, .cup, 1⟩, ⟨1, .cap, 0⟩]) ⟨rfl, rfl, rfl⟩ rfl
  have slide₁ := operator_eq_iff V (n := 3) (m := 1)
    (w := [⟨0, .crossing true, 1⟩, ⟨1, .cap, 0⟩])
    (w' := [⟨1, .crossing false, 0⟩, ⟨0, .cap, 1⟩]) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have slide₂ := operator_eq_iff V (n := 3) (m := 1)
    (w := [⟨0, .crossing false, 1⟩, ⟨1, .cap, 0⟩])
    (w' := [⟨1, .crossing true, 0⟩, ⟨0, .cap, 1⟩]) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have one : ∀ {P : List L → Prop}, (∀ x, P [x]) → ∀ u, u.length = 1 → P u := fun H u hu => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hu
    exact H x
  have two : ∀ {P : List L → Prop}, (∀ p q, P [p, q]) → ∀ u, u.length = 2 → P u := fun H u hu => by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hu
    exact H p q
  constructor
  · intro h
    have zigzagLeft : ∀ (g : L → R) x, (V.cap fun p r => V.cup r x * g p) = g x := fun g x =>
      zigzag₁.1 h.move_four.1 (fun | [a] => g a | _ => 0) [x] rfl
    have zigzagRight : ∀ (g : L → R) x, (V.cap fun q r => V.cup x q * g r) = g x := fun g x =>
      zigzag₂.1 h.move_four.2 (fun | [a] => g a | _ => 0) [x] rfl
    have crossingPair : ∀ o (f : L → L → R), V.cross (!o) (V.cross o f) = f := by
      rintro (_ | _) f <;> funext p q
      · exact pair₁.1 h.move_two.1 (fun | [a, b] => f a b | _ => 0) [p, q] rfl
      · exact pair₂.1 h.move_two.2 (fun | [a, b] => f a b | _ => 0) [p, q] rfl
    have slide : ∀ o (f : L → L → L → R) x,
        (V.cap fun q r => V.cross o (fun a b => f a b r) x q) =
          V.cap fun p q => V.cross (!o) (fun b c => f p b c) q x := by
      rintro (_ | _) f x
      · exact slide₂.1 h.move_five' (fun | [a, b, c] => f a b c | _ => 0) [x] rfl
      · exact slide₁.1 h.move_five (fun | [a, b, c] => f a b c | _ => 0) [x] rfl
    have slideCap : ∀ o (f : L → L → L → R) x,
        (V.cap fun p q => V.cross o (fun b c => V.cross o (fun a b' => f a b' c) p b) q x) =
          V.cap fun q r => f x q r := by
      intro o f x
      have := slide (!o) (fun p b c => V.cross o (fun a b' => f a b' c) p b) x
      rw [Bool.not_not] at this
      rw [← this]
      exact congrArg V.cap (funext fun q => funext fun r =>
        congrFun (congrFun (crossingPair o fun a b => f a b r) x) q)
    exact
      { zigzagLeft, zigzagRight, crossingPair, slideCap
        slideCup := slideCup_of zigzagLeft zigzagRight crossingPair slideCap
        triangle := fun f p q s =>
          triangle.1 h.move_three (fun | [a, b, c] => f a b c | _ => 0) [p, q, s] rfl
        curl := by
          rintro (_ | _) g x
          · exact curl₂.1 h.move_one.2 (fun | [a] => g a | _ => 0) [x] rfl
          · exact curl₁.1 h.move_one.1 (fun | [a] => g a | _ => 0) [x] rfl }
  · intro h
    have slide : ∀ o (f : L → L → L → R) x,
        (V.cap fun q r => V.cross o (fun a b => f a b r) x q) =
          V.cap fun p q => V.cross (!o) (fun b c => f p b c) q x := by
      intro o f x
      rw [← h.slideCap (!o) (fun p b c => V.cross o (fun a b' => f a b' c) p b) x]
      refine congrArg V.cap (funext fun p => funext fun q => congrArg (V.cross (!o) · q x) ?_)
      exact funext fun b => funext fun c =>
        congrFun (congrFun (h.crossingPair o fun a b' => f a b' c) p) b
    exact
      { move_one := ⟨curl₁.2 fun f => one (h.curl true fun a => f [a]),
          curl₂.2 fun f => one (h.curl false fun a => f [a])⟩
        move_two := ⟨pair₁.2 fun f => two fun p q =>
            congrFun (congrFun (h.crossingPair false fun a b => f [a, b]) p) q,
          pair₂.2 fun f => two fun p q =>
            congrFun (congrFun (h.crossingPair true fun a b => f [a, b]) p) q⟩
        move_three := triangle.2 fun f u hu => by
          obtain ⟨p, q, s, rfl⟩ := List.length_eq_three.1 hu
          exact h.triangle (fun a b c => f [a, b, c]) p q s
        move_four := ⟨zigzag₁.2 fun f => one (h.zigzagLeft fun a => f [a]),
          zigzag₂.2 fun f => one (h.zigzagRight fun a => f [a])⟩
        move_five := slide₁.2 fun f => one (slide true fun a b c => f [a, b, c])
        move_five' := slide₂.2 fun f => one (slide false fun a b c => f [a, b, c]) }

end Published2.Links.VertexModel
