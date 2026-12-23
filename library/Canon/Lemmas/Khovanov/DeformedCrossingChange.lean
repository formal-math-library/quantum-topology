/-
The deformed cube of a diagram with one crossing changed.
-/
import Canon.Khovanov.QuantumGrading
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.SkeinWrithe
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# A crossing change and the deformed cube

When the crossing `i` of a diagram `D` is changed, the state `s` of the new diagram smooths it as
the state `s` flipped at `i` smooths `D`.  So the deformed cube of the new diagram is that of `D`
flipped at `i`, and rescaled by `KhovanovB.CubeCommutes.changeFactor` the two deformed matrices
agree; the quantum degrees of corresponding generators differ by `2` or `4` in one direction.

## Main results

* `KhovanovB.crossingChangeGen`: the bijection of the enhanced states.
* `KhovanovB.changeFactor_mul_deformedMatrix_crossingChange`: the deformed matrices agree.
* `KhovanovB.changeChains`: the isomorphism of the chains that commutes with the deformed
  matrices when the coefficient at the changed crossing is a unit.
* `KhovanovB.quantumDegree_crossingChangeGen`: the change of the quantum degree.
* `Diagram.PD.weight_crossingChange`: with the sign at the changed crossing reversed the weights
  of the crossings stay.
-/

namespace KhovanovB

namespace CubeCommutes

section Relabel

variable {X A B A' B' : Type*} [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq A']
  [DecidableEq B']

omit [DecidableEq B] [DecidableEq B'] in
/-- The coefficient of an edge does not change when the circles at its two ends are renamed. -/
theorem edgeCoeff_map {f : X → A} {g : X → B} (φ : A → A') (hφ : Function.Injective φ)
    (ψ : B → B') (p q : X) (m Δ : Bool → Bool → Bool → ℤ) (ℓ : A' → Bool) (ℓ' : B' → Bool) :
    edgeCoeff (φ ∘ f) (ψ ∘ g) p q m Δ ℓ ℓ' = edgeCoeff f g p q m Δ (ℓ ∘ φ) (ℓ' ∘ ψ) := by
  simp only [edgeCoeff, Function.comp_apply, hφ.eq_iff, ne_eq]

end Relabel

section Congr

variable {n : ℕ} {X : Type*} [Fintype X] {Circ Circ' : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] {R : Type*} [CommRing R]

/-- A bijection of the circles of every state gives one of the enhanced states. -/
def renameGen (e : ∀ s, Circ' s ≃ Circ s) :
    (Σ s : Fin n → Bool, Circ' s → Bool) ≃ Σ s : Fin n → Bool, Circ s → Bool :=
  Equiv.sigmaCongrRight fun s => (e s).arrowCongr (Equiv.refl Bool)

/-- The deformed matrix does not change when the circles of the states are renamed. -/
theorem deformedMatrix_congr {circleOf : ∀ s, X → Circ s} {circleOf' : ∀ s, X → Circ' s}
    (p q : Fin n → X) (a : Fin n → R) (e : ∀ s, Circ' s ≃ Circ s)
    (h : ∀ s z, e s (circleOf' s z) = circleOf s z)
    (x y : Σ s : Fin n → Bool, Circ' s → Bool) :
    deformedMatrix circleOf' p q a x y =
      deformedMatrix circleOf p q a (renameGen e x) (renameGen e y) := by
  have key : ∀ (s t : Fin n → Bool) (c : Fin n) (ℓ : Circ' s → Bool) (ℓ' : Circ' t → Bool),
      edgeCoeff (circleOf' s) (circleOf' t) (p c) (q c) mulCoeff comulCoeff ℓ ℓ' =
        edgeCoeff (circleOf s) (circleOf t) (p c) (q c) mulCoeff comulCoeff
          (ℓ ∘ (e s).symm) (ℓ' ∘ (e t).symm) := by
    intro s t c ℓ ℓ'
    rw [← edgeCoeff_map (e s).symm (e s).symm.injective (e t).symm]
    congr <;> funext z <;> simp [← h]
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ'⟩ := y
  simp only [deformedMatrix_apply, deformedEntry, edgeEntry, reverseEntry, renameGen,
    Equiv.sigmaCongrRight_apply, key]
  rfl

end Congr

end CubeCommutes

end KhovanovB

namespace Diagram

namespace PD

open KhovanovB.CubeCommutes

variable (D : PD) (i : D.Crossing)

/-- Where `D` is flipped when the crossing `i` is changed. -/
def changeMask : D.State := fun k => decide (k = i)

/-- Smoothing the changed diagram in the state `s` is smoothing the diagram in the state flipped
at the changed crossing. -/
theorem smooth_crossingChange_flipState (s : D.State) :
    (D.crossingChange i).smooth s = D.smooth (flipState (D.changeMask i) s) := by
  funext d
  rw [D.smooth_crossingChange i s d]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [flipState_apply, changeMask]
  · simp [flipState_apply, changeMask, hk]

/-- The circles of a state of the changed diagram are those of the flipped state of the diagram. -/
def changeCircleEquiv (s : D.State) :
    (D.crossingChange i).Circle s ≃ D.Circle (flipState (D.changeMask i) s) :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun d => by
    unfold IsFirstOnCircle
    rw [smooth_crossingChange_flipState]
    rfl) (Equiv.refl _)

/-- The bijection of the circles keeps the circle of every arc. -/
theorem changeCircleEquiv_circleOf (s : D.State) (z : D.Edge) :
    D.changeCircleEquiv i s ((D.crossingChange i).circleOf s z) =
      D.circleOf (flipState (D.changeMask i) s) z := by
  rcases z with z | l
  · induction z using Quotient.inductionOn with
    | h d =>
      show Sum.inl _ = Sum.inl _
      refine congrArg Sum.inl (Subtype.ext ?_)
      show (D.crossingChange i).circleRoot s d = _
      unfold circleRoot
      rw [smooth_crossingChange_flipState]
      rfl
  · rfl

/-- A change of the crossing exchanges the components of the strands over and under at it and
keeps them at the other crossings. -/
theorem overComponent_sub_underComponent_crossingChange {R : Type*} [AddCommGroup R]
    (w : D.Component → R) (c : D.Crossing) :
    w ((D.crossingChange i).overComponent c) - w ((D.crossingChange i).underComponent c) =
      if c = i then w (D.underComponent c) - w (D.overComponent c)
      else w (D.overComponent c) - w (D.underComponent c) := by
  have h : (D.crossingChange i).oddOver c = if c = i then !D.oddOver c else D.oddOver c := rfl
  show w (D.componentOf (c, if (D.crossingChange i).oddOver c then 1 else 0)) -
      w (D.componentOf (c, if (D.crossingChange i).oddOver c then 0 else 1)) = _
  unfold overComponent underComponent
  rw [h]
  by_cases hc : c = i <;> cases D.oddOver c <;>
    simp (config := { decide := true }) [hc]

/-- With the sign at the changed crossing reversed, signs that change along an arc exactly when
the arc is over at both ends or under at both ends do so again. -/
theorem signs_crossingChange {s : D.Crossing → ℤˣ}
    (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (d : D.Dart) :
    Function.update s i (-s i) d.1 * Function.update s i (-s i) (D.edge d).1 =
      if (D.crossingChange i).isOver d = (D.crossingChange i).isOver (D.edge d) then -1 else 1 := by
  have h := hs d
  have e : ∀ d' : D.Dart,
      (D.crossingChange i).isOver d' = if d'.1 = i then !D.isOver d' else D.isOver d' :=
    fun _ => rfl
  rw [e, e, Function.update_apply, Function.update_apply]
  by_cases h1 : d.1 = i <;> by_cases h2 : (D.edge d).1 = i <;>
    cases hd : D.isOver d <;> cases he : D.isOver (D.edge d) <;>
    simp only [hd, he, h1, h2, if_true, if_false] at h ⊢ <;>
    simp [h]

/-- With the sign at the changed crossing reversed, the weight of every crossing stays. -/
theorem weight_crossingChange {R : Type*} [CommRing R] (s : D.Crossing → ℤˣ)
    (w : D.Component → R) (c : D.Crossing) :
    ((Function.update s i (-s i) c : ℤ) : R) *
        (w ((D.crossingChange i).overComponent c) - w ((D.crossingChange i).underComponent c)) =
      ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c)) := by
  rw [overComponent_sub_underComponent_crossingChange]
  by_cases hc : c = i
  · subst hc
    rw [Function.update_self, if_pos rfl, Units.val_neg, Int.cast_neg]
    ring
  · rw [Function.update_of_ne hc, if_neg hc]

end PD

end Diagram

namespace KhovanovB

open Diagram CubeCommutes

variable (D : PD) (i : D.Crossing)

/-- The enhanced states of the diagram with the crossing `i` changed are those of the diagram:
the smoothing at `i` is the other one, and every circle keeps its label. -/
def crossingChangeGen : EnhancedState (D.crossingChange i) ≃ EnhancedState D :=
  (EnhancedState.equivSigma (D.crossingChange i)).trans
    (((renameGen (Circ := fun s => D.Circle (flipState (D.changeMask i) s))
      (D.changeCircleEquiv i)).trans (flipGen (D.changeMask i))).trans
        (EnhancedState.equivSigma D).symm)

/-- The state of the corresponding enhanced state is the state flipped at the changed crossing. -/
theorem state_crossingChangeGen (x : EnhancedState (D.crossingChange i)) :
    (crossingChangeGen D i x).state = flipState (D.changeMask i) x.state :=
  rfl

/-- **The deformed matrix of a changed diagram.**  With the same coefficients `a` at the
crossings, the deformed matrix of the changed diagram is that of the diagram, rescaled by
`changeFactor`. -/
theorem changeFactor_mul_deformedMatrix_crossingChange {R : Type*} [CommRing R]
    (a : D.Crossing → R) (x y : EnhancedState (D.crossingChange i)) :
    changeFactor a i (crossingChangeGen D i x).state *
        deformedMatrix (D.crossingChange i).circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) a (EnhancedState.equivSigma _ x)
          (EnhancedState.equivSigma _ y) =
      deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a
          (EnhancedState.equivSigma _ (crossingChangeGen D i x))
          (EnhancedState.equivSigma _ (crossingChangeGen D i y)) *
        changeFactor a i (crossingChangeGen D i y).state := by
  have h := changeFactor_mul_deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) a (i := i) (b := D.changeMask i) (fun _ => rfl)
    (renameGen (D.changeCircleEquiv i) (EnhancedState.equivSigma _ x))
    (renameGen (D.changeCircleEquiv i) (EnhancedState.equivSigma _ y))
  have e := deformedMatrix_congr (circleOf' := (D.crossingChange i).circleOf)
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a (D.changeCircleEquiv i)
    (D.changeCircleEquiv_circleOf i) (EnhancedState.equivSigma _ x) (EnhancedState.equivSigma _ y)
  exact (congrArg (changeFactor a i (crossingChangeGen D i x).state * ·) e).trans h

/-- Corresponding enhanced states have the same internal degree. -/
theorem pDegree_crossingChangeGen (x : EnhancedState (D.crossingChange i)) :
    (crossingChangeGen D i x).pDegree = x.pDegree := by
  have key : ∀ v, (Finset.univ.filter fun C => (crossingChangeGen D i x).label C = v).card =
      (Finset.univ.filter fun C => x.label C = v).card := fun v => by
    let e : (D.crossingChange i).Circle x.state ≃ D.Circle (crossingChangeGen D i x).state :=
      D.changeCircleEquiv i x.state
    refine (Finset.card_equiv e fun C => ?_).symm
    have h : (crossingChangeGen D i x).label (e C) = x.label C :=
      congrArg x.label (e.symm_apply_apply C)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  simp only [EnhancedState.pDegree, key]

/-- Where the coefficient at the changed crossing is a unit, so is every factor of the
rescaling. -/
theorem isUnit_changeFactor {n : ℕ} {R : Type*} [CommRing R] {a : Fin n → R} {i : Fin n}
    (ha : IsUnit (a i)) (s : Fin n → Bool) : IsUnit (changeFactor a i s) := by
  unfold changeFactor
  refine (IsUnit.pow _ isUnit_one.neg).mul ?_
  split_ifs
  · exact ha
  · exact isUnit_one

/-- The isomorphism of the chains of a diagram with those of the diagram with the crossing `i`
changed, for a unit coefficient at `i`: transported along `crossingChangeGen` and rescaled by
`changeFactor`. -/
noncomputable def changeChains {R : Type*} [CommRing R] {a : D.Crossing → R} (ha : IsUnit (a i)) :
    (EnhancedState D → R) ≃ₗ[R] (EnhancedState (D.crossingChange i) → R) :=
  (LinearEquiv.funCongrLeft R R (crossingChangeGen D i)).trans
    (LinearEquiv.piCongrRight fun x =>
      LinearEquiv.smulOfUnit (isUnit_changeFactor ha (crossingChangeGen D i x).state).unit)

/-- The value of `changeChains` at an enhanced state. -/
theorem changeChains_apply {R : Type*} [CommRing R] {a : D.Crossing → R} (ha : IsUnit (a i))
    (v : EnhancedState D → R) (x : EnhancedState (D.crossingChange i)) :
    changeChains D i ha v x =
      changeFactor a i (crossingChangeGen D i x).state * v (crossingChangeGen D i x) :=
  rfl

/-- `changeChains` carries the deformed matrix of the diagram to that of the changed diagram. -/
theorem changeChains_vecMul {R : Type*} [CommRing R] {a : D.Crossing → R} (ha : IsUnit (a i))
    (v : EnhancedState D → R) :
    changeChains D i ha (Matrix.vecMul v (Matrix.of fun x y =>
        deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a
          (EnhancedState.equivSigma _ x) (EnhancedState.equivSigma _ y))) =
      Matrix.vecMul (changeChains D i ha v) (Matrix.of fun x y =>
        deformedMatrix (D.crossingChange i).circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) a (EnhancedState.equivSigma _ x)
          (EnhancedState.equivSigma _ y)) := by
  funext y
  rw [changeChains_apply]
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum, changeChains_apply]
  rw [← (crossingChangeGen D i).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination -(v (crossingChangeGen D i x)) *
    changeFactor_mul_deformedMatrix_crossingChange D i a x y

/-- **The shift of the quantum degree.**  Changing a positive crossing lowers the quantum degree
of corresponding enhanced states by `2` or `4`, changing a negative crossing raises it by `2` or
`4`. -/
theorem quantumDegree_crossingChangeGen (o : D.Orientation)
    (x : EnhancedState (D.crossingChange i)) :
    x.quantumDegree (o.crossingChange i) =
      (crossingChangeGen D i x).quantumDegree o + (if x.state i = true then 1 else -1) -
        3 * D.sign o i := by
  -- the sum of the two counts changes at `i` alone
  have key : ∀ (f g : D.Crossing → ℤ), (∀ c, c ≠ i → f c = g c) →
      ∑ c, f c - ∑ c, g c = f i - g i := fun f g h => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single i (fun c _ hc => sub_eq_zero.2 (h c hc))
      fun hi => absurd (Finset.mem_univ i) hi
  have hfl : ∀ c, (crossingChangeGen D i x).state c = if c = i then !x.state c else x.state c :=
    fun c => by
      rw [state_crossingChangeGen]
      show xor (x.state c) (decide (c = i)) = _
      by_cases hc : c = i <;> simp [hc]
  have hs : D.sign o i = 1 ∨ D.sign o i = -1 := by
    unfold PD.sign
    split_ifs <;> simp
  have h1 := key (fun c => if x.state c = true then 1 else 0)
    (fun c => if (crossingChangeGen D i x).state c = true then 1 else 0)
    fun c hc => by rw [hfl c, if_neg hc]
  have h2 := fun v : ℤ => key
    (fun c => if (D.crossingChange i).sign (o.crossingChange i) c = v then 1 else 0)
    (fun c => if D.sign o c = v then 1 else 0)
    fun c hc => by rw [PD.sign_crossingChange_of_ne D o hc]
  simp only [Finset.sum_boole, hfl i, if_true] at h1
  -- the counts, over the crossings of the diagram they belong to
  have e1 : ((Finset.univ.filter fun c : (D.crossingChange i).Crossing => x.state c = true).card :
      ℤ) - (Finset.univ.filter fun c => (crossingChangeGen D i x).state c = true).card = _ := h1
  have e2 : ∀ v : ℤ, ((Finset.univ.filter fun c : (D.crossingChange i).Crossing =>
      (D.crossingChange i).sign (o.crossingChange i) c = v).card : ℤ) -
        (Finset.univ.filter fun c => D.sign o c = v).card = _ :=
    fun v => by
      have h := h2 v
      simp only [Finset.sum_boole, PD.sign_crossingChange_self] at h
      exact h
  have e3 := e2 1
  have e4 := e2 (-1)
  have hp := pDegree_crossingChangeGen D i x
  simp only [EnhancedState.quantumDegree, EnhancedState.homologicalDegree]
  rcases hs with hs | hs <;> rw [hs] at e3 e4 ⊢ <;> cases hx : x.state i <;>
    simp [hx] at e1 e3 e4 ⊢ <;> linarith

end KhovanovB
