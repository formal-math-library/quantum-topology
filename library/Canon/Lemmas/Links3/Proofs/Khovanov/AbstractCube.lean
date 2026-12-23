import Canon.Lemmas.Khovanov.TangencySquare
import Canon.Lemmas.Khovanov.Torsion.CubeSaddle

/-!
# Khovanov's differential and saddles on abstract cubes

The proof about torsion in connected sums writes Khovanov's differential and the map of a saddle
as integer matrices for cubes of circles that are given abstractly.  For the cube of smoothings of
a link diagram the first one is the official matrix of the differential, and for the cubes of the
two smoothings of a crossing the second one is the official map of a saddle.

## Main results

* `Published3.Links.AbstractCube.khovanovMatrix_equivSigma`: the differential.
* `Published3.Links.AbstractCube.saddleMap_single`: the map of a saddle.
-/

namespace Published3.Links.AbstractCube

open Diagram KhovanovB

/-- **The matrix of Khovanov's differential.**  For the cube of smoothings of a link diagram, with
the two strands at each crossing, the entry at two enhanced states is the coefficient with which
the second one occurs in the differential of the first one. -/
theorem khovanovMatrix_equivSigma (D : PD) (x y : EnhancedState D) :
    CubeCommutes.khovanovMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (EnhancedState.equivSigma D y) (EnhancedState.equivSigma D x) =
      differentialCoeff D x y :=
  (incidence_eq_planarCube D.isPlanar y x).symm

variable (D : PD) (c : D.Crossing)

/-- The enhanced states of the diagram `D` smoothed at `c` are the states of the other crossings
with labels on the circles that `D` has when `c` carries this smoothing. -/
noncomputable def smoothedEquiv (e : Bool) :
    (Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (D.insertState c e s) → Bool) ≃
      EnhancedState (D.resolve c e) :=
  Equiv.ofBijective (fun x => EnhancedState.restrict ⟨D.insertState c e x.1, x.2⟩ c e) <| by
    constructor
    · rintro ⟨s, l⟩ ⟨t, m⟩ h
      have h' := congrArg EnhancedState.lift h
      dsimp only at h'
      rw [EnhancedState.lift_restrict _ (D.insertState_self c e s),
        EnhancedState.lift_restrict _ (D.insertState_self c e t)] at h'
      obtain rfl : s = t := (D.insertState_comp_skip c e s).symm.trans <|
        (congrArg (fun S : EnhancedState D => fun i => S.state (PD.skip c i)) h').trans
          (D.insertState_comp_skip c e t)
      exact congrArg (Sigma.mk s) (eq_of_heq (EnhancedState.mk.inj h').2)
    · intro x
      obtain ⟨⟨s, l⟩, hS⟩ := exists_isResolveLift x
      obtain rfl : s = D.insertState c e x.state := hS.1
      exact ⟨⟨x.state, l⟩, ((isResolveLift_iff _ _).1 hS).2⟩

/-- The lift of an enhanced state of the smoothed diagram to an enhanced state of `D`. -/
theorem lift_smoothedEquiv (e : Bool)
    (x : Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (D.insertState c e s) → Bool) :
    (smoothedEquiv D c e x).lift = ⟨D.insertState c e x.1, x.2⟩ :=
  EnhancedState.lift_restrict _ (D.insertState_self c e x.1)

/-- The states of `D` that two states of the other crossings give with the two smoothings of `c`
are joined by an edge that changes `c` exactly when the states are equal. -/
theorem insertState_true_eq_iff (s t : Fin (D.numCrossings - 1) → Bool) :
    D.insertState c true t = Function.update (D.insertState c false s) c true ↔ t = s := by
  constructor
  · intro h
    funext k
    exact (D.insertState_skip c true t k).symm.trans ((congrFun h (PD.skip c k)).trans
      ((Function.update_of_ne (PD.skip_ne c k) _ _).trans (D.insertState_skip c false s k)))
  · rintro rfl
    exact D.insertState_of_skip c true _ (Function.update_self _ _ _) t fun k =>
      (Function.update_of_ne (PD.skip_ne c k) _ _).trans (D.insertState_skip c false t k)

/-- **The map of a saddle.**  The two smoothings of the crossing `c` of a link diagram `D` have the
same other crossings, and their cubes are families of circles of `D`.  The entry of the official
map of the saddle at two enhanced states is the entry of the matrix of the saddle between the two
cubes, for the two strands at `c`. -/
theorem saddleMap_single (R : Type*) [CommRing R]
    (x : Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (D.insertState c false s) → Bool)
    (y : Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (D.insertState c true s) → Bool) :
    saddleMap R D c (Pi.single (smoothedEquiv D c false x) 1) (smoothedEquiv D c true y) =
      (CubeCommutes.saddle (fun s => D.circleOf (D.insertState c false s))
        (fun s => D.circleOf (D.insertState c true s)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) x y :
          R) := by
  rw [saddleMap_apply, Finset.sum_eq_single (smoothedEquiv D c false x)
    (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, lift_smoothedEquiv,
    lift_smoothedEquiv, edgeIncidence_eq_edgeEntry D.isPlanar]
  exact congrArg (Int.cast : ℤ → R) <| if_congr
    ((and_iff_right (D.insertState_self c false x.1)).trans
      (insertState_true_eq_iff D c x.1 y.1)) rfl rfl

end Published3.Links.AbstractCube
