import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Proofs.Khovanov.MirrorPairing

/-!
# Isotopies of mirror images

A chain of the mirror image of a link diagram is a functional on the chains of the diagram.  An
isotopy of diagrams is also one of their mirror images, and its two chain maps keep the values of
functionals, up to the sign of the permutation of the crossings.

## Main definitions

* `Published3.Khovanov.CodeIsotopy.mirror`: the isotopy of the mirror images.

## Main results

* `Published3.Khovanov.symm_mirrorDual_isotopyMap`: the values of functionals.
-/

noncomputable section

namespace KhovanovB

open CubeRelabel Diagram

variable {D D' : PD}

/-- The signs of a smoothing and of the opposite smoothing when the crossings are reordered. -/
theorem mirrorSign_relabelState (π : D.Crossing ≃ D'.Crossing) (s : D.State) :
    mirrorSign (D := D') (relabelState π s) * reorderSign π (fun c => !s c) * reorderSign π s =
      reorderSign π (fun _ => true) * mirrorSign s := by
  suffices H : ∀ B : Finset D.Crossing, mirrorSign (D := D')
        (relabelState π fun c => decide (c ∈ B)) * reorderSign π (fun c => !decide (c ∈ B)) *
          reorderSign π (fun c => decide (c ∈ B)) =
      reorderSign π (fun _ => true) * mirrorSign (D := D) fun c => decide (c ∈ B) by
    simpa using H (Finset.univ.filter fun c => s c = true)
  intro B
  induction B using Finset.induction_on with
  | empty => simp [mirrorSign, reorderSign, inversions, relabelState]
  | insert c B hc ih =>
    set t : D.State := fun c => decide (c ∈ B)
    set t' : D.State := Function.update t c true
    have hs : (fun k : D.Crossing => decide (k ∈ insert c B)) = t' := by
      funext k
      by_cases h : k = c <;> simp [t, t', h]
    have hs' : (fun k : D.Crossing => !decide (k ∈ insert c B)) = fun k => !t' k :=
      funext fun k => congrArg (!·) (congrFun hs k)
    have ht : t c = false := decide_eq_false hc
    have hu : (fun k => !t k) = Function.update (fun k => !t' k : D.State) c true := by
      funext k
      by_cases h : k = c <;> simp [t', h, ht]
    have h₁ : edgeSign (D := D) (fun k => !t' k) c = mirrorSign t * mirrorSign t' * edgeSign t c :=
      edgeSign_mirror ht
    have h₂ : edgeSign (D := D') (relabelState π fun k => !t' k) (π c) =
        mirrorSign (D := D') (relabelState π t) * mirrorSign (D := D') (relabelState π t') *
          edgeSign (D := D') (relabelState π t) (π c) := by
      have h := edgeSign_mirror (D := D') (s := relabelState π t) (c := π c) (by simpa using ht)
      rwa [← relabelState_update] at h
    have h₃ : reorderSign π (fun k => !t k) = reorderSign π (fun k => !t' k) *
        edgeSign (D := D) (fun k => !t' k) c *
          edgeSign (D := D') (relabelState π fun k => !t' k) (π c) := by
      rw [hu]
      exact reorderSign_update π _ c (by simp [t'])
    have h₄ : reorderSign π t' = reorderSign π t * edgeSign t c *
        edgeSign (D := D') (relabelState π t) (π c) := reorderSign_update π t c ht
    have hm := mirrorSign_mul_self t
    have hm' := mirrorSign_mul_self t'
    have hM := mirrorSign_mul_self (D := D') (relabelState π t)
    change _ * reorderSign π (fun k => !t k) * _ = _ at ih
    rw [h₃, h₁, h₂] at ih
    rw [hs, hs', h₄]
    generalize mirrorSign t = m, mirrorSign t' = m', mirrorSign (D := D') (relabelState π t) = M,
      mirrorSign (D := D') (relabelState π t') = M', reorderSign π t = r, edgeSign t c = e,
      edgeSign (D := D') (relabelState π t) (π c) = e' at *
    linear_combination m * m' * ih - M' * reorderSign π (fun k => !t' k) * r * e * e' *
      (hM + M ^ 2 * hm + M ^ 2 * m ^ 2 * hm') + reorderSign π (fun _ => true) * m' * hm

end KhovanovB

namespace Published3.Khovanov

open Diagram KhovanovB CubeRelabel Published3.Links

universe u

variable {R : Type u} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')

/-- An isotopy of diagrams, as an isotopy of their mirror images. -/
def CodeIsotopy.mirror : CodeIsotopy D.mirror D'.mirror where
  crossing := φ.crossing
  turn := φ.turn
  loop := φ.loop
  edge_eq := φ.edge_eq
  isOver_eq c i := congrArg (!·) (φ.isOver_eq c i)

/-- It carries mirror images of enhanced states to mirror images. -/
theorem CodeIsotopy.mirror_carries {S : EnhancedState D} {T : EnhancedState D'}
    (h : φ.Carries S T) : φ.mirror.Carries (mirrorState S) (mirrorState T) :=
  ⟨fun c => congrArg (!·) (h.1 c), fun c i => (mirrorState_label_dartCircle T _).trans
    ((congrArg (!·) (h.2.1 c i)).trans (mirrorState_label_dartCircle S (c, i)).symm),
    fun l => congrArg (!·) (h.2.2 l)⟩

/-- **The pairing** of chains with those of the mirror image is kept by an isotopy, up to the sign
of the permutation of the crossings. -/
theorem symm_mirrorDual_isotopyMap (u : EnhancedState D.mirror → R) (z : EnhancedState D → R) :
    (mirrorDual R D').symm (isotopyMap R φ.mirror u) (isotopyMap R φ z) =
      reorderSign φ.crossing (fun _ => true) * (mirrorDual R D).symm u z := by
  rw [MirrorPairing.symm_mirrorDual_eq_sum, MirrorPairing.symm_mirrorDual_eq_sum, Finset.mul_sum,
    ← φ.carry.sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (mirrorSign (φ.carry S).state * reorderSign φ.mirror.crossing (mirrorState S).state *
      reorderSign φ.crossing S.state : R) = reorderSign φ.crossing (fun _ => true) *
        mirrorSign S.state := by
    exact_mod_cast congrArg (Int.cast (R := R)) (mirrorSign_relabelState φ.crossing S.state)
  rw [isotopyMap_apply_carry, IsotopyMap.isotopyMap_apply (φ.mirror_carries (φ.carries_carry S))]
  linear_combination u (mirrorState S) * z S * h

end Published3.Khovanov
