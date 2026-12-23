/-
The images of the all-x oriented resolution under the maps of the Reidemeister moves.
-/
import Canon.Khovanov.CircleTensor
import Canon.Khovanov.DifferentialComponent
import Canon.Khovanov.SplitOff
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The oriented resolution under the Reidemeister moves

Lee's maps for the Reidemeister moves and the maps of relabellings, evaluated at the basis vector
of the oriented resolution with every circle labelled `x`.

* A relabelling carries the enhanced state to that of the relabelled diagram.
* At a second move whose new crossing `b` is negative and `a` is positive, the inclusion of the
  chains of the old diagram carries it to that of the new one, and the correction term vanishes
  because the state is a cycle at `a`.
* At a positive curl it is the old one tensor `x`, and its differential vanishes.
* An identification of chains that keeps degree carries it to that of the other diagram when the
  oriented resolutions correspond and have equally many circles, as at a third move.

## Main results

* `KhovanovB.resolveIncl_single_allX`: the inclusion of a smoothing, at all labels `x`.
* `KhovanovB.reidemeisterII_image_allX`: Lee's map at a second move.
* `KhovanovB.single_allX_eq_circleTensor`: the oriented resolution at a positive curl.
* `KhovanovB.eq_allX_of_qDegree_eq`: all labels are `x` in the least degree of a state.
* `KhovanovB.isoEquiv_allX_seifertResolution`: relabellings.
-/

namespace KhovanovB

open Diagram TensorProduct

universe u

variable {D : PD}

/-- The inclusion of the chains of a smoothing sends the all-`x` enhanced state of the restricted
state to the all-`x` enhanced state. -/
theorem resolveIncl_single_allX (R : Type u) [CommRing R] {c : D.Crossing} {e : Bool}
    {s : D.State} (hs : s c = e) {t : (D.resolve c e).State} (ht : ∀ k, t k = s (PD.skip c k))
    (r : R) :
    resolveIncl R D c e (Pi.single ⟨t, fun _ => true⟩ r) = Pi.single ⟨s, fun _ => true⟩ r := by
  obtain rfl : t = fun k => s (PD.skip c k) := funext ht
  have h := EnhancedState.lift_restrict (⟨s, fun _ => true⟩ : EnhancedState D) hs
  rw [resolveIncl_single]
  exact congrArg (fun x => Pi.single (M := fun _ => R) x r) h

/-- An enhanced state with all labels `x` in which every crossing with the 0-smoothing joins two
circles is killed by the component of the differential at each crossing. -/
theorem differentialComponent_single_eq_zero (R : Type u) [CommRing R] {x : EnhancedState D}
    (hl : ∀ C, x.label C = true)
    (hne : ∀ c, x.state c = false → D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2))
    (c : D.Crossing) (r : R) : differentialComponent R D c (Pi.single x r) = 0 := by
  funext y
  rw [differentialComponent_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = x
  · simp [hz, incidence_eq_zero_of_label_true hl hne]
  · rw [Pi.single_eq_of_ne hz, zero_mul]

/-- **The second move.**  Let `b` be the crossing `0`, negative, and `a` the crossing `1`,
positive, of an oriented planar diagram, and let `D` be the diagram with `b` smoothed by `1` and
`a` by `0`, oriented alike.  Then Lee's map `z ↦ ι z - t (κ (ι z))` sends the oriented
resolution of `D` with all labels `x` to that of the diagram with the two crossings, for any
linear map `t`. -/
theorem reidemeisterII_image_allX (R : Type u) [CommRing R] (hD : D.IsPlanar) (b a : D.Crossing)
    (hb : (b : ℕ) = 0) (ha : (a : ℕ) = 1) (a' : (D.resolve b true).Crossing) (ha' : (a' : ℕ) = 0)
    (o' : D.Orientation) (o : ((D.resolve b true).resolve a' false).Orientation)
    (ho : ∀ (k : ((D.resolve b true).resolve a' false).Crossing) (k' : D.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r))
    (hsb : D.sign o' b = -1) (hsa : D.sign o' a = 1)
    (t : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R)) :
    resolveIncl R D b true (resolveIncl R (D.resolve b true) a' false
        (Pi.single ⟨((D.resolve b true).resolve a' false).seifertResolution o, fun _ => true⟩ 1)) -
      t (differentialComponent R D a (resolveIncl R D b true
        (resolveIncl R (D.resolve b true) a' false
          (Pi.single ⟨((D.resolve b true).resolve a' false).seifertResolution o,
            fun _ => true⟩ 1)))) =
      Pi.single ⟨D.seifertResolution o', fun _ => true⟩ 1 := by
  have hskipa : PD.skip b a' = a :=
    Fin.ext (((PD.skip_val b a').trans (if_neg (by omega))).trans (by omega))
  have h1 : resolveIncl R (D.resolve b true) a' false
      (Pi.single ⟨((D.resolve b true).resolve a' false).seifertResolution o, fun _ => true⟩ 1) =
      Pi.single ⟨fun k => D.seifertResolution o' (PD.skip b k), fun _ => true⟩ 1 := by
    refine resolveIncl_single_allX R ?_ (fun k => ?_) 1
    · show D.seifertResolution o' (PD.skip b a') = false
      rw [hskipa]
      simp [PD.seifertResolution, hsa]
    · have hk₁ : ((PD.skip a' k : (D.resolve b true).Crossing) : ℕ) = k + 1 :=
        (PD.skip_val a' k).trans (if_neg (by omega))
      have hk : ((PD.skip b (PD.skip a' k) : D.Crossing) : ℕ) = k + 2 :=
        ((PD.skip_val b (PD.skip a' k)).trans (if_neg (by omega))).trans (congrArg (· + 1) hk₁)
      have hsign : ((D.resolve b true).resolve a' false).sign o k =
          D.sign o' (PD.skip b (PD.skip a' k)) := by
        have hover : ((D.resolve b true).resolve a' false).oddOver k =
            D.oddOver (PD.skip b (PD.skip a' k)) := rfl
        unfold PD.sign
        rw [hover, ho k _ 0 hk, ho k _ 1 hk]
      show decide (((D.resolve b true).resolve a' false).sign o k = -1) = _
      rw [hsign]
      rfl
  rw [h1, resolveIncl_single_allX R (s := D.seifertResolution o')
    (by simp [PD.seifertResolution, hsb]) (fun _ => rfl) 1,
    differentialComponent_single_eq_zero R (fun _ => rfl)
      (fun c _ => hD.dartCircle_seifertResolution_ne o' c), map_zero, sub_zero]

/-- The all-`x` enhanced state of a diagram with a circle added is the all-`x` enhanced state of
the diagram tensor `x`. -/
theorem single_allX_eq_circleTensor (R : Type u) [CommRing R] {E F : PD} (h : F = E.addLoop)
    (s : E.State) (t : F.State) (ht : ∀ (k : F.Crossing) (k' : E.Crossing), (k : ℕ) = k' →
      t k = s k') :
    (h ▸ circleTensor R E (Pi.single ⟨s, fun _ => true⟩ 1 ⊗ₜ[R] DualNumber.eps) :
        EnhancedState F → R) = Pi.single ⟨t, fun _ => true⟩ 1 := by
  subst h
  obtain rfl : t = s := funext fun k => ht k k rfl
  funext S
  show circleTensor R E (Pi.single ⟨t, fun _ => true⟩ 1 ⊗ₜ[R] DualNumber.eps) S = _
  simp only [circleTensor, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  by_cases hS : S = ⟨t, fun _ => true⟩
  · subst hS
    have hrem : (⟨t, fun _ => true⟩ : EnhancedState E.addLoop).removeLoop =
        ⟨t, fun _ => true⟩ := rfl
    simp [hrem]
  · rw [Pi.single_eq_of_ne hS]
    by_cases hl : S.label (E.addLoop.loopCircle S.state (Fin.last E.loops)) = true
    · rw [if_pos hl, Pi.single_eq_of_ne, zero_mul]
      intro hrem
      apply hS
      obtain ⟨s', f⟩ := S
      obtain rfl : s' = t := congrArg EnhancedState.state hrem
      have hf : ∀ C, f (addLoopCircle E s' C) = true := fun C =>
        congrFun (eq_of_heq (EnhancedState.mk.inj hrem).2) C
      refine congrArg (EnhancedState.mk s') (funext fun C => ?_)
      rcases E.addLoop.exists_eq_dartCircle_or_eq_loopCircle s' C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · have hd : addLoopCircle E s' (E.dartCircle s' d) = E.addLoop.dartCircle s' d :=
          (E.addLoop.dartCircle_eq_iff_circleSetoid s' _ _).2
            (Setoid.symm' _ (E.circleSetoid_circleRoot s' d))
        rw [← hd]
        exact hf _
      · induction l using Fin.lastCases with
        | last => exact hl
        | cast l => exact hf (E.loopCircle s' l)
    · rw [if_neg hl]
      simp

/-- **The first move.**  For a positive curl at `a` the oriented resolution with all labels `x`
is the old one tensor `x`, inside the chains of the `0`-smoothing of `a`. -/
theorem single_allX_eq_resolveIncl_circleTensor (R : Type u) [CommRing R] {a : D.Crossing}
    (h : D.resolve a false = (D.resolve a true).addLoop) (o' : D.Orientation)
    (o : (D.resolve a true).Orientation)
    (ho : ∀ k r, o.out (k, r) = o'.out (PD.skip a k, r)) (hsa : D.sign o' a = 1) :
    resolveIncl R D a false (h ▸ circleTensor R (D.resolve a true)
        (Pi.single ⟨(D.resolve a true).seifertResolution o, fun _ => true⟩ 1 ⊗ₜ[R]
          DualNumber.eps)) =
      Pi.single ⟨D.seifertResolution o', fun _ => true⟩ 1 := by
  have hsign : ∀ k : (D.resolve a true).Crossing,
      (D.resolve a true).sign o k = D.sign o' (PD.skip a k) := by
    intro k
    unfold PD.sign
    rw [ho k 0, ho k 1]
    rfl
  rw [single_allX_eq_circleTensor R h ((D.resolve a true).seifertResolution o)
    (fun k : (D.resolve a false).Crossing => D.seifertResolution o' (PD.skip a k))
    (fun k k' hk => by
      obtain rfl : k = k' := Fin.ext hk
      exact congrArg (fun z : ℤ => decide (z = -1)) (hsign k).symm)]
  exact resolveIncl_single_allX R (by simp [PD.seifertResolution, hsa]) (fun _ => rfl) 1

/-- An enhanced state whose degree is its height less its number of circles has all labels
`x`. -/
theorem eq_allX_of_qDegree_eq {x : EnhancedState D} {s : D.State} (hs : x.state = s)
    (hq : x.qDegree = x.height - (D.numCircles s : ℤ)) : x = ⟨s, fun _ => true⟩ := by
  obtain ⟨t, f⟩ := x
  subst hs
  refine congrArg (EnhancedState.mk t) (funext fun C => ?_)
  have hcard : (Finset.univ.filter fun C => f C = false).card +
      (Finset.univ.filter fun C => f C = true).card = D.numCircles t := by
    rw [← D.card_circle, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun C => f C = false]
    congr 2
    ext C'
    simp
  by_contra hC
  have hpos : 0 < (Finset.univ.filter fun C => f C = false).card :=
    Finset.card_pos.2 ⟨C, by simpa using hC⟩
  simp only [EnhancedState.qDegree] at hq
  omega

section Relabel

variable {D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling sends the all-`x` enhanced state of a state to that of the transported
state. -/
theorem isoEquiv_allX (h : D.IsIsoVia D' e r) (s : D.State) {s' : D'.State}
    (hs : ∀ c, s' (e c) = s c) :
    EnhancedState.isoEquiv h ⟨s, fun _ => true⟩ = ⟨s', fun _ => true⟩ := by
  set x := EnhancedState.isoEquiv h ⟨s, fun _ => true⟩ with hx
  have hstate : x.state = s' := by
    funext c'
    obtain ⟨c, rfl⟩ := e.surjective c'
    rw [hs]
    show CubeRelabel.relabelState e s (e c) = s c
    simp
  have hl : ∀ C, x.label C = true := by
    intro C
    obtain ⟨p, rfl⟩ := D'.circleOf_surjective x.state C
    obtain ⟨q, rfl⟩ := h.edgeMap_surjective p
    rw [hx, EnhancedState.isoEquiv_label]
  obtain ⟨t, f⟩ := x
  subst hstate
  exact congrArg (EnhancedState.mk t) (funext hl)

/-- A relabelling that keeps the directions sends the oriented resolution with all labels `x` to
the oriented resolution with all labels `x`. -/
theorem isoEquiv_allX_seifertResolution (h : D.IsIsoVia D' e r) (o : D.Orientation)
    (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d) :
    EnhancedState.isoEquiv h ⟨D.seifertResolution o, fun _ => true⟩ =
      ⟨D'.seifertResolution o', fun _ => true⟩ := by
  refine isoEquiv_allX h _ fun c => ?_
  have hs : D'.sign o' (e c) = D'.sign (h.mapOrientation o) (e c) := by
    unfold PD.sign
    rw [ho, ho]
  simp only [PD.seifertResolution, hs, h.sign_mapOrientation]

end Relabel

end KhovanovB
