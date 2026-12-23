/-
The chain map of an isotopy of link diagrams is an isomorphism of complexes.
-/
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Published3.Khovanov.IsotopyMap

/-!
# The chain map of an isotopy of link diagrams

## Main results

* `Published3.Khovanov.CodeIsotopy.carry`: the enhanced state to which an isotopy carries an
  enhanced state.
* `Published3.Khovanov.bijective_isotopyMap`: the chain map of an isotopy is bijective.
* `Published3.Khovanov.differential_isotopyMap`: it commutes with the differentials.
-/

namespace Published3.Khovanov

open Diagram KhovanovB CubeRelabel

universe u

variable {R : Type u} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')

namespace CodeIsotopy

/-- The second code is a relabelling of the first. -/
theorem isIsoVia : D.IsIsoVia D' φ.crossing φ.turn :=
  ⟨by simpa using Fintype.card_congr φ.loop, φ.edge_eq, φ.isOver_eq⟩

/-- The arc that an arc becomes. -/
def arc : D.Edge → D'.Edge :=
  Sum.map
    (Quotient.map (sa := D.edgeSetoid) (sb := D'.edgeSetoid) φ.isIsoVia.dartEquiv (by
      rintro d d' (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (φ.isIsoVia.edge_dartEquiv d).symm))
    φ.loop

/-- Every arc comes from an arc. -/
theorem arc_surjective : Function.Surjective φ.arc := by
  intro z
  induction z using D'.edge_cases with
  | dart d =>
    exact ⟨D.edgeOf (φ.isIsoVia.dartEquiv.symm d),
      congrArg D'.edgeOf (φ.isIsoVia.dartEquiv.apply_symm_apply d)⟩
  | loop i => exact ⟨Sum.inr (φ.loop.symm i), congrArg Sum.inr (φ.loop.apply_symm_apply i)⟩

/-- Two arcs lie on one circle of a smoothing if and only if the arcs that they become do. -/
theorem circleOf_arc_eq_iff (s : D.State) (z₁ z₂ : D.Edge) :
    D.circleOf s z₁ = D.circleOf s z₂ ↔
      D'.circleOf (relabelState φ.crossing s) (φ.arc z₁) =
        D'.circleOf (relabelState φ.crossing s) (φ.arc z₂) := by
  induction z₁ using D.edge_cases with
  | dart d₁ =>
    induction z₂ using D.edge_cases with
    | dart d₂ => exact (φ.isIsoVia.dartCircle_dartEquiv_eq_iff s d₁ d₂).symm
    | loop j => exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  | loop i =>
    induction z₂ using D.edge_cases with
    | dart d₂ => exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h Sum.inr_ne_inl⟩
    | loop j =>
      exact ⟨fun h => congrArg Sum.inr (congrArg φ.loop (Sum.inr_injective h)),
        fun h => congrArg Sum.inr (φ.loop.injective (Sum.inr_injective h))⟩

/-- The enhanced state to which the isotopy carries an enhanced state. -/
noncomputable def carry : EnhancedState D ≃ EnhancedState D' :=
  (EnhancedState.equivSigma D).trans
    ((enhancedEquiv D.circleOf D'.circleOf φ.crossing φ.arc D.circleOf_surjective
      D'.circleOf_surjective φ.arc_surjective φ.circleOf_arc_eq_iff).trans
        (EnhancedState.equivSigma D').symm)

/-- The isotopy carries an enhanced state to exactly one enhanced state. -/
theorem carries_iff {S : EnhancedState D} {S' : EnhancedState D'} :
    φ.Carries S S' ↔ φ.carry S = S' := by
  have key := enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective φ.arc_surjective
    φ.circleOf_arc_eq_iff (EnhancedState.equivSigma D S)
  have h' : φ.Carries S (φ.carry S) :=
    ⟨fun c => congrArg S.state (φ.crossing.symm_apply_apply c), fun c i => key (D.edgeOf (c, i)),
      fun l => key (Sum.inr l)⟩
  refine ⟨fun h => ?_, fun h => h ▸ h'⟩
  refine (EnhancedState.eq_iff_label _ _).2 ⟨funext fun c' => ?_, fun d => ?_, fun l => ?_⟩
  · obtain ⟨c, rfl⟩ := φ.crossing.surjective c'
    rw [h'.1, h.1]
  · obtain ⟨⟨c, i⟩, rfl⟩ := φ.isIsoVia.dartEquiv.surjective d
    exact (h'.2.1 c i).trans (h.2.1 c i).symm
  · obtain ⟨l, rfl⟩ := φ.loop.surjective l
    exact (h'.2.2 l).trans (h.2.2 l).symm

/-- The incidence numbers of two enhanced states and of those to which they are carried. -/
theorem incidence_carry (S T : EnhancedState D) : incidence D' (φ.carry S) (φ.carry T) =
    reorderSign φ.crossing S.state * reorderSign φ.crossing T.state * incidence D S T := by
  rw [incidence_eq_planarCube D.isPlanar, incidence_eq_planarCube D'.isPlanar]
  exact cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
    φ.arc_surjective φ.circleOf_arc_eq_iff
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) _ _ mulCoeff_comm comulCoeff_comm
    (fun s c => φ.isIsoVia.circleOf_marked_cases s c)
    (fun s c hs hne => by
      rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
      · exact h2
      · exact absurd h1 hne) _ _

end CodeIsotopy

/-- The coefficients of the image of a chain are those of the chain, up to signs. -/
theorem isotopyMap_apply_carry (z : EnhancedState D → R) (S : EnhancedState D) :
    isotopyMap R φ z (φ.carry S) = z S * reorderSign φ.crossing S.state := by
  have h : isotopyMap R φ z (φ.carry S) = ∑ T, z T *
      if φ.Carries T (φ.carry S) then (reorderSign φ.crossing T.state : R) else 0 := rfl
  rw [h, Finset.sum_eq_single S, if_pos (φ.carries_iff.2 rfl)]
  · intro T _ hT
    rw [if_neg fun hc => hT (φ.carry.injective (φ.carries_iff.1 hc)), mul_zero]
  · exact fun h => absurd (Finset.mem_univ S) h

/-- The signs cancel when they are taken twice. -/
theorem mul_reorderSign_mul_reorderSign (s : D.State) (x : R) :
    x * reorderSign φ.crossing s * reorderSign φ.crossing s = x := by
  rw [mul_assoc, ← Int.cast_mul, reorderSign_mul_self, Int.cast_one, mul_one]

/-- The chain map of an isotopy is bijective. -/
theorem bijective_isotopyMap : Function.Bijective (isotopyMap R φ) := by
  refine ⟨fun z z' h => funext fun S => ?_, fun w =>
    ⟨fun S => w (φ.carry S) * reorderSign φ.crossing S.state, funext fun S' => ?_⟩⟩
  · rw [← mul_reorderSign_mul_reorderSign φ S.state (z S), ← isotopyMap_apply_carry, h,
      isotopyMap_apply_carry, mul_reorderSign_mul_reorderSign]
  · obtain ⟨S, rfl⟩ := φ.carry.surjective S'
    rw [isotopyMap_apply_carry, mul_reorderSign_mul_reorderSign]

/-- The chain map of an isotopy commutes with the differentials. -/
theorem differential_isotopyMap (z : EnhancedState D → R) :
    differential R D' (isotopyMap R φ z) = isotopyMap R φ (differential R D z) := by
  funext S'
  obtain ⟨S, rfl⟩ := φ.carry.surjective S'
  rw [isotopyMap_apply_carry, differential_apply, differential_apply, ← φ.carry.sum_comp,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h := mul_reorderSign_mul_reorderSign φ T.state (z T)
  rw [isotopyMap_apply_carry, φ.incidence_carry]
  push_cast
  linear_combination (reorderSign φ.crossing S.state * incidence D T S : R) * h

end Published3.Khovanov
