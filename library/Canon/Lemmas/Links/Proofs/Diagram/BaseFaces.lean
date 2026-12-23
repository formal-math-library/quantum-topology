import Canon.Lemmas.StateCircles.CableFaces
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Faces of a link diagram and faces of a combinatorial map

A link diagram can be recorded by its darts, with the involution `α` that follows the arcs and the
two pairings `a`, `b` of the darts at each crossing (`StateCircles.Cable.IsBase`). With the quarter
turn counterclockwise at the crossings as rotation, it is a combinatorial map. The face permutation
of the diagram follows an arc and turns counterclockwise, that of the map follows an arc and turns
clockwise. So they run around the same faces in opposite directions, and the face permutation of
the diagram is that of the mirror image of the map. The maps that come from diagrams are those with
four darts at every vertex.

## Main definitions

* `Published.Links.StateCircles.toMap`: the combinatorial map of a diagram recorded by darts.

## Main results

* `Published.Links.StateCircles.baseFacePerm_eq_facePerm`: the face permutation of the diagram is
  that of the mirror image of its map.
* `Published.Links.StateCircles.baseFacePerm_eq_conj`: it is conjugate, by the arcs, to the inverse
  of the face permutation of the map.
* `Published.Links.StateCircles.exists_isBase_iff`: the maps that come from diagrams.
-/

namespace Published.Links.StateCircles

open _root_.StateCircles.Cable

section

variable {H : Type} [Fintype H] [DecidableEq H] {α a b : H → H} {t : H → Bool}

/-- The combinatorial map of a diagram recorded by darts. The rotation is the quarter turn
counterclockwise at the crossings, and the involution follows the arcs. -/
def toMap (h : IsBase α a b t) : CombinatorialMap where
  H := H
  rot := baseRotPerm h
  opp := baseEdgePerm h
  opp_opp := h.α_α
  opp_ne := h.α_ne

/-- The face permutation `StateCircles.Cable.baseFacePerm` of a diagram recorded by darts is the
face permutation `CombinatorialMap.facePerm` of the mirror image of its combinatorial map, in which
the rotation is the quarter turn clockwise. -/
theorem baseFacePerm_eq_facePerm (h : IsBase α a b t) :
    baseFacePerm h = { toMap h with rot := (toMap h).rot.symm : CombinatorialMap }.facePerm :=
  rfl

/-- The face permutation `StateCircles.Cable.baseFacePerm` of a diagram recorded by darts and the
face permutation `CombinatorialMap.facePerm` of its combinatorial map run around the same faces in
opposite directions: the arcs conjugate one to the inverse of the other. -/
theorem baseFacePerm_eq_conj (h : IsBase α a b t) :
    baseFacePerm h = (toMap h).opp * (toMap h).facePerm⁻¹ * (toMap h).opp :=
  Equiv.ext fun d => (h.α_α (baseFacePerm h d)).symm

end

/-- The map of a diagram with the arcs of `Γ` is `Γ` when the rotations are the same. -/
private theorem toMap_eq_iff {Γ : CombinatorialMap} {a b : Γ.H → Γ.H} {t : Γ.H → Bool}
    (h : IsBase Γ.opp a b t) : toMap h = Γ ↔ baseRotPerm h = Γ.rot := by
  obtain ⟨H, rot, opp, h1, h2⟩ := Γ
  have e : baseEdgePerm h = opp := Equiv.ext fun _ => rfl
  simp [toMap, e]

/-- The darts of a permutation with cycles of length four have two colours that alternate along
every cycle. -/
private theorem exists_alternating {H : Type} [DecidableEq H] {r : Equiv.Perm H}
    (hr : ∀ d, (r ^ 4) d = d ∧ (r ^ 2) d ≠ d) : ∃ t : H → Bool, ∀ d, t (r d) = !t d := by
  let s := Equiv.Perm.SameCycle.setoid r
  let q : H → H := fun d => (Quotient.mk s d).out
  have hq : ∀ d, q (r d) = q d := fun d =>
    congrArg Quotient.out (Quotient.sound (s := s) (Equiv.Perm.sameCycle_apply_left.2 (.refl r d)))
  refine ⟨fun d => decide (d = q d ∨ d = r (r (q d))), fun d => ?_⟩
  have h4 : ∀ d, r (r (r (r d))) = d := fun d => (hr d).1
  have h2 : ∀ d, r (r d) ≠ d := fun d => (hr d).2
  have h1 : ∀ d, r d ≠ d := fun d e => h2 d (by rw [e, e])
  obtain ⟨k, hk⟩ : r.SameCycle (q d) d := Quotient.exact (s := s) (Quotient.out_eq _)
  rw [zpow_eq_zpow_emod k (n := 4) (Equiv.ext h4)] at hk
  obtain hj | hj | hj | hj : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  all_goals
    rw [hj] at hk
    simp only [hq]
    generalize q d = e at hk
    subst hk
    have h3 : r (r (r e)) ≠ e := fun h => h1 e (by rw [← h, h4, h])
    simp [zpow_ofNat, pow_succ, h1, (h1 e).symm, h3, h4]

/-- The combinatorial maps that come from diagrams recorded by darts are those with four darts at
every vertex. -/
theorem exists_isBase_iff (Γ : CombinatorialMap) :
    (∃ (a b : Γ.H → Γ.H) (t : Γ.H → Bool) (h : IsBase Γ.opp a b t), toMap h = Γ) ↔
      ∀ d, (Γ.rot ^ 4) d = d ∧ (Γ.rot ^ 2) d ≠ d := by
  constructor
  · rintro ⟨a, b, t, h, e⟩ d
    rw [← (toMap_eq_iff h).1 e]
    have h2 : ∀ d, (baseRotPerm h ^ 2) d = a (b d) := fun d => by
      show baseRot a b t (baseRot a b t d) = _
      cases ht : t d
      · simp [baseRot, ht, h.t_b]
      · simp [baseRot, ht, h.t_a, h.a_b]
    exact ⟨by rw [show 4 = 2 + 2 from rfl, pow_add, Equiv.Perm.mul_apply, h2, h2, ab_ab h],
      by rw [h2]; exact ab_ne h d⟩
  · intro hr
    obtain ⟨t, ht⟩ := exists_alternating hr
    have h4 : ∀ d, Γ.rot (Γ.rot (Γ.rot (Γ.rot d))) = d := fun d => (hr d).1
    have h2 : ∀ d, Γ.rot (Γ.rot d) ≠ d := fun d => (hr d).2
    have h1 : ∀ d, Γ.rot d ≠ d := fun d e => h2 d (by rw [e, e])
    have ht' : ∀ d, t (Γ.rot.symm d) = !t d := fun d => by
      have := ht (Γ.rot.symm d)
      simp_all
    have h3 : ∀ d, Γ.rot.symm d ≠ d := fun d e => h1 d (by conv_lhs => rw [← e]; simp)
    have h5 : ∀ d, Γ.rot d ≠ Γ.rot.symm d := fun d e => h2 d (by rw [e]; simp)
    have h6 : ∀ d, Γ.rot.symm (Γ.rot.symm d) = Γ.rot (Γ.rot d) := fun d => by
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, h4]
    have h : IsBase Γ.opp (fun d => if t d then Γ.rot d else Γ.rot.symm d)
        (fun d => if t d then Γ.rot.symm d else Γ.rot d) t := by
      refine ⟨Γ.opp_opp, Γ.opp_ne, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_,
        fun d => ?_, fun d => ?_, fun d => ?_⟩ <;>
      cases hd : t d <;> simp [hd, ht, ht', h1, h3, h5, (h5 d).symm, h6]
    refine ⟨_, _, t, h, (toMap_eq_iff h).2 (Equiv.ext fun d => ?_)⟩
    cases hd : t d <;> simp [baseRotPerm, baseRot, hd]

end Published.Links.StateCircles
