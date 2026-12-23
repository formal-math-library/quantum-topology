import Canon.Lemmas.Virtual.Arrow.SmoothSplice
import Canon.Published.Virtual.CuspValue

/-!
# The values of the cusps of a state in two versions

In a state of an oriented virtual link diagram a smoothing against the orientation leaves cusps, and
each cusp has a value `1` or `-1` on the loop that runs through it.

* `Published.Virtual.cuspValue` reads the value off the side of the loop on which the cusp lies and
  the direction in which the loop arrives.
* `Virtual.Arrow.smoothWeight` reads it off the sign of the crossing and the strand on which the
  loop arrives.  It takes any permutation of the ends of the strands, such as the pairing of a
  state, in any code of a diagram.

## Main results

* `Published.Links.CuspValue.smoothWeight_eq_cuspValue`: the two agree at every end of a strand, for
  every state of every diagram.
* `Published.Links.CuspValue.exists_smoothWeight_eq`: for any permutation the weight is zero or the
  value of the state that smooths every crossing against the orientation.
-/

namespace Published.Links.CuspValue

open _root_.Virtual Published.Virtual

set_option synthInstance.maxSize 4000 in
/-- At a smoothing against the orientation the sign of the crossing and the strand of an end tell on
which side its partner lies. -/
private theorem weight_cases : ∀ out ov : ZMod 4 → Bool, ∀ s : Bool,
    out 2 = (!out 0) → out 3 = (!out 1) → (∀ i, ov (i + 1) = !ov i) →
      ∀ i, out (if ov i = s then i + 1 else i - 1) = out i →
        (if (out 0 == out 1) != ov 1 then (1 : ℤ) else -1) *
            ((bif ov i then 1 else -1) * (bif out i then -1 else 1)) =
          (if out i then -1 else 1) *
            (if (if ov i = s then i + 1 else i - 1) = i + 1 then 1 else -1) := by
  decide

/-- **The values of the cusps.** At every end of a strand the value `Published.Virtual.cuspValue` of
a state of an oriented virtual link diagram is the weight `Virtual.Arrow.smoothWeight` of the
pairing of the ends that the state defines. -/
theorem smoothWeight_eq_cuspValue (X : OrientedDiagram) (s : X.State) (e : X.code.Dart) :
    Arrow.smoothWeight X.code X.orientation (X.smoothPerm s) e = cuspValue X s e := by
  have hp : X.smoothPerm s e = X.smooth s e := rfl
  rw [Arrow.smoothWeight, cuspValue, hp]
  by_cases h : X.orientation.out (X.smooth s e) = X.orientation.out e
  · rw [if_pos h, if_pos h]
    obtain ⟨c, i⟩ := e
    by_cases hc : X.isVirtual c = false
    · have hs : X.smooth s (c, i) =
          (c, if X.code.isOver (c, i) = s ⟨c, hc⟩ then i + 1 else i - 1) := by
        rw [show X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hc⟩) (c, i) from dif_pos hc,
          Diagram.PD.smooth]
        split <;> rfl
      rw [hs] at h
      have key := weight_cases (fun i => X.orientation.out (c, i)) (fun i => X.code.isOver (c, i))
        (s ⟨c, hc⟩) (X.orientation.out_opp (c, 0)) (X.orientation.out_opp (c, 1))
        (X.code.isOver_rot c) i h
      simp only [hs, Diagram.PD.rot, Prod.mk.injEq, true_and]
      exact key
    · rw [show X.smooth s (c, i) = X.code.opp (c, i) from dif_neg hc, X.orientation.out_opp] at h
      simp at h
  · rw [if_neg h, if_neg h]

/-- The diagram of a code all of whose crossings are classical. -/
def ofCode (D : Diagram.PD) (o : D.Orientation) : OrientedDiagram where
  code := D
  isVirtual _ := false
  oddOver_of_isVirtual := by simp
  orientation := o

set_option synthInstance.maxSize 4000 in
/-- One of the two smoothings of a crossing joins ends of one direction only. -/
private theorem against_cases : ∀ out ov : ZMod 4 → Bool, out 2 = (!out 0) → out 3 = (!out 1) →
    (∀ i, ov (i + 1) = !ov i) →
      ∃ s : Bool, ∀ i, out (if ov i = s then i + 1 else i - 1) = out i := by
  decide

/-- **The values of any permutation.** In every oriented code of a diagram some state smooths all
crossings against the orientation. For a permutation `δ` of the ends the weight of an end `e` is the
value `Published.Virtual.cuspValue` of this state if `δ` joins `e` with an end of the same
direction, and zero otherwise. -/
theorem exists_smoothWeight_eq (D : Diagram.PD) (o : D.Orientation) : ∃ s : (ofCode D o).State,
    (∀ e, o.out ((ofCode D o).smooth s e) = o.out e) ∧
      ∀ (δ : Equiv.Perm D.Dart) (e : D.Dart), Arrow.smoothWeight D o δ e =
        if o.out (δ e) = o.out e then cuspValue (ofCode D o) s e else 0 := by
  choose s hs using fun c => against_cases (fun i => o.out (c, i)) (fun i => D.isOver (c, i))
    (o.out_opp (c, 0)) (o.out_opp (c, 1)) (D.isOver_rot c)
  have h (e) : o.out ((ofCode D o).smooth (fun c => s c.1) e) = o.out e := by
    obtain ⟨c, i⟩ := e
    rw [show (ofCode D o).smooth (fun c => s c.1) (c, i) = D.smooth (fun _ => s c) (c, i) from
      dif_pos rfl, Diagram.PD.smooth]
    refine Eq.trans ?_ (hs c i)
    split_ifs <;> rfl
  refine ⟨fun c => s c.1, h, fun δ e => ?_⟩
  have h1 := smoothWeight_eq_cuspValue (ofCode D o) (fun c => s c.1) e
  rw [← h1]
  exact if_congr Iff.rfl (if_pos (h e)).symm rfl

end Published.Links.CuspValue
