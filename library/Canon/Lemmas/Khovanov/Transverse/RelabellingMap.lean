/-
The isomorphisms of planar isotopies and Plamenevskaya's class.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Khovanov.Transverse.CarriedCycle
import Canon.Lemmas.Khovanov.Transverse.LabelAtTransport
import Canon.Lemmas.Khovanov.Transverse.SignTransport

/-!
# The isomorphisms of planar isotopies

A relabelling that keeps the directions has an isomorphism of Khovanov homology in the sense of
`KhovanovB.IsRelabellingMap`.  Every such isomorphism carries the class of the oriented resolution with all labels `x` to plus or
minus that of the other diagram.

## Main results

* `KhovanovB.exists_isRelabellingMap`: the existence.
* `KhovanovB.IsRelabellingMap.apply_allX`: the image of the class.
-/

open Diagram

namespace KhovanovB

/-- An enhanced state whose labels at all points are `x` has all labels `x`. -/
theorem EnhancedState.eq_allX_of_labelAt {D : PD} (S : EnhancedState D) {t : D.Crossing → Bool}
    (ht : ∀ c, S.state c = t c) (hd : ∀ u : D.Dart, S.labelAt (.inl u) = true)
    (hl : ∀ l, S.labelAt (.inr l) = true) : S = ⟨t, fun _ => true⟩ := by
  obtain ⟨s, g⟩ := S
  obtain rfl : s = t := funext ht
  refine congrArg (EnhancedState.mk s) (funext fun C => ?_)
  obtain ⟨p, rfl⟩ := D.circleOf_surjective s C
  rcases p with q | l
  · induction q using Quotient.inductionOn with
    | h u => exact hd u
  · exact hl l

/-- The labels of an enhanced state with all labels `x`. -/
theorem EnhancedState.labelAt_allX {D : PD} (t : D.Crossing → Bool)
    (p : (Fin D.numCrossings × ZMod 4) ⊕ Fin D.loops) :
    EnhancedState.labelAt (⟨t, fun _ => true⟩ : EnhancedState D) p = true := by
  cases p <;> rfl

variable {X Y : Σ D : PD, D.Orientation}

/-- Directions that agree at corresponding darts are the carried ones. -/
theorem out_eq_mapOrientation {f : X.1.Crossing ≃ Y.1.Crossing} {r : X.1.Crossing → ZMod 4}
    (h : X.1.IsIsoVia Y.1 f r) (hout : ∀ c k, Y.2.out (f c, k + r c) = X.2.out (c, k))
    (d : Y.1.Dart) : Y.2.out d = (h.mapOrientation X.2).out d := by
  obtain ⟨⟨c, k⟩, rfl⟩ := h.dartEquiv.surjective d
  rw [h.mapOrientation_out, PD.IsIsoVia.dartEquiv_apply]
  exact hout c k

/-- A relabelling that keeps the directions has an isomorphism of a planar isotopy. -/
theorem exists_isRelabellingMap {f : X.1.Crossing ≃ Y.1.Crossing} {r : X.1.Crossing → ZMod 4}
    (h : X.1.IsIsoVia Y.1 f r) (hout : ∀ c k, Y.2.out (f c, k + r c) = X.2.out (c, k)) :
    ∃ e : HomologyIso X Y, IsRelabellingMap e := by
  have ho := out_eq_mapOrientation h hout
  choose e he using fun i j => exists_homologyEquiv_of_isIsoVia ℤ h X.2 Y.2 ho i j
  refine ⟨e, f, r, finCongr h.loops_eq, h.2.1, h.2.2, hout, fun i j => ⟨fun c => ?_,
    fun z z' hz => he i j z z' fun S => ?_⟩⟩
  · obtain ⟨z, rfl⟩ : ∃ z, cycleClass ℤ X.1 X.2 i j z = c := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z', hz'⟩ := exists_shiftedCycles_carried h X.2 Y.2 ho z
    refine ⟨z, z', fun S S' h1 h2 h3 => ?_, rfl⟩
    rw [EnhancedState.eq_isoEquiv h S S' h1 (fun u => h2 u.1 u.2) fun l l' hl' => ?_]
    · exact hz' S
    · obtain rfl : l' = finCongr h.loops_eq l := Fin.ext hl'
      exact h3 l
  · refine (hz S _ (EnhancedState.state_isoEquiv h S)
      (fun c k => EnhancedState.labelAt_isoEquiv_inl h S (c, k))
      (fun l => EnhancedState.labelAt_isoEquiv_inr h S l _ rfl)).trans ?_
    simp

namespace IsRelabellingMap

variable {e : HomologyIso X Y}

/-- The isomorphism of a planar isotopy sends the class of the oriented resolution with all
labels `x` to plus or minus that of the other diagram. -/
theorem apply_allX (he : IsRelabellingMap e) {i j : ℤ} (z : shiftedCycles ℤ X.1 X.2 i j)
    (hz : z.1 = Pi.single ⟨X.1.seifertResolution X.2, fun _ => true⟩ 1)
    (z' : shiftedCycles ℤ Y.1 Y.2 i j)
    (hz' : z'.1 = Pi.single ⟨Y.1.seifertResolution Y.2, fun _ => true⟩ 1) :
    e i j (cycleClass ℤ X.1 X.2 i j z) = cycleClass ℤ Y.1 Y.2 i j z' ∨
      e i j (cycleClass ℤ X.1 X.2 i j z) = -cycleClass ℤ Y.1 Y.2 i j z' := by
  obtain ⟨f, r, σ, hedge, hov, hout, hind⟩ := he
  have hl : X.1.loops = Y.1.loops := by simpa using Fintype.card_congr σ
  have h : X.1.IsIsoVia Y.1 f r := ⟨hl, hedge, hov⟩
  have ho := out_eq_mapOrientation h hout
  have hs : ∀ c, Y.1.seifertResolution Y.2 (f c) = X.1.seifertResolution X.2 c := fun c => by
    have := EnhancedState.state_isoEquiv h ⟨X.1.seifertResolution X.2, fun _ => true⟩ c
    rwa [isoEquiv_allX_seifertResolution h X.2 Y.2 ho] at this
  set s : ℤ := CubeRelabel.reorderSign f (X.1.seifertResolution X.2) with hsdef
  have hrel := (hind i j).2 z (s • z') fun S S' h1 h2 h3 => by
    rw [Submodule.coe_smul, hz', hz, Pi.smul_apply, smul_eq_mul]
    by_cases hS : S = ⟨X.1.seifertResolution X.2, fun _ => true⟩
    · subst hS
      obtain rfl : S' = ⟨Y.1.seifertResolution Y.2, fun _ => true⟩ := by
        refine S'.eq_allX_of_labelAt (fun c' => ?_) (fun u => ?_) (fun l => ?_)
        · obtain ⟨c, rfl⟩ := f.surjective c'
          rw [h1, hs]
        · obtain ⟨⟨c, k⟩, rfl⟩ := h.dartEquiv.surjective u
          rw [h.dartEquiv_apply, h2, EnhancedState.labelAt_allX]
        · obtain ⟨l, rfl⟩ := σ.surjective l
          rw [h3, EnhancedState.labelAt_allX]
      simp [hsdef]
    · have hne : S' ≠ ⟨Y.1.seifertResolution Y.2, fun _ => true⟩ := by
        rintro rfl
        refine hS (S.eq_allX_of_labelAt (fun c => ?_) (fun u => ?_) fun l => ?_)
        · exact (h1 c).symm.trans (hs c)
        · rw [← h2 u.1 u.2, EnhancedState.labelAt_allX]
        · rw [← h3, EnhancedState.labelAt_allX]
      simp [Pi.single_eq_of_ne hS, Pi.single_eq_of_ne hne]
  rw [hrel, map_smul]
  rcases neg_one_pow_eq_or ℤ (CubeRelabel.inversions f (X.1.seifertResolution X.2)) with hs | hs <;>
    simp [hsdef, CubeRelabel.reorderSign, hs]

end IsRelabellingMap

end KhovanovB
