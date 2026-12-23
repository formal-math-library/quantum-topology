import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Lemmas.Jacobi.ClosedDeframe
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Jacobi.Universality.Triangular

/-!
# The deframing of closed Jacobi diagrams and of chord diagrams

The space of closed Jacobi diagrams is the image of the algebra of chord diagrams on a circle
modulo the four-term relations.  The map from the one to the other carries the deframing
projector of chord diagrams to the deframing of closed diagrams: both are sums over the sets of
chords of a diagram, in which these chords are replaced by a power of the diagram with one chord,
with a sign.

## Main results

* `Published3.Links.ClosedDeframing.closedDeframe_ofChordSpace`: the two deframings agree.
* `Published3.Links.ClosedDeframing.eq_closedDeframe_iff`: the deframing of closed diagrams is the
  only linear map that comes from the deframing projector.
-/

noncomputable section

namespace Published3.Links.ClosedDeframing

open Jacobi TangleDiagram TangleSpace ChordDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The character of self-chords of closed diagrams. -/
def closedCharacter : ClosedSpace k →ₗ[k] ClosedSpace k :=
  lineClosure k ∘ₗ selfChordCharacter k Set.univ ∘ₗ lineCut k

/-- The deframing of closed diagrams is a split sum. -/
theorem closedDeframe_eq_splitMap (x : ClosedSpace k) :
    closedDeframe k x = splitMap circle_ne_circledAsterisk
      ((LinearMap.mul k (ClosedSpace k)).comp (closedCharacter k)) x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [closedDeframe_apply, lineCut_of, TangleSpace.deframe_of, map_sum, splitMap_of, splitSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h, dif_pos h, lineClosure_mul, lineClosure_of, LinearMap.comp_apply,
        LinearMap.mul_apply', closedCharacter, LinearMap.comp_apply, LinearMap.comp_apply,
        lineCut_of]
    · rw [dif_neg h, dif_neg h, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The closure of isolated chords on a strand. -/
theorem lineClosure_chordPower (n : ℕ) :
    lineClosure k (chordPower k fun _ : Unit => n) =
      ofChordSpace k ((-Space.of k (OnCircles.mk ![[0, 0]] (by decide))) ^ n) := by
  induction n with
  | zero => rw [chordPower_zero, lineClosure_one, pow_zero, ofChordSpace_one]
  | succ n ih =>
    have h := chordPower_add_single k (fun _ : Unit => n) ()
    rw [show (fun t : Unit => n + if t = () then 1 else 0) = fun _ => n + 1 from rfl] at h
    rw [h, map_neg, lineClosure_mul, lineClosure_of, of_strandChord_circle, ih, pow_succ',
      ofChordSpace_mul, map_neg, neg_mul]

/-- The character of self-chords on the diagram of a word. -/
theorem closedCharacter_of_chordTangle {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2) :
    closedCharacter k (TangleSpace.of k _ (chordTangle v h)) =
      ofChordSpace k ((-Space.of k (OnCircles.mk ![[0, 0]] (by decide))) ^ v.toFinset.card) := by
  have hself : (chordTangle v h).IsSelfChords Set.univ :=
    ⟨inferInstanceAs (IsEmpty (Fin 0)), fun _ i _ =>
      ⟨Set.mem_univ _, chordPartner v i, List.mem_finRange _, rfl⟩⟩
  have hcard : (fun s => (chordTangle v h).numLegs s / 2) = fun _ => v.toFinset.card := by
    funext s
    have h1 : (chordTangle v h).numLegs s = v.length := List.length_finRange
    have h2 : ∑ a ∈ v.toFinset, v.count a = v.length := List.sum_toFinset_count_eq_length v
    rw [Finset.sum_congr rfl fun a ha => h a (List.mem_toFinset.mp ha), Finset.sum_const,
      smul_eq_mul] at h2
    rw [h1, ← h2, Nat.mul_div_cancel _ two_pos]
  rw [closedCharacter, LinearMap.comp_apply, LinearMap.comp_apply, lineCut_of,
    selfChordCharacter_of_of_isSelfChords k hself, hcard, lineClosure_chordPower]

/-- **The deframing of closed diagrams is the deframing projector of chord diagrams.** -/
theorem closedDeframe_ofChordSpace (x : ChordDiagram.Space k 1) :
    closedDeframe k (ofChordSpace k x) = ofChordSpace k (deframingProjector k x) := by
  refine LinearMap.congr_fun (f := (closedDeframe k).comp (ofChordSpace k))
    (g := (ofChordSpace k).comp (deframingProjector k)) (ChordDiagram.Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hflat : (flat w).toFinset = (w 0).toFinset := by
    ext a
    rw [List.mem_toFinset, List.mem_toFinset, mem_flat]
    exact ⟨fun ⟨c, hc⟩ => (Subsingleton.elim c 0) ▸ hc, fun hc => ⟨0, hc⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, deframingProjector_eq_deframe,
    deframe_of_mk_eq_sum_pow_mul k hw, closedDeframe_eq_splitMap, splitMap_ofChordSpace,
    ← Space.ofWords_of_isCode k hw, comul_ofWords k hw, comulWords, hflat, map_sum, map_sum,
    map_sum]
  set L := (w 0).toFinset
  refine Finset.sum_nbij' (fun J => L \ J) (fun J => L \ J)
    (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ))
    (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)) fun J hJ => ?_
  have hJ' := Finset.mem_powerset.mp hJ
  have hcard : L.card - (L \ J).card = J.card := by
    rw [Finset.card_sdiff_of_subset hJ']
    exact Nat.sub_sub_self (Finset.card_le_card hJ')
  have hletters : (ChordDiagram.restrict w J 0).toFinset = J := by
    ext a
    simp only [ChordDiagram.restrict, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hJ' h), h⟩⟩
  have hrest : ChordDiagram.restrict w (L \ J) = fun _ : Fin 1 => (w 0).filter (· ∈ L \ J) :=
    funext fun c => Subsingleton.elim c 0 ▸ rfl
  rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply',
    Space.ofWords_of_isCode k (hw.restrict J), ofChordSpace_of_mk, closedCharacter_of_chordTangle,
    hletters, hcard, hrest, ofChordSpace_mul]

/-- **The deframing of closed diagrams is the only linear map that comes from the deframing
projector of chord diagrams.** -/
theorem eq_closedDeframe_iff (f : ClosedSpace k →ₗ[k] ClosedSpace k) :
    f = closedDeframe k ↔
      ∀ x, f (ofChordSpace k x) = ofChordSpace k (deframingProjector k x) := by
  refine ⟨fun h x => h ▸ closedDeframe_ofChordSpace k x, fun h => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (ofChordSpace_bijective k).2 y
  rw [h, closedDeframe_ofChordSpace]

end Published3.Links.ClosedDeframing

end
