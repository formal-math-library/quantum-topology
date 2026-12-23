/-
Existence of the numbers of solutions modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Commuting
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Model

/-!
# Numbers of solutions modulo automorphisms exist

Groups of automorphisms act on the slices at the ends of a bordism, and an orienting two-form is
given.  Some regular data are kept by all automorphisms of the bundle whose slices far out are in
these groups, and the two-form gives coherent signs.  So the solutions can be counted.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.symmetries_eq`: the automorphisms of the bundle of a
  model.
* `FurtherProofs.Orbifold.Bordism.exists_isOrbitCount`: **the numbers exist**.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- An order of the incoming ends and one of the outgoing ends tell ends with one sign apart. -/
theorem eq_of_order_eq (hr : Injective r) (hr' : Injective r') (j k : ι ⊕ κ)
    (h : endSign ι κ j = endSign ι κ k) (h' : Sum.elim r r' j = Sum.elim r r' k) : j = k := by
  rcases j with j | j <;> rcases k with k | k
  · exact congrArg _ (hr h')
  · norm_num [endSign] at h
  · norm_num [endSign] at h
  · exact congrArg _ (hr' h')

omit [DecidableEq ι] [DecidableEq κ] in
/-- The automorphisms of the bundle of a model. -/
theorem Model.symmetries_eq (m : X.Model) (S : ∀ i, (N i).Symmetry) (S' : ∀ k, (N' k).Symmetry) :
    m.ends.symmetries (groups S S') = X.symmetries S S' := by
  choose r hr using m.exists_incoming
  choose r' hr' using m.exists_outgoing
  have h1 (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
      U ∈ m.bundle.automorphisms ↔ U ∈ X.bundle.automorphisms :=
    ⟨fun ⟨b, hb⟩ => hb.exists_of_agreesAlong m.agreesAlong.symm,
      fun ⟨b, hb⟩ => hb.exists_of_agreesAlong m.agreesAlong⟩
  ext U
  have h2 (i : ι) {t : ℝ} (ht : t < -r i) : (fun y => U ((m.ends.endAt (.inl i)).map (t, y))) =
      fun y => U (X.incoming i (t, y)) := funext fun y => congrArg U (hr i (t, y) ht)
  have h3 (k : κ) {t : ℝ} (ht : r' k < t) : (fun y => U ((m.ends.endAt (.inr k)).map (t, y))) =
      fun y => U (X.outgoing k (t, y)) := funext fun y => congrArg U (hr' k (t, y) ht)
  refine and_congr (h1 U) ⟨fun ⟨R, h⟩ => ⟨fun i => ⟨max (r i) R, fun t ht => ?_⟩,
    fun k => ⟨max (r' k) R, fun t ht => ?_⟩⟩, fun ⟨h, h'⟩ => ?_⟩
  · rw [← h2 i (ht.trans_le (neg_le_neg (le_max_left _ _)))]
    exact h (.inl i) t ((le_max_right (r i) R).trans_lt (by simpa [endSign] using lt_neg.1 ht))
  · rw [← h3 k ((le_max_left _ _).trans_lt ht)]
    exact h (.inr k) t ((le_max_right (r' k) R).trans_lt (by simpa [endSign] using ht))
  · choose ρ h using h
    choose ρ' h' using h'
    obtain ⟨R, hR⟩ := (finite_range (Sum.elim (fun i => max (r i) (ρ i))
      fun k => max (r' k) (ρ' k))).bddAbove
    refine ⟨R, fun e t ht => ?_⟩
    have ht' := (hR (mem_range_self e)).trans_lt ht
    rcases e with i | k
    · have h4 : t < -max (r i) (ρ i) := lt_neg.2 (by simpa [endSign] using ht')
      rw [h2 i (h4.trans_le (neg_le_neg (le_max_left _ _)))]
      exact h i t (h4.trans_le (neg_le_neg (le_max_right _ _)))
    · have h4 : max (r' k) (ρ' k) < t := by simpa [endSign] using ht'
      rw [h3 k ((le_max_left _ _).trans_lt h4)]
      exact h' k t ((le_max_right _ _).trans_lt h4)

/-- **Numbers of solutions modulo automorphisms exist.** -/
theorem exists_isOrbitCount (a : X.OrientingForm S S') (hr : Injective r) (hr' : Injective r') :
    ∃ c, X.IsOrbitCount r r' a c := by
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim N N' e).datum.Slice)
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨w, hw, hwW⟩ := a.exists_isPartOf m
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  obtain ⟨R, hR, h⟩ := m.ends.exists_isRegularTo_commutingData (G := groups S S')
    (Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup)
    (Sum.rec (fun i => (S i).isSlight_compl_regular) fun k => (S' k).isSlight_compl_regular)
    (fun _ hU => m.exists_time_pos (isClopenOnStrata hU)) hN
  obtain ⟨P, h0, -, hPs, hPc, hP, hk⟩ := h R le_rfl
  obtain ⟨o, ho, ho'⟩ := hwW.exists_isOrientedBy (r := Sum.elim r r') hN (eq_of_order_eq hr hr') hPc
    (d := fun e => (Sum.elim N N' e).degree)
    (Sum.rec (fun i => (S i).degree_inl) fun k => (S' k).degree_inl)
    (o₀ := fun e => (Sum.elim N N' e).signs)
    (Sum.rec (fun i => (S i).isGivenBy) fun k => (S' k).isGivenBy)
  exact ⟨_, hr, hr', m, w, P, o, h0, ⟨R, hR, hPs⟩, hPc.isRegularOver hP, hk, hw, ho, ho', rfl⟩

end FurtherProofs.Orbifold.Bordism
