/-
Checked runs of polygons and homeomorphisms of space.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TriangleHomeomorph

/-!
# Runs and homeomorphisms

If the triangles of a checked run of polygons avoid a closed set, then a homeomorphism of space that
fixes this set carries the first polygonal link to the last one.

## Main results

* `FurtherProofs.HaydenSundberg.exists_homeomorph_of_run`
-/

open Set Knot Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (nextState stepSafe runSafe)

namespace FurtherProofs.HaydenSundberg

variable {n : ℕ} {s : ℝ} {Q : Set R3}

/-- Putting a vertex into an edge does not change the point set. -/
theorem carrier_insert_of_mem_openSegment {L : PolyLink n} (hL : L.Embedded) {i : Fin n}
    {A B C : R3} {l : List R3} (hrot : (L i).IsRotated (A :: B :: l)) (hC : C ∈ openSegment ℝ A B) :
    carrier (Function.update L i (A :: C :: B :: l)) = L.carrier := by
  have hu := segment_union_of_mem (openSegment_subset_segment ℝ A B hC)
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    rcases (mem_edges_insert hL hrot C).1 he with rfl | rfl | ⟨he', -⟩
    · exact ⟨_, mem_edges_of_isRotated hrot, hu ▸ .inl hx⟩
    · exact ⟨_, mem_edges_of_isRotated hrot, hu ▸ .inr hx⟩
    · exact ⟨e, he', hx⟩
  · rintro ⟨e, he, hx⟩
    by_cases h : e = (A, B)
    · subst h
      rw [← hu] at hx
      exact hx.elim (fun hx => ⟨_, (mem_edges_insert hL hrot C).2 (.inl rfl), hx⟩)
        fun hx => ⟨_, (mem_edges_insert hL hrot C).2 (.inr (.inl rfl)), hx⟩
    · exact ⟨e, (mem_edges_insert hL hrot C).2 (.inr (.inr ⟨he, h⟩)), hx⟩

/-- The point set does not see the first vertices. -/
theorem carrier_eq_of_isRotated {L L' : PolyLink n} (h : ∀ i, (L i).IsRotated (L' i)) :
    L.carrier = L'.carrier := by
  have h1 : L.edges = L'.edges := by
    ext e
    exact exists_congr fun i => mem_edgeList_of_isRotated (h i)
  rw [carrier, carrier, h1]

/-- **A checked insertion** is the effect of a homeomorphism. -/
theorem exists_homeomorph_of_canInsert (hs : 0 < s) (hQ : IsClosed Q) {S : List (List Point)}
    {A B C : Point} (hS : (polyLink n s S).Embedded) (hcan : CanInsert S A B C) {i : Fin n}
    {l : List R3} (hr : (polyLink n s S i).IsRotated (point s A :: point s B :: l))
    (htri : Disjoint (triangle (point s A) (point s B) (point s C)) Q) :
    ∃ H : R3 ≃ₜ R3, H '' (polyLink n s S).carrier =
      carrier (Function.update (polyLink n s S) i (point s A :: point s C :: point s B :: l)) ∧
      ∀ q ∈ Q, H q = q := by
  obtain ⟨i', A', B', C', l', hr', e, hcases⟩ := hcan.move hs (i := i) (l := l) hr
  obtain rfl : i' = i := by
    by_contra hne
    have h1 := congrArg List.length (congrFun e i)
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at h1
    have h2 := hr.perm.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  have h1 := congrFun e i'
  rw [Function.update_self, Function.update_self] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ : point s A = A' ∧ point s C = C' ∧ point s B = B' ∧ l = l' := by
    simpa using h1
  rcases hcases with hC | ⟨hC, hT⟩
  · exact ⟨.refl _, by rw [carrier_insert_of_mem_openSegment hS hr hC]; exact image_id _,
      fun _ _ => rfl⟩
  · exact exists_homeomorph_insert hS hr hC hT hQ htri

/-- **A checked run** whose triangles avoid a closed set is the effect of a homeomorphism of space
that fixes this set. -/
theorem exists_homeomorph_of_run (hs : 0 < s) (hQ : IsClosed Q)
    {safe : Point → Point → Point → Bool}
    (hsafe : ∀ A B C, safe A B C → Disjoint (triangle (point s A) (point s B) (point s C)) Q)
    {steps : List Step} {S T : List (List Point)} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (hrun : run steps S = some T) (hst : runSafe safe steps S) :
    ∃ H : R3 ≃ₜ R3, H '' (polyLink n s S).carrier = (polyLink n s T).carrier ∧
      ∀ q ∈ Q, H q = q := by
  induction steps generalizing S with
  | nil =>
    cases hrun
    exact ⟨.refl _, image_id _, fun _ _ => rfl⟩
  | cons st steps ih =>
    obtain ⟨R, hR, hrun⟩ := Option.bind_eq_some_iff.1 hrun
    simp only [runSafe, Bool.and_eq_true] at hst
    obtain ⟨e, h1, h2, -⟩ := FarFloer.HaydenSundberg.step_spec (U := univ)
      (safe := fun _ _ _ => true) hs isOpen_univ (fun _ _ _ _ => subset_univ _) hlen hS
      (subset_univ _) (by cases st <;> simp only [stepSafe] <;> split <;> rfl) hR
    obtain ⟨H', hH', hHQ'⟩ := ih h1 h2 hrun (e ▸ hst.2)
    suffices h : ∃ H : R3 ≃ₜ R3, H '' (polyLink n s S).carrier = (polyLink n s R).carrier ∧
        ∀ q ∈ Q, H q = q by
      obtain ⟨H, hH, hHQ⟩ := h
      refine ⟨H.trans H', ?_, fun q hq => ?_⟩
      · rw [← hH', ← hH, ← image_comp]
        rfl
      · show H' (H q) = q
        rw [hHQ q hq, hHQ' q hq]
    cases st with
    | insert i k C =>
      simp only [applyStep] at hR
      split at hR
      · rename_i A B l hrot
        split_ifs at hR with hcan
        cases hR
        simp only [stepSafe, hrot] at hst
        obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
        have h := exists_homeomorph_of_canInsert hs hQ hS hcan hr (hsafe A B C hst.1)
        rwa [polyLink_set hlen j]
      · cases hR
    | delete i k =>
      simp only [applyStep] at hR
      split at hR
      · rename_i A C B D l hrot
        split_ifs at hR with hcan
        cases hR
        simp only [stepSafe, hrot] at hst
        obtain ⟨j, rfl, hr⟩ := exists_component (s := s) hlen hrot
        have e' : polyLink n s (S.set j (A :: B :: D :: l)) =
            Function.update (polyLink n s S) j ((A :: B :: D :: l).map (point s)) :=
          polyLink_set hlen j _
        have hr' : (polyLink n s (S.set j (A :: B :: D :: l)) j).IsRotated
            (point s A :: point s B :: (D :: l).map (point s)) := by
          rw [e', Function.update_self]
          exact List.IsRotated.refl _
        obtain ⟨H, hH, hHQ⟩ := exists_homeomorph_of_canInsert hs hQ h2 hcan hr' (hsafe A B C hst.1)
        have h3 : H '' (polyLink n s (S.set j (A :: B :: D :: l))).carrier =
            (polyLink n s S).carrier := by
          refine hH.trans (carrier_eq_of_isRotated fun i => ?_)
          by_cases hi : i = j
          · subst hi
            rw [Function.update_self]
            exact hr.symm
          · rw [Function.update_of_ne hi, e', Function.update_of_ne hi]
        refine ⟨H.symm, ?_, fun q hq => H.symm_apply_eq.2 (hHQ q hq).symm⟩
        rw [← h3, ← image_comp, H.symm_comp_self, image_id]
      · cases hR

end FurtherProofs.HaydenSundberg
