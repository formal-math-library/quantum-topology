import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.AscendingWalk
import Canon.Published3.Diagram.CircuitPartition

/-!
# Ascending states of the Conway polynomial as admissible circuit partitions

The state sum of the Conway polynomial runs over the sets of crossings whose smoothing is one closed
curve that is ascending from a base point.  These are the sets with an admissible circuit partition
for this single starting point.

## Main results

* `Published3.Links.AscendingStates.asc_iff_isAdmissiblePartition`
-/

namespace Published3.Links.AscendingStates

open Diagram Equiv Function
open FurtherProofs.RationalSurgery.LinkPoly.Descent

/-- Erasing repetitions does not change the first element with a property. -/
theorem find?_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) :
    l.eraseDups.find? p = l.find? p := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨x, l⟩
    · rfl
    · rw [List.eraseDups_cons, List.find?_cons, List.find?_cons]
      cases hx : p x
      · simp only
        rw [ih _ ?_ _ rfl, List.find?_filter]
        · congr 1
          funext b
          by_cases hb : b = x
          · simp [hb, hx]
          · simp [hb]
        · rw [← h, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · rfl

variable {D : PD} {o : D.Orientation} {S : Finset D.Crossing} {i₀ : D.Dart}

/-- The walks along the smoothed diagram are the same. -/
theorem edge_connect (a : D.Dart) :
    D.edge ((circuitPartition D o S).connect a) = walk o S a := by
  obtain ⟨c, i⟩ := a
  rw [walk_apply, nextPass_apply]
  congr 1
  by_cases h : c ∈ S
  · have key : ∀ (f g : ZMod 4 → Bool), (∀ j, f (j + 2) = !f j) → (∀ j, g (j + 1) = !g j) →
        ∀ i, (if g i = ((f 0 == f 1) == g 1) then i + 1 else i - 1) =
          (if f (i + 1) = f i then i + 1 else i - 1) + 2 := by decide
    have h1 := key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) (fun j => o.out_opp (c, j))
      (D.isOver_rot c) i
    have h2 : (circuitPartition D o S).connect (c, i) =
        (c, if D.isOver (c, i) = D.orientedState o c then i + 1 else i - 1) := by
      rw [PartialState.connect, show circuitPartition D o S (c, i).1 = some (D.orientedState o c)
        from if_pos h, Option.elim_some, PD.smooth]
      split_ifs <;> rfl
    have h3 : D.opp (turn o S (c, i)) =
        (c, (if o.out (c, i + 1) = o.out (c, i) then i + 1 else i - 1) + 2) := by
      rw [turn, if_pos h, partner]
      split_ifs <;> rfl
    rw [h2, h3, ← h1, D.orientedState_apply o c]
    rfl
  · rw [PartialState.connect, show circuitPartition D o S (c, i).1 = none from if_neg h,
      Option.elim_none, turn, if_neg h]

/-- The first passage through the crossing `c` on the walk from one starting point. -/
theorem mem_firstPassage_iff {c : D.Crossing} {a : D.Dart} :
    a ∈ (circuitPartition D o S).firstPassage [D.edge i₀] c ↔
      a.1 = c ∧ ∃ k < Fintype.card D.Dart, (walk o S)^[k] i₀ = a ∧
        ∀ m < k, ((walk o S)^[m] i₀).1 ≠ c := by
  have hw : (fun a => D.edge ((circuitPartition D o S).connect a)) = walk o S :=
    funext edge_connect
  rw [PartialState.firstPassage, PartialState.passages, find?_eraseDups, List.flatMap_singleton,
    D.edge_edge, hw, Option.mem_def, List.find?_eq_some_iff_getElem]
  simp [and_left_comm]

/-- The first passage through a crossing has the smaller time. -/
theorem time_lt {T : D.Dart → ℕ} (hT : IsTime (walk o S) (fun d => o.out d = false) i₀ T)
    (hi₀ : o.out i₀ = false) {a b : D.Dart}
    (ha : a ∈ (circuitPartition D o S).firstPassage [D.edge i₀] b.1) (hab : a ≠ b)
    (hb : o.out b = false) : T a < T b := by
  have hinj : Injective (walk o S) := (walk o S).injective
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  obtain ⟨-, k, -, rfl, hk⟩ := mem_firstPassage_iff.1 ha
  obtain ⟨j, rfl⟩ := hT.exists_iterate hinj hI hb
  have hP := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts i₀)
  rw [← iterate_mod_minimalPeriod_eq (n := j)] at hk hab ⊢
  exact hT.lt_iterate hI hi₀
    (lt_of_le_of_ne (not_lt.1 fun h => hk _ h rfl) fun h => hab (h ▸ rfl)) fun m hm hmj =>
      not_isPeriodicPt_of_pos_of_lt_minimalPeriod hm.ne' (hmj.trans_lt (Nat.mod_lt _ hP))

/-- Darts on one component of the smoothed diagram lie on one orbit of the walk. -/
theorem sameCycle_walk {a b : D.Dart} (ha : o.out a = false) (hb : o.out b = false)
    (h : (circuitPartition D o S).componentOf a = (circuitPartition D o S).componentOf b) :
    (walk o S).SameCycle a b := by
  let r (d : D.Dart) : D.Dart := if o.out d then D.edge d else d
  have hc (d : D.Dart) : o.out ((circuitPartition D o S).connect d) = !o.out d := by
    rw [← out_walk o S d, ← edge_connect, o.out_edge, Bool.not_not]
  have hr : Relation.EqvGen (fun x y => (walk o S).SameCycle (r x) (r y)) a b := by
    refine (Quotient.exact (Sum.inl_injective h) : Relation.EqvGen _ a b).mono ?_
    rintro x _ (rfl | rfl)
    · have h1 : r (D.edge x) = r x := by
        simp only [r, o.out_edge]
        cases o.out x <;> simp [D.edge_edge]
      rw [h1]
    · simp only [r, hc]
      cases o.out x
      · simp [edge_connect, Perm.SameCycle.refl]
      · have h1 := edge_connect (o := o) (S := S) ((circuitPartition D o S).connect x)
        rw [PartialState.connect_connect] at h1
        simp [h1, Perm.SameCycle.refl]
  have h1 := (Equivalence.eqvGen_iff ⟨fun _ => .refl _ _, .symm, .trans⟩).1 hr
  simpa [r, ha, hb] using h1

/-- **The ascending states** of the Conway polynomial, for the walk that first arrives at the dart
`i₀`, are the sets of crossings with an admissible circuit partition for the single starting point
on the arc that arrives at `i₀`. -/
theorem asc_iff_isAdmissiblePartition :
    Asc ⟨D, o⟩ S i₀ ↔ IsAdmissiblePartition D o [D.edge i₀] S := by
  have hinj : Injective (walk o S) := (walk o S).injective
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  constructor
  · rintro ⟨T, hT, hov⟩
    have hi₀ : o.out i₀ = false := by
      by_contra h
      obtain ⟨k, hk⟩ := hT.exists_iterate hinj hI (a := D.edge i₀)
        (by rw [o.out_edge]; simpa using h)
      have h1 := out_iterate_walk o S i₀ k
      rw [hk, o.out_edge] at h1
      simp at h1
    have hE (x : D.Dart) : (circuitPartition D o S).componentOf (D.edge x) =
        (circuitPartition D o S).componentOf x :=
      congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
    have hC (x : D.Dart) : (circuitPartition D o S).componentOf
        ((circuitPartition D o S).connect x) = (circuitPartition D o S).componentOf x :=
      congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inr rfl))))
    have hk (k : ℕ) : (circuitPartition D o S).componentOf ((walk o S)^[k] i₀) =
        (circuitPartition D o S).componentOf i₀ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ← edge_connect, hE, hC, ih]
    have ha (a : D.Dart) (ha : o.out a = false) : (circuitPartition D o S).componentOf a =
        (circuitPartition D o S).componentOf i₀ := by
      obtain ⟨k, rfl⟩ := hT.exists_iterate hinj hI ha
      exact hk k
    refine ⟨by simp [o.out_edge, hi₀], fun d => ?_, fun c hc a hac => ?_⟩
    · rw [List.map_singleton, List.mem_singleton, hE]
      cases hd : o.out d
      · exact ha d hd
      · rw [← hE]
        exact ha _ (by rw [o.out_edge, hd]; rfl)
    · obtain ⟨rfl, k, -, rfl, -⟩ := mem_firstPassage_iff.1 hac
      have hout := (out_iterate_walk o S i₀ k).trans hi₀
      have hpo := (out_partner o _).trans hout
      by_contra h
      have h1 := hov _ hpo (by rwa [partner_fst]) (by rw [isOver_partner]; simpa using h)
      rw [partner_partner] at h1
      exact h1.not_gt (time_lt hT hi₀ (by rwa [partner_fst]) (partner_ne o _).symm hpo)
  · rintro ⟨hout, hcomp, hov⟩
    have hi₀ : o.out i₀ = false := by simpa [o.out_edge] using hout
    have hE : (circuitPartition D o S).componentOf (D.edge i₀) =
        (circuitPartition D o S).componentOf i₀ :=
      congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
    have hsurj (a : D.Dart) (ha : o.out a = false) : ∃ k, (walk o S)^[k] i₀ = a := by
      have h1 := hcomp a
      rw [List.map_singleton, List.mem_singleton, hE] at h1
      obtain ⟨k, hk⟩ := (sameCycle_walk hi₀ ha h1.symm).exists_nat_pow_eq
      exact ⟨k, by rwa [Perm.iterate_eq_pow]⟩
    obtain ⟨T, hT⟩ := exists_isTime (I := fun d : D.Dart => o.out d = false) hinj hsurj
    refine ⟨T, hT, fun i hi hiS hio => ?_⟩
    obtain ⟨j, hj⟩ := hsurj i hi
    rw [← iterate_mod_minimalPeriod_eq] at hj
    have hex : ∃ k, ((walk o S)^[k] i₀).1 = i.1 := ⟨_, congrArg Prod.fst hj⟩
    have hlt : Nat.find hex < Fintype.card D.Dart :=
      (Nat.find_min' hex (congrArg Prod.fst hj)).trans_lt ((Nat.mod_lt _
        (minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts i₀))).trans_le
          minimalPeriod_le_card)
    have hmem := mem_firstPassage_iff.2
      ⟨Nat.find_spec hex, _, hlt, rfl, fun m hm => Nat.find_min hex hm⟩
    rcases eq_or_eq_partner o (Nat.find_spec hex)
      (((out_iterate_walk o S i₀ _).trans hi₀).trans hi.symm) with h | h
    · rw [h] at hmem
      exact time_lt hT hi₀ (by rwa [partner_fst]) (partner_ne o i).symm ((out_partner o i).trans hi)
    · have h1 := hov _ hiS _ hmem
      rw [h, isOver_partner, hio] at h1
      cases h1

end Published3.Links.AscendingStates
