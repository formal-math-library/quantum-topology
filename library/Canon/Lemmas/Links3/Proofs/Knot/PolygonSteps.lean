import Canon.Lemmas.Links3.Proofs.Knot.SeparatingAxes
import Canon.Published3.Knot.PolygonalLink

/-!
# The checked steps of polygons are the elementary moves

A proof in the library changes polygonal links with integer vertices in steps, which put in or take
away a vertex and are checked with integers (`Knot.PolygonChain.applyStep`).  The steps that pass
the check are the official elementary moves.

## Main results

* `Published3.Links.PolygonSteps.isElementaryMove_of_applyStep`: the check is sound.
* `Published3.Links.PolygonSteps.canInsert_of_move`: the check is complete.
* `Published3.Links.PolygonSteps.isElementaryMove_iff`: the agreement.
-/

noncomputable section

namespace Published3.Links.PolygonSteps

open Knot.PolygonChain PolygonalLink PolyLink

variable {n : ℕ} {s : ℝ}

/-- **A checked step is an elementary move.** -/
theorem isElementaryMove_of_applyStep (hs : 0 < s) {S T : List (List Point)} {st : Step}
    (hlen : S.length = n) (hS : (polyLink n s S).Embedded) (h : applyStep S st = some T) :
    IsElementaryMove (polyLink n s S) (polyLink n s T) := by
  refine ⟨hS, (applyStep_spec hs hlen hS h).2.1, ?_⟩
  cases st with
  | insert i k C =>
    simp only [applyStep] at h
    split at h
    · rename_i A B l hrot
      split_ifs at h with hc
      cases h
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      refine Or.inl ⟨_, hc.move hs (i := j) (l := l.map (point s)) hr, fun i => ?_⟩
      rw [polyLink_set hlen]
      exact List.IsRotated.refl _
    · cases h
  | delete i k =>
    simp only [applyStep] at h
    split at h
    · rename_i A C B D l hrot
      split_ifs at h with hc
      cases h
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have hi : polyLink n s (S.set j (A :: B :: D :: l)) j = (A :: B :: D :: l).map (point s) := by
        rw [polyLink_set hlen, Function.update_self]
      refine Or.inr ⟨_, hc.move hs (i := j) (l := (D :: l).map (point s)) (by rw [hi]; rfl),
        fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact hr.symm
      · rw [Function.update_of_ne hij, polyLink_set hlen, Function.update_of_ne hij]
    · cases h

/-- An edge of a state is an edge of its polygonal link. -/
theorem mem_edges_of_mem_allEdges {S : List (List Point)} (hlen : S.length = n) {e : Point × Point}
    (he : e ∈ allEdges S) : (point s e.1, point s e.2) ∈ (polyLink n s S).edges := by
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  rw [polyLink, edgeList_map]
  refine List.mem_map.2 ⟨e, ?_, rfl⟩
  simpa [List.getElem?_eq_getElem hi] using he

/-- An integer relation between the vectors gives a common point of the triangle and the segment. -/
theorem exists_common_point (hs : 0 < s) {A B C P Q : Point} {M U V T : ℤ} (hM : 0 < M)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : U + V ≤ M)
    (h : M • diff P A + T • diff Q P = U • diff B A + V • diff C A) :
    point s P + ((T : ℝ) / M) • (point s Q - point s P) ∈
      triangle (point s A) (point s B) (point s C) := by
  have hM' : (0 : ℝ) < M := Int.cast_pos.2 hM
  refine ⟨1 - (U / M + V / M), U / M, V / M, ?_, by positivity, by positivity, by ring, ?_⟩
  · rw [← add_div, sub_nonneg, div_le_one hM']
    exact_mod_cast hUV
  · have h1 := congrArg (fun q : Point => (q.1 : ℝ)) h
    have h2 := congrArg (fun q : Point => (q.2.1 : ℝ)) h
    have h3 := congrArg (fun q : Point => (q.2.2 : ℝ)) h
    simp only [diff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_sub] at h1 h2 h3
    apply ext3 <;> simp <;> field_simp
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

/-- **The check is complete**: it accepts every vertex that may be put between the ends of an
edge. -/
theorem canInsert_of_move (hs : 0 < s) {S : List (List Point)} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) {A B C : Point}
    (hAB : (point s A, point s B) ∈ (polyLink n s S).edges)
    (hC : point s C ∈ openSegment ℝ (point s A) (point s B) ∨
      ((∀ t : ℝ, point s C ≠ point s A + t • (point s B - point s A)) ∧
        ∀ x ∈ triangle (point s A) (point s B) (point s C), x ∈ (polyLink n s S).carrier →
          x ∈ segment ℝ (point s A) (point s B))) : CanInsert S A B C := by
  have hne : B ≠ A := fun e => hS.fst_ne_snd hAB (congrArg (point s) e.symm)
  have ha : diff B A ≠ 0 := fun h0 => hne (by
    simpa [diff, sub_eq_zero, Prod.ext_iff] using h0)
  have hA := dot_self_pos ha
  -- the new vertex is on the edge or off its line
  have hflat : vecProd (diff B A) (diff C A) = 0 → 0 < dot (diff B A) (diff C A) ∧
      dot (diff B A) (diff C A) < dot (diff B A) (diff B A) := by
    intro h0
    have h1 := dot_smul_of_vecProd h0
    have hA' : (0 : ℝ) < (dot (diff B A) (diff B A) : ℤ) := Int.cast_pos.2 hA
    have hline : point s C = point s A + (((dot (diff B A) (diff C A) : ℤ) : ℝ) /
        (dot (diff B A) (diff B A) : ℤ)) • (point s B - point s A) := by
      have e1 := congrArg (fun q : Point => (q.1 : ℝ)) h1
      have e2 := congrArg (fun q : Point => (q.2.1 : ℝ)) h1
      have e3 := congrArg (fun q : Point => (q.2.2 : ℝ)) h1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul] at e1 e2 e3
      generalize ((dot (diff B A) (diff C A) : ℤ) : ℝ) = u at *
      generalize ((dot (diff B A) (diff B A) : ℤ) : ℝ) = v at *
      simp only [diff, Int.cast_sub] at e1 e2 e3
      apply ext3 <;> simp <;> field_simp
      · linear_combination e1
      · linear_combination e2
      · linear_combination e3
    rcases hC with hC | hC
    · obtain ⟨t, ht0, ht1, ht⟩ := mem_openSegment_iff.1 hC
      have hsub : point s B - point s A ≠ 0 := fun h2 =>
        hne (point_injective hs (sub_eq_zero.1 h2))
      obtain rfl : t = _ := smul_left_injective ℝ hsub (add_left_cancel (ht.symm.trans hline))
      exact ⟨by exact_mod_cast (div_pos_iff_of_pos_right hA').1 ht0,
        by exact_mod_cast (div_lt_one hA').1 ht1⟩
    · exact (hC.1 _ hline).elim
  have htri : ∀ x ∈ triangle (point s A) (point s B) (point s C), x ∈ (polyLink n s S).carrier →
      x ∈ segment ℝ (point s A) (point s B) := by
    rcases hC with hC | hC
    · rintro x ⟨a, b, c, ha, hb, hc, habc, rfl⟩ -
      obtain ⟨t, ht0, ht1, ht⟩ := mem_openSegment_iff.1 hC
      refine mem_segment_iff.2 ⟨b + c * t, by positivity, by nlinarith, ?_⟩
      rw [ht, show a = 1 - b - c by linarith]
      module
    · exact hC.2
  refine ⟨?_, fun e he => ?_⟩
  · by_cases h0 : vecProd (diff B A) (diff C A) = 0
    · refine Or.inr ?_
      have := hflat h0
      rwa [show dot (diff B A) (diff C A) = dot (diff C A) (diff B A) by simp only [dot]; ring]
        at this
    · exact Or.inl h0
  · obtain ⟨P, Q⟩ := e
    have hPQ := mem_edges_of_mem_allEdges (s := s) hlen he
    by_cases hbase : (P, Q) = (A, B)
    · exact Or.inr (Or.inl hbase)
    refine Or.inr (Or.inr (exists_separatedBy (fun e => hS.fst_ne_snd hPQ (congrArg (point s) e))
      hflat fun M U V T hM hU hV hUV hT hTM h => ?_))
    have hM' : (0 : ℝ) < M := Int.cast_pos.2 hM
    have hx := exists_common_point hs hM hU hV hUV h
    have hxs : point s P + ((T : ℝ) / M) • (point s Q - point s P) ∈
        segment ℝ (point s P) (point s Q) :=
      mem_segment_iff.2 ⟨T / M, by positivity, (div_le_one hM').2 (by exact_mod_cast hTM), rfl⟩
    obtain ⟨h1, h2⟩ := hS.inter _ hAB _ hPQ (fun e => hbase (by
      have := Prod.ext_iff.1 e
      exact Prod.ext (point_injective hs this.1.symm) (point_injective hs this.2.symm))) _
      (htri _ hx ⟨_, hPQ, hxs⟩) hxs
    have hsub : point s Q - point s P ≠ 0 := fun h3 => hS.fst_ne_snd hPQ (sub_eq_zero.1 h3).symm
    rcases h2 with h2 | h2
    · refine Or.inl ⟨?_, ?_⟩
      · have := (smul_eq_zero.1 (add_eq_left.1 h2)).resolve_right hsub
        exact_mod_cast (div_eq_zero_iff.1 this).resolve_right hM'.ne'
      · rw [h2] at h1
        exact h1.imp (fun e => point_injective hs e) fun e => point_injective hs e
    · refine Or.inr ⟨?_, ?_⟩
      · have : (T : ℝ) / M = 1 := smul_left_injective ℝ hsub (by
          change ((T : ℝ) / M) • (point s Q - point s P) = (1 : ℝ) • (point s Q - point s P)
          rw [one_smul]
          exact eq_sub_of_add_eq' h2)
        exact_mod_cast (div_eq_one_iff_eq hM'.ne').1 this
      · rw [h2] at h1
        exact h1.imp (fun e => point_injective hs e) fun e => point_injective hs e

/-- The edges do not depend on the first vertices of the components. -/
theorem edges_of_isRotated {P P' : PolyLink n} (h : ∀ i, (P i).IsRotated (P' i)) :
    P.edges = P'.edges :=
  Set.ext fun _ => exists_congr fun i => mem_edgeList_of_isRotated (h i)

/-- The point set does not depend on the first vertices of the components. -/
theorem carrier_of_isRotated {P P' : PolyLink n} (h : ∀ i, (P i).IsRotated (P' i)) :
    P.carrier = P'.carrier := by
  rw [carrier, carrier, edges_of_isRotated h]

/-- An embedded link is so with other first vertices. -/
theorem embedded_of_isRotated {P P' : PolyLink n} (hP : P.Embedded)
    (h : ∀ i, (P i).IsRotated (P' i)) : P'.Embedded where
  three_le i := (h i).perm.length_eq ▸ hP.three_le i
  nodup i := (h i).nodup_iff.1 (hP.nodup i)
  disjoint i j hij v hv hv' := hP.disjoint i j hij v ((h i).mem_iff.2 hv) ((h j).mem_iff.2 hv')
  inter := edges_of_isRotated h ▸ hP.inter

/-- An elementary move does not see the first vertices of its result. -/
theorem isElementaryMove_of_isRotated {P P' P'' : PolyLink n} (hP : IsElementaryMove P P')
    (h : ∀ i, (P' i).IsRotated (P'' i)) : IsElementaryMove P P'' := by
  refine ⟨hP.1, embedded_of_isRotated hP.2.1 h, ?_⟩
  rcases hP.2.2 with ⟨Q, hm, hQ⟩ | ⟨Q, ⟨i, A, B, C, l, hr, rfl, hC⟩, hQ⟩
  · exact Or.inl ⟨Q, hm, fun i => (hQ i).trans (h i)⟩
  · refine Or.inr ⟨_, ⟨i, A, B, C, l, (h i).symm.trans hr, rfl, carrier_of_isRotated h ▸ hC⟩,
      fun j => ?_⟩
    have := hQ j
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self] at this ⊢
    · rw [Function.update_of_ne hj] at this ⊢
      exact (h j).symm.trans this

/-- **The steps that pass the check are the elementary moves** between polygonal links with integer
vertices, up to the first vertices of the components. -/
theorem isElementaryMove_iff (hs : 0 < s) {S T : List (List Point)} (hS : S.length = n) :
    IsElementaryMove (polyLink n s S) (polyLink n s T) ↔
      (polyLink n s S).Embedded ∧ ∃ st U, applyStep S st = some U ∧
        ∀ i, (polyLink n s U i).IsRotated (polyLink n s T i) := by
  have hrot : ∀ {S : List (List Point)} {i : Fin n} {k : ℕ} {l : List R3},
      (polyLink n s S i).rotate k = l → ((S.getD i []).rotate k).map (point s) = l := fun h => by
    rw [List.map_rotate]
    exact h
  constructor
  · rintro ⟨hSe, hTe, ⟨Q, ⟨i, A, B, C, l, ⟨k, hk⟩, rfl, hC⟩, hQ⟩ |
      ⟨Q, ⟨i, A, B, C, l, hr, rfl, hC⟩, hQ⟩⟩
    · -- a vertex is put in
      refine ⟨hSe, ?_⟩
      obtain ⟨A, t, hAt, rfl, ht⟩ := List.map_eq_cons_iff.1 (hrot hk)
      obtain ⟨B, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 ht
      obtain ⟨C, -, rfl⟩ : ∃ C' ∈ T.getD i [], point s C' = C := List.mem_map.1 ((hQ i).mem_iff.1
        (by simp))
      have hc := canInsert_of_move hs hS hSe (mem_edges_of_isRotated ⟨k, hk⟩) hC
      refine ⟨.insert i k C, S.set i (A :: C :: B :: l), ?_, fun j => ?_⟩
      · simp only [applyStep, hAt]
        rw [if_pos hc]
      · rw [polyLink_set hS]
        exact hQ j
    · -- a vertex is taken away
      refine ⟨hSe, ?_⟩
      obtain ⟨D, l, rfl⟩ : ∃ D l', l = D :: l' := by
        refine List.exists_cons_of_ne_nil fun h0 => ?_
        have := hr.perm.length_eq ▸ hTe.three_le i
        simp [h0] at this
      have hi := (hQ i).symm
      rw [Function.update_self] at hi
      obtain ⟨k, hk⟩ := hi
      obtain ⟨A, t, hAt, rfl, h1⟩ := List.map_eq_cons_iff.1 (hrot hk)
      obtain ⟨C, t, rfl, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
      obtain ⟨B, t, rfl, rfl, h3⟩ := List.map_eq_cons_iff.1 h2
      obtain ⟨D, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h3
      have hTU : ∀ j, (polyLink n s T j).IsRotated
          (polyLink n s (S.set i (A :: B :: D :: l)) j) := by
        intro j
        rw [polyLink_set hS]
        have := hQ j
        by_cases hj : j = i
        · subst hj
          rwa [Function.update_self]
        · rwa [Function.update_of_ne hj] at this ⊢
      have hc := canInsert_of_move hs (by simpa using hS) (embedded_of_isRotated hTe hTU)
        (edges_of_isRotated hTU ▸ mem_edges_of_isRotated hr) (carrier_of_isRotated hTU ▸ hC)
      refine ⟨.delete i k, S.set i (A :: B :: D :: l), ?_, fun j => (hTU j).symm⟩
      simp only [applyStep, hAt]
      rw [if_pos hc]
  · rintro ⟨hSe, st, U, h, hU⟩
    exact isElementaryMove_of_isRotated (isElementaryMove_of_applyStep hs hS hSe h) hU

end Published3.Links.PolygonSteps
