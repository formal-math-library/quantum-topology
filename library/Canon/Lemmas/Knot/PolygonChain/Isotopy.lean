/-
Soundness of the integer certificates of triangle moves.
-/
import Canon.Lemmas.Knot.PolygonChain.Check
import Canon.Lemmas.Knot.PolygonChain.Class
import Mathlib.Data.List.GetD

/-!
# Checked chains of triangle moves keep the class of the nearby smooth links

## Main definitions and results

* `Knot.PolygonChain.polyLink`: the polygonal link of a state with integer vertices.
* `Knot.PolygonChain.IsValid.embedded`: a valid state is embedded.
* `Knot.PolygonChain.spec_of_run`: a checked chain keeps the link embedded and keeps the class of the
  nearby smooth links.
* `Knot.PolygonChain.polyLink_comp`: selecting components of a state.
-/

open scoped Manifold

open PolyLink

namespace Knot.PolygonChain

/-- The point of space with the given integer coordinates in the unit of length `s`. -/
noncomputable def point (s : ℝ) (p : Point) : R3 := !₂[s * p.1, s * p.2.1, s * p.2.2]

/-- The polygonal link of a state in the unit of length `s`. -/
noncomputable def polyLink (n : ℕ) (s : ℝ) (S : List (List Point)) : PolyLink n :=
  fun i => (S.getD i []).map (point s)

@[simp] theorem point_zero (s : ℝ) (p : Point) : point s p 0 = s * p.1 := by simp [point]

@[simp] theorem point_one (s : ℝ) (p : Point) : point s p 1 = s * p.2.1 := by simp [point]

@[simp] theorem point_two (s : ℝ) (p : Point) : point s p 2 = s * p.2.2 := by simp [point]

variable {s : ℝ}

theorem point_injective (hs : 0 < s) : Function.Injective (point s) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h0 := congrArg (fun q : R3 => q 0) h
  have h1 := congrArg (fun q : R3 => q 1) h
  have h2 := congrArg (fun q : R3 => q 2) h
  simp only [point_zero, point_one, point_two] at h0 h1 h2
  rw [mul_right_inj' hs.ne', Int.cast_inj] at h0 h1 h2
  simp [h0, h1, h2]

theorem edgeList_map (l : List Point) :
    edgeList (l.map (point s)) = (edgesOf l).map (Prod.map (point s) (point s)) := by
  rw [edgeList, edgesOf, ← List.map_rotate, List.zip_map]

variable {n : ℕ}

/-- An edge of the polygonal link of a state comes from an edge of the state. -/
theorem exists_of_mem_edges {S : List (List Point)} {e : R3 × R3}
    (he : e ∈ (polyLink n s S).edges) :
    ∃ e₀ ∈ allEdges S, e = (point s e₀.1, point s e₀.2) := by
  obtain ⟨i, hi⟩ := he
  rw [polyLink, edgeList_map, List.mem_map] at hi
  obtain ⟨e₀, he₀, rfl⟩ := hi
  refine ⟨e₀, List.mem_flatMap.2 ⟨S.getD i [], ?_, he₀⟩, rfl⟩
  rcases lt_or_ge (i : ℕ) S.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · rw [List.getD_eq_default _ _ h] at he₀
    simp [edgesOf] at he₀

/-- The functional of an integer vector. -/
noncomputable def functional (w : Point) (x : R3) : ℝ := w.1 * x 0 + w.2.1 * x 1 + w.2.2 * x 2

theorem functional_point (w p : Point) : functional w (point s p) = s * (dot w p : ℤ) := by
  simp [functional, dot]
  ring

theorem ltB_iff (a b : ℤ) : ltB a b = true ↔ a < b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [ltB] <;> omega

theorem beside_iff (a b c p q : ℤ) : beside a b c p q = true ↔
    ((((((a < p ∧ b < p) ∧ c < p) ∧ a < q) ∧ b < q) ∧ c < q) ∨
      (((((p < a ∧ p < b) ∧ p < c) ∧ q < a) ∧ q < b) ∧ q < c)) := by
  simp only [beside]
  by_cases h : a < p
  · simp [(ltB_iff a p).2 h, ltB_iff, h, not_lt.2 h.le]
  · have h' : ltB a p = false := Bool.eq_false_iff.2 fun e => h ((ltB_iff a p).1 e)
    simp [h', ltB_iff, h, and_assoc]

private theorem convex_lt {r p q u v : ℝ} (hp : r < p) (hq : r < q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v = 1) : r < u * p + v * q := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_add] at h
    simpa [h] using hq
  · obtain rfl : u = 1 - v := by linarith
    nlinarith [mul_pos hu (sub_pos.2 hp), mul_nonneg hv (sub_pos.2 hq).le]

private theorem convex₃_lt {p q r t a b c : ℝ} (hp : p < t) (hq : q < t) (hr : r < t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a * p + b * q + c * r < t := by
  obtain rfl : a = 1 - b - c := by linarith
  rcases ha.eq_or_lt with h0 | h0
  · rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : c = 1 := by linarith
      linarith
    · nlinarith [mul_pos hb (sub_pos.2 hq), mul_nonneg ha (sub_pos.2 hp).le,
        mul_nonneg hc (sub_pos.2 hr).le]
  nlinarith [mul_pos h0 (sub_pos.2 hp), mul_nonneg hb (sub_pos.2 hq).le,
    mul_nonneg hc (sub_pos.2 hr).le]

/-- A separated segment meets the triangle only in an end which is an end of the base. -/
theorem eq_endpoint_of_separatedBy (hs₀ : 0 < s) {w A B C P Q : Point} (h : SeparatedBy w A B C P Q) {x : R3}
    (hx : x ∈ triangle (point s A) (point s B) (point s C)) (hs : x ∈ segment ℝ (point s P) (point s Q)) :
    (x = point s A ∨ x = point s B) ∧ (x = point s P ∨ x = point s Q) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hxT⟩ := hx
  obtain ⟨u, v, hu, hv, huv, hxS⟩ := hs
  have hT : functional w x = a * functional w (point s A) + b * functional w (point s B) +
      c * functional w (point s C) := by
    rw [hxT]
    simp only [functional, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hS : functional w x = u * functional w (point s P) + v * functional w (point s Q) := by
    rw [← hxS]
    simp only [functional, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [functional_point] at hT hS
  obtain ⟨z, hT, hS⟩ : ∃ z, z = a * ((dot w A : ℤ) : ℝ) + b * (dot w B : ℤ) + c * (dot w C : ℤ) ∧
      z = u * ((dot w P : ℤ) : ℝ) + v * (dot w Q : ℤ) :=
    ⟨_, rfl, mul_left_cancel₀ hs₀.ne' (by linear_combination hS - hT)⟩
  have hendP : v = 0 → x = point s P := fun h0 => by
    have h1 : u = 1 := by linarith
    rw [← hxS, h0, h1]
    simp
  have hendQ : u = 0 → x = point s Q := fun h0 => by
    have h1 : v = 1 := by linarith
    rw [← hxS, h0, h1]
    simp
  rcases h with h | ⟨hP, h⟩ | ⟨hQ, h⟩
  · exfalso
    rw [beside_iff] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · have key : ∀ {r : ℤ}, r < dot w P → r < dot w Q → (r : ℝ) < z := fun hP hQ => by
        rw [hS]
        exact convex_lt (Int.cast_lt.2 hP) (Int.cast_lt.2 hQ) hu hv huv
      exact (convex₃_lt (key h1 h4) (key h2 h5) (key h3 h6) ha hb hc habc).ne hT.symm
    · have key : ∀ {r : ℤ}, dot w P < r → dot w Q < r → -(r : ℝ) < -z := fun hP hQ => by
        rw [hS, neg_add, ← mul_neg, ← mul_neg]
        exact convex_lt (neg_lt_neg (Int.cast_lt.2 hP)) (neg_lt_neg (Int.cast_lt.2 hQ)) hu hv huv
      refine (convex₃_lt (key h1 h4) (key h2 h5) (key h3 h6) ha hb hc habc).ne ?_
      rw [hT]
      ring
  · have hxP : x = point s P := hendP ?_
    · refine ⟨?_, Or.inl hxP⟩
      rcases hP with rfl | rfl
      exacts [Or.inl hxP, Or.inr hxP]
    · by_contra hv0
      have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      obtain rfl : u = 1 - v := by linarith
      obtain rfl : a = 1 - b - c := by linarith
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      all_goals
        nlinarith [mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h1) ha,
          mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h2) hb,
          mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h3) hc,
          mul_lt_mul_of_pos_left (Int.cast_lt (R := ℝ) |>.2 h4) hvpos]
  · have hxQ : x = point s Q := hendQ ?_
    · refine ⟨?_, Or.inr hxQ⟩
      rcases hQ with rfl | rfl
      exacts [Or.inl hxQ, Or.inr hxQ]
    · by_contra hu0
      have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      obtain rfl : v = 1 - u := by linarith
      obtain rfl : a = 1 - b - c := by linarith
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      all_goals
        nlinarith [mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h1) ha,
          mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h2) hb,
          mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.2 h3) hc,
          mul_lt_mul_of_pos_left (Int.cast_lt (R := ℝ) |>.2 h4) hupos]

/-- A segment apart from a triangle is its base or meets it only in a common end with it. -/
theorem eq_base_or_endpoint_of_apart (hs₀ : 0 < s) {A B C P Q : Point} (h : Apart A B C P Q) {x : R3}
    (hx : x ∈ triangle (point s A) (point s B) (point s C)) (hs : x ∈ segment ℝ (point s P) (point s Q)) :
    (P, Q) = (A, B) ∨ (x = point s A ∨ x = point s B) ∧ (x = point s P ∨ x = point s Q) := by
  rcases h with h | h | ⟨w, -, h⟩
  · right
    simp only [boxApart, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact eq_endpoint_of_separatedBy hs₀ (w := (1, 0, 0)) (Or.inl (by simpa [dot] using h)) hx hs
    · exact eq_endpoint_of_separatedBy hs₀ (w := (0, 1, 0)) (Or.inl (by simpa [dot] using h)) hx hs
    · exact eq_endpoint_of_separatedBy hs₀ (w := (0, 0, 1)) (Or.inl (by simpa [dot] using h)) hx hs
  · exact Or.inl h
  · exact Or.inr (eq_endpoint_of_separatedBy hs₀ h hx hs)

/-- A valid state is embedded. -/
theorem IsValid.embedded (hs : 0 < s) {S : List (List Point)} (h : IsValid S) (hlen : S.length = n) :
    (polyLink n s S).Embedded := by
  obtain ⟨h3, hnd, hapart⟩ := h
  have hget : ∀ i : Fin n, S.getD i [] = S[(i : ℕ)]'(hlen ▸ i.isLt) := fun i =>
    List.getD_eq_getElem _ _ _
  rw [List.nodup_flatten] at hnd
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij v hv hv' => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · rw [polyLink, List.length_map, hget i]
    exact h3 _ (List.getElem_mem _)
  · refine (List.nodup_map_iff (point_injective hs)).2 ?_
    rw [hget i]
    exact hnd.1 _ (List.getElem_mem _)
  · simp only [polyLink, hget, List.mem_map] at hv hv'
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨p', hp', he⟩ := hv'
    rw [point_injective hs he] at hp'
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp hp'
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp' hp
  · obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := exists_of_mem_edges he
    obtain ⟨⟨P', Q'⟩, hPQ', rfl⟩ := exists_of_mem_edges he'
    rcases eq_base_or_endpoint_of_apart hs (hapart _ hPQ _ hPQ')
      (segment_subset_triangle _ _ _ hx) hx' with h1 | h1
    · cases h1
      exact absurd rfl hne
    · exact h1

/-- The triangle of a checked insertion meets the link only in its base. -/
theorem CanInsert.mem_segment (hs : 0 < s) {S : List (List Point)} {A B C : Point} (h : CanInsert S A B C)
    {x : R3} (hx : x ∈ triangle (point s A) (point s B) (point s C))
    (hxS : x ∈ (polyLink n s S).carrier) : x ∈ segment ℝ (point s A) (point s B) := by
  obtain ⟨e, he, hxe⟩ := hxS
  obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := exists_of_mem_edges he
  rcases eq_base_or_endpoint_of_apart hs (h.2 _ hPQ) hx hxe with h1 | ⟨rfl | rfl, -⟩
  · cases h1
    exact hxe
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- A checked insertion is a move. -/
theorem CanInsert.move (hs : 0 < s) {S : List (List Point)} {A B C : Point} (h : CanInsert S A B C)
    {i : Fin n} {l : List R3} (hrot : (polyLink n s S i).IsRotated (point s A :: point s B :: l)) :
    Move (polyLink n s S)
      (Function.update (polyLink n s S) i (point s A :: point s C :: point s B :: l)) := by
  refine ⟨i, point s A, point s B, point s C, l, hrot, rfl, ?_⟩
  by_cases hv : vecProd (diff B A) (diff C A) = (0, 0, 0)
  · left
    obtain ⟨h1, h2⟩ := h.1.resolve_left (not_not_intro hv)
    simp only [vecProd, diff, Prod.mk.injEq] at hv
    obtain ⟨e0, e1, e2⟩ := hv
    have g0 := congrArg (Int.cast : ℤ → ℝ) e0
    have g1 := congrArg (Int.cast : ℤ → ℝ) e1
    have g2 := congrArg (Int.cast : ℤ → ℝ) e2
    have gu : (0 : ℝ) < ((dot (diff C A) (diff B A) : ℤ) : ℝ) := by exact_mod_cast h1
    have gd : ((dot (diff C A) (diff B A) : ℤ) : ℝ) < ((dot (diff B A) (diff B A) : ℤ) : ℝ) := by
      exact_mod_cast h2
    set U : ℝ := ((dot (diff C A) (diff B A) : ℤ) : ℝ) with hU
    set D : ℝ := ((dot (diff B A) (diff B A) : ℤ) : ℝ) with hD
    have hD0 : (0 : ℝ) < D := gu.trans gd
    refine mem_openSegment_iff.2 ⟨U / D, div_pos gu hD0, (div_lt_one hD0).2 gd, ?_⟩
    simp only [dot, diff] at hU hD
    push_cast at g0 g1 g2 hU hD
    apply ext3 <;> simp only [lineMap_apply', point_zero, point_one, point_two] <;>
      field_simp <;> rw [hU, hD]
    · linear_combination (((B.2.1 : ℝ) - A.2.1) * g2 - ((B.2.2 : ℝ) - A.2.2) * g1) * (-1)
    · linear_combination (((B.2.2 : ℝ) - A.2.2) * g0 - ((B.1 : ℝ) - A.1) * g2) * (-1)
    · linear_combination (((B.1 : ℝ) - A.1) * g1 - ((B.2.1 : ℝ) - A.2.1) * g0) * (-1)
  · right
    refine ⟨fun t ht => hv ?_, fun x hx hxS => h.mem_segment hs hx hxS⟩
    have e0 := congrArg (fun q : R3 => q 0) ht
    have e1 := congrArg (fun q : R3 => q 1) ht
    have e2 := congrArg (fun q : R3 => q 2) ht
    simp only [lineMap_apply', point_zero, point_one, point_two] at e0 e1 e2
    rw [← mul_sub, mul_left_comm, ← mul_add, mul_right_inj' hs.ne'] at e0 e1 e2
    simp only [vecProd, diff, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> apply Int.cast_injective (α := ℝ) <;> push_cast <;> simp only [e0, e1, e2] <;>
      ring

theorem polyLink_set {S : List (List Point)} (hlen : S.length = n) (i : Fin n) (l : List Point) :
    polyLink n s (S.set i l) = Function.update (polyLink n s S) i (l.map (point s)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    have hj : (j : ℕ) < S.length := by rw [hlen]; exact j.isLt
    simp [polyLink, List.getElem?_set_self hj]
  · rw [Function.update_of_ne hji]
    simp [polyLink, List.getElem?_set_ne (fun e : (i : ℕ) = j => hji (Fin.ext e).symm)]

/-- The rotation of a component named by a step. -/
theorem exists_component {S : List (List Point)} (hlen : S.length = n) {i k : ℕ} {A : Point}
    {l : List Point} (h : (S.getD i []).rotate k = A :: l) :
    ∃ j : Fin n, (j : ℕ) = i ∧ (polyLink n s S j).IsRotated ((A :: l).map (point s)) := by
  rcases lt_or_ge i n with hi | hi
  · exact ⟨⟨i, hi⟩, rfl, k, by rw [← h, List.map_rotate]; rfl⟩
  · rw [List.getD_eq_default _ _ (hlen ▸ hi)] at h
    simp at h

/-- A checked deletion leaves an embedded link. -/
theorem embedded_delete (hs : 0 < s) {S : List (List Point)} (hlen : S.length = n) {i : Fin n} {A B C D : Point}
    {l : List Point} (hS : (polyLink n s S).Embedded)
    (hrot : (polyLink n s S i).IsRotated ((A :: C :: B :: D :: l).map (point s)))
    (h : CanInsert (S.set i (A :: B :: D :: l)) A B C) :
    (polyLink n s (S.set i (A :: B :: D :: l))).Embedded := by
  set T := S.set i (A :: B :: D :: l)
  have hT : polyLink n s T = Function.update (polyLink n s S) i ((A :: B :: D :: l).map (point s)) :=
    polyLink_set hlen i _
  have hi : polyLink n s T i = (A :: B :: D :: l).map (point s) := by rw [hT, Function.update_self]
  have hj : ∀ j, j ≠ i → polyLink n s T j = polyLink n s S j := fun j hji => by
    rw [hT, Function.update_of_ne hji]
  have hsub : ∀ j, ∀ v ∈ polyLink n s T j, v ∈ polyLink n s S j := by
    intro j v hv
    by_cases hji : j = i
    · subst hji
      rw [hi] at hv
      refine hrot.mem_iff.2 ?_
      simp only [List.map_cons, List.mem_cons] at hv ⊢
      tauto
    · rwa [hj j hji] at hv
  have hedge : ∀ e ∈ (polyLink n s T).edges, e = (point s A, point s B) ∨ e ∈ (polyLink n s S).edges := by
    rintro e ⟨j, he⟩
    by_cases hji : j = i
    · subst hji
      rw [hi, List.map_cons, List.map_cons, edgeList_cons_cons] at he
      rcases List.mem_cons.1 he with he | he
      · exact Or.inl he
      · refine Or.inr ⟨j, (mem_edgeList_of_isRotated hrot).2 ?_⟩
        rw [List.map_cons, List.map_cons, List.map_cons, edgeList_cons_cons_cons]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    · exact Or.inr ⟨j, by rwa [hj j hji] at he⟩
  have hnew : ∀ e ∈ (polyLink n s T).edges, e ≠ (point s A, point s B) →
      ∀ x ∈ segment ℝ (point s A) (point s B), x ∈ segment ℝ e.1 e.2 →
        (x = point s A ∨ x = point s B) ∧ (x = e.1 ∨ x = e.2) := by
    intro e he hne x hx hxe
    obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := exists_of_mem_edges he
    refine (eq_base_or_endpoint_of_apart hs (h.2 _ hPQ) (segment_subset_triangle _ _ _ hx)
      hxe).resolve_left fun h1 => hne ?_
    cases h1
    rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk v hv hv' =>
    hS.disjoint j k hjk v (hsub j v hv) (hsub k v hv'), fun e he e' he' hne x hx hx' => ?_⟩
  · by_cases hji : j = i
    · rw [hji, hi]
      simp
    · rw [hj j hji]
      exact hS.three_le j
  · by_cases hji : j = i
    · subst hji
      rw [hi]
      have := hrot.nodup_iff.1 (hS.nodup j)
      simp only [List.map_cons] at this ⊢
      exact this.sublist (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))
    · rw [hj j hji]
      exact hS.nodup j
  · rcases hedge e he with rfl | h1
    · exact hnew e' he' hne.symm x hx hx'
    rcases hedge e' he' with rfl | h2
    · exact (hnew e he hne x hx' hx).symm
    exact hS.inter e h1 e' h2 hne x hx hx'

/-- A checked step keeps the link embedded and keeps its class. -/
theorem applyStep_spec (hs : 0 < s) {S T : List (List Point)} {st : Step} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (h : applyStep S st = some T) :
    T.length = n ∧ (polyLink n s T).Embedded ∧
      ∀ L, IsRoundedBy (polyLink n s S) L → IsRoundedBy (polyLink n s T) L := by
  cases st with
  | insert i k C =>
    simp only [applyStep] at h
    split at h
    · rename_i A B l hrot
      split_ifs at h with hc
      cases h
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have hm := hc.move hs (i := j) (l := l.map (point s)) hr
      have e : polyLink n s (S.set j (A :: C :: B :: l)) =
          Function.update (polyLink n s S) j (point s A :: point s C :: point s B :: l.map (point s)) :=
        polyLink_set hlen j _
      rw [e]
      exact ⟨by simpa using hlen, hm.embedded hS, fun L hL => hL.move hS hm⟩
    · cases h
  | delete i k =>
    simp only [applyStep] at h
    split at h
    · rename_i A C B D l hrot
      split_ifs at h with hc
      cases h
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have hlen' : (S.set j (A :: B :: D :: l)).length = n := by simpa using hlen
      have hT := embedded_delete hs hlen hS hr hc
      have hi : polyLink n s (S.set j (A :: B :: D :: l)) j = (A :: B :: D :: l).map (point s) := by
        rw [polyLink_set hlen, Function.update_self]
      have hm := hc.move hs (i := j) (l := (D :: l).map (point s)) (by rw [hi]; rfl)
      refine ⟨hlen', hT, fun L hL => ?_⟩
      obtain ⟨L₀, h₀⟩ := exists_isRoundedBy hT
      refine IsRoundedBy.of_move (hL.of_isRotated fun i' => ?_) hT hm h₀
      by_cases hij : i' = j
      · subst hij
        rw [Function.update_self]
        exact hr
      · rw [Function.update_of_ne hij, polyLink_set hlen, Function.update_of_ne hij]
    · cases h

/-- A checked chain keeps the link embedded and keeps the class of the nearby smooth links. -/
theorem spec_of_run (hs : 0 < s) {steps : List Step} {S T : List (List Point)} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (h : run steps S = some T) :
    T.length = n ∧ (polyLink n s T).Embedded ∧
      ∀ L, IsRoundedBy (polyLink n s S) L → IsRoundedBy (polyLink n s T) L := by
  induction steps generalizing S with
  | nil =>
    cases h
    exact ⟨hlen, hS, fun L hL => hL⟩
  | cons st steps ih =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2, h3⟩ := applyStep_spec hs hlen hS hU
    obtain ⟨g1, g2, g3⟩ := ih h1 h2 h
    exact ⟨g1, g2, fun L hL => g3 L (h3 L hL)⟩

/-- Selected components of a state. -/
theorem polyLink_comp {m : ℕ} {S S' : List (List Point)} (f : Fin m ↪ Fin n)
    (h : ∀ j : Fin m, S'.getD j [] = S.getD (f j) []) :
    polyLink m s S' = fun j => polyLink n s S (f j) := by
  funext j
  exact congrArg (List.map (point s)) (h j)

end Knot.PolygonChain
