/-
Lemmas only: the rim of a square complex is in the class of its boundary curve.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Complex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.InsetClass

/-!
# The class of the rim

At a vertex of the curve of a square complex the squares are met one after the other by crossing
inner sides: the first has the edge of the curve into the vertex, the last the edge out of it, and
as they hold no loop there is no other.  So they are a fan, the rim is the inset of the curve
along these fans, and it is in the class of the curve.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.hasCurveClass_rim`
-/

open scoped Manifold
open Grid.Cubical PolyLink

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- Opposite corners of a square are no neighbours. -/
theorem not_adjacent_signedCorner_add_two (s : Square) (τ : ℤˣ) (k : Fin 4) :
    ¬Adjacent (signedCorner s τ k) (signedCorner s τ (k + 2)) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [signedCorner, Adjacent, Square.middle₁, Square.middle₂, Square.top]

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ)

/-- The corner met across the side that leaves a corner. -/
noncomputable def crossing (p : κ × Fin 4) : κ × Fin 4 :=
  ((C.partner p.1 p.2).1, (C.partner p.1 p.2).2 + 1)

/-- The corners before and after a corner of a square. -/
theorem corner_add (t : κ) (k : Fin 4) :
    C.corner t (k + 3 + 1) = C.corner t k ∧ C.corner t (k + 1 + 3) = C.corner t k := by
  constructor <;> rw [add_assoc] <;> simp

/-- Crossing an inner side stays at the vertex, on the side crossed. -/
theorem crossing_spec {p : κ × Fin 4} (h : C.IsInner p.1 p.2) :
    C.corner (C.crossing p).1 (C.crossing p).2 = C.corner p.1 p.2 ∧
      C.corner (C.crossing p).1 ((C.crossing p).2 + 3) = C.corner p.1 (p.2 + 1) ∧
      C.IsInner (C.crossing p).1 ((C.crossing p).2 + 3) := by
  obtain ⟨-, h₁, h₂⟩ := C.partner_spec h
  have h₃ := C.isInner_partner h
  refine ⟨h₂, ?_, ?_⟩
  · rw [crossing, (C.corner_add _ _).2, h₁]
  · rw [crossing, IsInner, (C.corner_add _ _).2, (C.corner_add _ _).1]
    exact h₃

/-- Corners with one crossing are one. -/
theorem crossing_inj {p q : κ × Fin 4} (hp : C.IsInner p.1 p.2) (hq : C.IsInner q.1 q.2)
    (e : C.crossing p = C.crossing q) : p = q := by
  simp only [crossing, Prod.mk.injEq, add_left_inj] at e
  have h := C.partner_partner hp
  rw [e.1, e.2, C.partner_partner hq] at h
  exact h.symm

/-- The sides at a corner are at right angles. -/
theorem isCornerAt (t : κ) (k : Fin 4) :
    IsCornerAt (C.corner t k) (C.corner t (k + 3)) (C.corner t (k + 1)) := by
  refine ⟨?_, adjacent_signedCorner _ _ k, fun e => ?_, fun ⟨e₁, e₂, e₃⟩ => ?_⟩
  · have h : Adjacent (C.corner t (k + 3)) (C.corner t (k + 3 + 1)) :=
      adjacent_signedCorner _ _ (k + 3)
    rw [(C.corner_add t k).1] at h
    exact h.symm
  · exact absurd (C.corner_injective t e) (by fin_cases k <;> decide)
  · obtain ⟨f₁, f₂, f₃⟩ := signedCorner_add_two (C.sq t) (C.sgn t) k
    have e : C.corner t (k + 2) = C.corner t k := by
      simp only [corner] at e₁ e₂ e₃ ⊢
      exact Vertex.ext (by omega) (by omega) (by omega)
    exact absurd (C.corner_injective t e) (by fin_cases k <;> decide)

/-- The point of the rim at a corner is the fourth vertex of its small square. -/
theorem rimPoint_corner (t : κ) (k : Fin 4) (h) :
    C.rimPoint ⟨(t, k, false), h⟩ =
      cornerPoint (C.corner t k) (C.corner t (k + 3)) (C.corner t (k + 1)) := by
  simp [rimPoint, cornerPoint]
  omega

/-- The point of the rim across a side is the first point of the side. -/
theorem rimPoint_side (t : κ) (k : Fin 4) (h) :
    C.rimPoint ⟨(t, k, true), h⟩ = edgePoint 3 (C.corner t k) (C.corner t (k + 1)) 1 := by
  simp [rimPoint, edgePoint]
  omega

/-- The ends of the sides crossed one after the other from a corner. -/
noncomputable def sweep : ℕ → κ × Fin 4 → List Vertex
  | 0, p => [C.corner p.1 (p.2 + 1)]
  | m + 1, p => C.corner p.1 (p.2 + 1) :: sweep m (C.crossing p)

/-- The sides crossed start with that of the corner. -/
theorem sweep_eq_cons : ∀ (m : ℕ) (p : κ × Fin 4),
    ∃ l, C.sweep m p = C.corner p.1 (p.2 + 1) :: l
  | 0, _ => ⟨[], rfl⟩
  | _ + 1, _ => ⟨_, rfl⟩

/-- A run of crossings at a vertex: the sides crossed are inner and the last is not. -/
def IsRun (v : Vertex) (m : ℕ) (p : κ × Fin 4) : Prop :=
  (∀ i ≤ m, C.corner (C.crossing^[i] p).1 (C.crossing^[i] p).2 = v) ∧
    (∀ i < m, C.IsInner (C.crossing^[i] p).1 (C.crossing^[i] p).2) ∧
    ¬C.IsInner (C.crossing^[m] p).1 (C.crossing^[m] p).2

/-- The neighbours along a run. -/
noncomputable def runFan (m : ℕ) (p : κ × Fin 4) : List Vertex :=
  C.corner p.1 (p.2 + 3) :: C.sweep m p

/-- The members of a run of crossings. -/
theorem mem_sweep : ∀ (m : ℕ) (p : κ × Fin 4) (x : Vertex), x ∈ C.sweep m p ↔
    ∃ i ≤ m, x = C.corner (C.crossing^[i] p).1 ((C.crossing^[i] p).2 + 1)
  | 0, p, x => by simp [sweep]
  | m + 1, p, x => by
    simp only [sweep, List.mem_cons, mem_sweep m (C.crossing p)]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      exacts [⟨0, by omega, h⟩, ⟨i + 1, by omega, h⟩]
    · rintro ⟨_ | i, hi, h⟩
      exacts [.inl h, .inr ⟨i, by omega, h⟩]

/-- The next corner of a run is a run. -/
theorem IsRun.tail {v : Vertex} {m : ℕ} {p : κ × Fin 4} (h : C.IsRun v (m + 1) p) :
    C.IsRun v m (C.crossing p) :=
  ⟨fun i hi => h.1 (i + 1) (by omega), fun i hi => h.2.1 (i + 1) (by omega), h.2.2⟩

/-- A run does not come back to a corner. -/
theorem IsRun.iterate_inj {v : Vertex} {m : ℕ} {p : κ × Fin 4} (h : C.IsRun v m p) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (e : C.crossing^[i] p = C.crossing^[j] p) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi e.symm (by omega)).symm
  by_contra hne
  have e' : C.crossing^[m] p = C.crossing^[m - j + i] p := by
    rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  exact h.2.2 (e' ▸ h.2.1 _ (by omega))

/-- **A run from the edge into the vertex is a fan.** -/
theorem IsRun.isFanAt {v : Vertex} {m : ℕ} {p : κ × Fin 4} (h : C.IsRun v m p)
    (hp : ¬C.IsInner p.1 (p.2 + 3)) : IsFanAt v (C.runFan m p) := by
  refine ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := C.sweep_eq_cons m p
    simp [runFan, hl]
  · rw [C.mem_sweep]
    rintro ⟨i, hi, e⟩
    have hprev := C.next_corner hp
    rw [(C.corner_add _ _).1, show C.corner p.1 p.2 = v from h.1 0 (by omega), e] at hprev
    set q := C.crossing^[i] p
    by_cases hq : C.IsInner q.1 q.2
    · have hz : curveChain C.S C.next (C.corner q.1 (q.2 + 1)) v = 0 := by
        rw [curveChain_swap C.S C.next v, ← h.1 i hi, hq, neg_zero]
      have hmem : C.corner q.1 (q.2 + 1) ∈ C.S := C.corner_mem _ _
      have hback : ¬(v ∈ C.S ∧ C.next v = C.corner q.1 (q.2 + 1)) := fun ⟨_, hh⟩ =>
        C.curve.not_back _ hmem (by rw [hprev, hh])
      rw [curveChain, if_pos ⟨hmem, hprev⟩, if_neg hback] at hz
      norm_num at hz
    · have hn := C.next_corner hq
      rw [h.1 i hi, ← hprev] at hn
      exact C.curve.not_back _ (C.corner_mem _ _) hn
  · have hget : ∀ (m : ℕ) (p : κ × Fin 4), C.sweep m p =
        (List.range (m + 1)).map fun i =>
          C.corner (C.crossing^[i] p).1 ((C.crossing^[i] p).2 + 1) := by
      intro m
      induction m with
      | zero => intro p; simp [sweep]
      | succ m ih => intro p; rw [List.range_succ_eq_map]; simp [sweep, ih, Function.comp_def]
    rw [hget]
    refine List.nodup_range.map_on fun i hi j hj e => ?_
    rw [List.mem_range, Nat.lt_succ_iff] at hi hj
    obtain ⟨e₁, e₂⟩ := C.eq_of_side_eq ((h.1 i hi).trans (h.1 j hj).symm) e
    exact h.iterate_inj C hi hj (Prod.ext e₁ e₂)
  · clear hp
    induction m generalizing p with
    | zero =>
      simpa [runFan, sweep, ← h.1 0 le_rfl] using C.isCornerAt p.1 p.2
    | succ m ih =>
      obtain ⟨-, h₂, -⟩ := C.crossing_spec (h.2.1 0 (by omega))
      have hh := ih (h.tail C)
      simp only [Function.iterate_zero, id_eq] at h₂
      rw [runFan, h₂] at hh
      rw [runFan, sweep, List.isChain_cons_cons]
      refine ⟨?_, hh⟩
      rw [← show C.corner p.1 p.2 = v from h.1 0 (by omega)]
      exact C.isCornerAt p.1 p.2

/-- **The detour along a run is the rim.** -/
theorem IsRun.detour {v : Vertex} {m : ℕ} {p : κ × Fin 4} (h : C.IsRun v m p) :
    (fanDetour v (C.runFan m p)).head? = some (C.rimPoint ⟨(p.1, p.2, false), by simp⟩) ∧
    (fanDetour v (C.runFan m p)).getLast? =
      some (C.rimPoint ⟨((C.crossing^[m] p).1, (C.crossing^[m] p).2, false), by simp⟩) ∧
    (fanDetour v (C.runFan m p)).IsChain
      (fun x y => ∃ q, C.rimPoint q = x ∧ C.rimPoint (C.rimStep q) = y) ∧
    ∀ x, x ∈ fanDetour v (C.runFan m p) ↔ ∃ i ≤ m, ∃ b hb,
      C.rimPoint ⟨((C.crossing^[i] p).1, (C.crossing^[i] p).2, b), hb⟩ = x := by
  induction m generalizing p with
  | zero =>
    have hv : C.corner p.1 p.2 = v := h.1 0 le_rfl
    have hd : fanDetour v (C.runFan 0 p) = [C.rimPoint ⟨(p.1, p.2, false), by simp⟩] := by
      simp [runFan, sweep, fanDetour, rimPoint_corner, hv]
    refine ⟨by simp [hd], by simp [hd], by simp [hd], fun x => ?_⟩
    rw [hd, List.mem_singleton]
    constructor
    · exact fun hx => ⟨0, le_rfl, false, by simp, hx.symm⟩
    · rintro ⟨i, hi, b, hb, rfl⟩
      obtain rfl : i = 0 := by omega
      cases b
      · rfl
      · exact absurd (hb rfl) h.2.2
  | succ m ih =>
    have hv : C.corner p.1 p.2 = v := h.1 0 (by omega)
    have hi : C.IsInner p.1 p.2 := h.2.1 0 (by omega)
    obtain ⟨-, h₂, -⟩ := C.crossing_spec hi
    obtain ⟨ihh, ihl, ihc, ihm⟩ := ih (h.tail C)
    obtain ⟨l, hl⟩ := C.sweep_eq_cons m (C.crossing p)
    have hd : fanDetour v (C.runFan (m + 1) p) = C.rimPoint ⟨(p.1, p.2, false), by simp⟩ ::
        C.rimPoint ⟨(p.1, p.2, true), fun _ => hi⟩ :: fanDetour v (C.runFan m (C.crossing p)) := by
      rw [runFan, sweep, runFan, h₂, hl, rimPoint_corner, rimPoint_side, hv]
      rfl
    rw [hd]
    refine ⟨rfl, ?_, ?_, fun x => ?_⟩
    · rw [List.getLast?_cons_cons]
      rcases hdd : fanDetour v (C.runFan m (C.crossing p)) with _ | ⟨z, t⟩
      · simp [hdd] at ihh
      · rw [List.getLast?_cons_cons, ← hdd, ihl]
        rfl
    · rcases hdd : fanDetour v (C.runFan m (C.crossing p)) with _ | ⟨z, t⟩
      · simp [hdd] at ihh
      rw [hdd] at ihh ihc
      simp only [List.head?_cons, Option.some.injEq] at ihh
      refine List.isChain_cons_cons.2 ⟨⟨_, rfl, ?_⟩, List.isChain_cons_cons.2 ⟨⟨_, rfl, ?_⟩, ihc⟩⟩
      · simp [rimStep, hi]
      · rw [ihh]
        simp [rimStep, crossing]
    · simp only [List.mem_cons, ihm]
      constructor
      · rintro (rfl | rfl | ⟨i, hi', b, hb, rfl⟩)
        exacts [⟨0, by omega, false, by simp, rfl⟩, ⟨0, by omega, true, fun _ => hi, rfl⟩,
          ⟨i + 1, by omega, b, hb, rfl⟩]
      · rintro ⟨_ | i, hi', b, hb, rfl⟩
        · cases b
          exacts [.inl rfl, .inr (.inl rfl)]
        · exact .inr (.inr ⟨i, by omega, b, hb, rfl⟩)

/-- **Every vertex of the curve has a run from the edge into it, through all its corners.** -/
theorem exists_run [Finite κ] {v : Vertex} (hv : v ∈ C.S) : ∃ m p, C.IsRun v m p ∧
    ¬C.IsInner p.1 (p.2 + 3) ∧ C.corner p.1 (p.2 + 3) = C.next.symm v ∧
    C.corner (C.crossing^[m] p).1 ((C.crossing^[m] p).2 + 1) = C.next v ∧
    ∀ t k, C.corner t k = v → ∃ i ≤ m, C.crossing^[i] p = (t, k) := by
  classical
  have hu : C.next.symm v ∈ C.S := (C.curve.mem _).2 (by simpa using hv)
  obtain ⟨⟨t₀, k₀⟩, ⟨hclosed, hk₀⟩, huniq₀⟩ := C.existsUnique_closed hu
  have hp₀ : C.corner t₀ (k₀ + 1) = v := by
    rw [← C.next_corner hclosed, show C.corner t₀ k₀ = C.next.symm v from hk₀,
      Equiv.apply_symm_apply]
  set p : κ × Fin 4 := (t₀, k₀ + 1)
  have hin : ¬C.IsInner p.1 (p.2 + 3) := by
    simp only [p, IsInner, (C.corner_add _ _).2, (C.corner_add _ _).1]
    exact hclosed
  have hne : ∀ q : κ × Fin 4, C.IsInner q.1 q.2 → C.crossing q ≠ p := fun q hq e =>
    hin (e ▸ (C.crossing_spec hq).2.2)
  -- the crossings end
  have hex : ∃ m, ¬C.IsInner (C.crossing^[m] p).1 (C.crossing^[m] p).2 := by
    by_contra! hall
    have hinj : ∀ d i, C.crossing^[i] p = C.crossing^[i + d] p → d = 0 := by
      intro d i
      induction i with
      | zero =>
        intro e
        rcases d with _ | d
        · rfl
        · rw [zero_add, Function.iterate_succ_apply'] at e
          exact absurd e.symm (hne _ (hall d))
      | succ i ih =>
        intro e
        rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
        exact ih (C.crossing_inj (hall _) (hall _) e)
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => C.crossing^[i] p
    rcases Nat.lt_or_lt_of_ne hij with h | h
    · have := hinj (j - i) i (by rw [Nat.add_sub_cancel' h.le]; exact e)
      omega
    · have := hinj (i - j) j (by rw [Nat.add_sub_cancel' h.le]; exact e.symm)
      omega
  set m := Nat.find hex
  have hlt : ∀ i < m, C.IsInner (C.crossing^[i] p).1 (C.crossing^[i] p).2 := fun i hi => by
    simpa using Nat.find_min hex hi
  have hat : ∀ i ≤ m, C.corner (C.crossing^[i] p).1 (C.crossing^[i] p).2 = v := by
    intro i
    induction i with
    | zero => exact fun _ => hp₀
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', (C.crossing_spec (hlt i (by omega))).1]
      exact ih (by omega)
  have hlast : C.next v = C.corner (C.crossing^[m] p).1 ((C.crossing^[m] p).2 + 1) := by
    rw [← C.next_corner (Nat.find_spec hex), hat m le_rfl]
  refine ⟨m, p, ⟨hat, hlt, Nat.find_spec hex⟩, hin,
    by simp only [p, (C.corner_add _ _).2]; exact hk₀, hlast.symm, fun t k htk => ?_⟩
  -- the squares off the run would hold a loop
  by_contra hoff
  let _ := Fintype.ofFinite κ
  let B : Finset κ := Finset.univ.filter fun s =>
    ∃ l, C.corner s l = v ∧ ¬∃ i ≤ m, C.crossing^[i] p = (s, l)
  obtain ⟨s, hs, w, hw, huniq⟩ := C.loopFree v B ⟨t, by simpa [B] using
    (⟨k, htk, fun i hi e => hoff ⟨i, hi, e⟩⟩ : ∃ l, C.corner t l = v ∧
      ∀ i ≤ m, C.crossing^[i] p ≠ (t, l))⟩ fun s hs => by
      obtain ⟨l, rfl, -⟩ := (Finset.mem_filter.1 hs).2
      exact mem_squareVertices_signedCorner _ _ l
  obtain ⟨l, hl, hsl⟩ := (Finset.mem_filter.1 hs).2
  -- a square across an inner side is on the run
  have honrun : ∀ (r : κ) (j : Fin 4), C.corner r j = v → r ≠ s → (C.sq r).boundary v w ≠ 0 →
      ∃ i ≤ m, C.crossing^[i] p = (r, j) := by
    intro r j hj hrs hrw
    by_contra hr
    exact hrs (huniq r (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, hr⟩) hrw)
  have hnz : ∀ r a b, edgeSign C.sq C.sgn r a b = 1 →
      (C.sq r).boundary a b ≠ 0 ∧ (C.sq r).boundary b a ≠ 0 := fun r a b e => by
    have h : (C.sq r).boundary a b ≠ 0 := right_ne_zero_of_mul_eq_one e
    exact ⟨h, by rw [boundary_swap]; exact neg_ne_zero.2 h⟩
  obtain ⟨j, hj⟩ := exists_signedCorner_eq (τ := C.sgn s)
    (mem_squareVertices_of_boundary_ne_zero (u := w) (v := v)
      (by rw [boundary_swap]; exact neg_ne_zero.2 hw))
  have hadj : Adjacent (C.corner s l) (C.corner s j) := by
    rw [hl, show C.corner s j = w from hj]
    exact adjacent_of_boundary_ne_zero hw
  have hj' : j = l + 1 ∨ j = l + 3 := by
    rcases (show ∀ l j : Fin 4, j = l ∨ j = l + 1 ∨ j = l + 2 ∨ j = l + 3 by decide) l j with
      rfl | rfl | rfl | rfl
    exacts [absurd hadj (by simp [Adjacent]), .inl rfl,
      absurd hadj (not_adjacent_signedCorner_add_two _ _ _), .inr rfl]
  rcases hj' with rfl | rfl
  · by_cases hi : C.IsInner s l
    · obtain ⟨hrs, h₁, h₂⟩ := C.partner_spec hi
      have hsg := C.edgeSign_side (C.partner s l).1 (C.partner s l).2
      rw [h₁, h₂, hl, show C.corner s (l + 1) = w from hj] at hsg
      obtain ⟨i, hi', e⟩ := honrun _ _ ((C.crossing_spec (p := (s, l)) hi).1.trans hl) hrs
        (hnz _ _ _ hsg).2
      rcases i with _ | i
      · exact hne (s, l) hi e.symm
      · rw [Function.iterate_succ_apply'] at e
        exact hsl ⟨i, by omega, C.crossing_inj (hlt i (by omega)) hi e⟩
    · refine hsl ⟨m, le_rfl, ?_⟩
      exact (C.existsUnique_closed hv).unique ⟨Nat.find_spec hex, hat m le_rfl⟩ ⟨hi, hl⟩
  · by_cases hi : C.IsInner s (l + 3)
    · obtain ⟨hrs, h₁, h₂⟩ := C.partner_spec hi
      rw [(C.corner_add s l).1, hl] at h₁
      have hsg := C.edgeSign_side (C.partner s (l + 3)).1 (C.partner s (l + 3)).2
      rw [h₁, h₂, show C.corner s (l + 3) = w from hj] at hsg
      obtain ⟨i, hi', e⟩ := honrun _ _ h₁ hrs (hnz _ _ _ hsg).1
      have hinner : C.IsInner (C.crossing^[i] p).1 (C.crossing^[i] p).2 := by
        rw [e]; exact C.isInner_partner hi
      have him : i ≠ m := fun h => by
        subst h
        exact Nat.find_spec hex hinner
      refine hsl ⟨i + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', e, crossing, C.partner_partner hi]
      simp [add_assoc]
    · refine hsl ⟨0, by omega, ?_⟩
      have hnext := C.next_corner hi
      rw [(C.corner_add s l).1, hl] at hnext
      have := huniq₀ (s, l + 3) ⟨hi, (Equiv.symm_apply_eq C.next).2 hnext.symm |>.symm⟩
      simp only [Prod.mk.injEq] at this
      simp [p, ← this.1, ← this.2, add_assoc]

/-- **The rim is in the class of the curve.** -/
theorem hasCurveClass_rim [Fintype κ] {l : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 l}
    (hL : HasCurveClass C.S C.next L) : HasCurveClass C.rim C.rimNext L := by
  classical
  choose m p hrun hfirst hprev hlast hall using fun v (hv : v ∈ C.S) => C.exists_run hv
  let N : Vertex → List Vertex := fun v =>
    if hv : v ∈ C.S then C.runFan (m v hv) (p v hv) else []
  have hN : ∀ v (hv : v ∈ C.S), N v = C.runFan (m v hv) (p v hv) := fun v hv => dif_pos hv
  have hjoint : ∀ v (hv : v ∈ C.S), ∀ x ∈ (fanDetour v (N v)).getLast?,
      ∀ y ∈ (fanDetour (C.next v) (N (C.next v))).head?,
        ∃ q, C.rimPoint q = x ∧ C.rimPoint (C.rimStep q) = y := by
    intro v hv x hx y hy
    have hv' := (C.curve.mem v).1 hv
    rw [hN v hv, ((hrun v hv).detour C).2.1, Option.mem_def, Option.some.injEq] at hx
    rw [hN _ hv', ((hrun _ hv').detour C).1, Option.mem_def, Option.some.injEq] at hy
    refine ⟨_, hx, ?_⟩
    rw [← hy]
    have h := (C.existsUnique_closed hv).unique ⟨(hrun v hv).2.2, (hrun v hv).1 _ le_rfl⟩
      (y₁ := C.crossing^[m v hv] (p v hv)) (y₂ := ((p _ hv').1, (p _ hv').2 + 3))
      ⟨hfirst _ hv', (hprev _ hv').trans (C.next.symm_apply_apply v)⟩
    have hni := (hrun v hv).2.2
    rw [h] at hni
    simp [rimStep, h, hni, add_assoc]
  refine hasCurveClass_inset (N := N) C.curve hL (fun v hv => ?_) (fun v hv x hx y hy => ?_)
    (fun x => ?_) (fun v hv => ?_) fun v hv x hx y hy => ?_
  · rw [hN v hv]
    refine ⟨(hrun v hv).isFanAt C (hfirst v hv), by simp [runFan, hprev v hv], ?_⟩
    have hsl : ∀ (m : ℕ) (p : κ × Fin 4), (C.sweep m p).getLast? =
        some (C.corner (C.crossing^[m] p).1 ((C.crossing^[m] p).2 + 1)) := by
      intro m
      induction m with
      | zero => intro p; rfl
      | succ m ih =>
        intro p
        obtain ⟨l, hl⟩ := C.sweep_eq_cons m (C.crossing p)
        rw [sweep, hl, List.getLast?_cons_cons, ← hl, ih]
        rfl
    obtain ⟨r, hr⟩ := C.sweep_eq_cons (m v hv) (p v hv)
    rw [runFan, hr, List.getLast?_cons_cons, ← hr, hsl, hlast]
  · obtain ⟨q, rfl, rfl⟩ := hjoint v hv x hx y hy
    exact C.adjacent_rimPoint q
  · rw [C.mem_rim]
    constructor
    · rintro ⟨⟨⟨t, k, b⟩, hb⟩, rfl⟩
      have hv := C.corner_mem t k
      obtain ⟨i, hi, e⟩ := hall _ hv t k rfl
      refine ⟨_, hv, ?_⟩
      rw [hN _ hv, ((hrun _ hv).detour C).2.2.2]
      exact ⟨i, hi, b, by rw [e]; exact hb, by simp [e]⟩
    · rintro ⟨v, hv, hx⟩
      rw [hN v hv, ((hrun v hv).detour C).2.2.2] at hx
      obtain ⟨i, -, b, hb, rfl⟩ := hx
      exact ⟨_, rfl⟩
  · rw [hN v hv]
    refine ((hrun v hv).detour C).2.2.1.imp ?_
    rintro x y ⟨q, rfl, rfl⟩
    exact C.rimNext_rimPoint q
  · obtain ⟨q, rfl, rfl⟩ := hjoint v hv x hx y hy
    exact C.rimNext_rimPoint q

end SquareComplex

end FloerLinks.GrigsbyNi
