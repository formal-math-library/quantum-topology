import Canon.Lemmas.KLR.StendhalPicture.Class

/-!
# Violated pictures

* `KLR.StendhalPicture.isViolated_iff_exists_triple`: a picture is violated when the Stendhal triple
  at some height is.
* `KLR.StendhalPicture.Reads.isViolated_iff`: it is enough to look at the bottom and at the top of
  each piece of its stack.
-/

universe u

open scoped Topology

namespace KLR

open StendhalDiagram (Piece)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalPicture

open StrandRow

variable {P : StendhalPicture lam ν}

/-- On a line on which no two strands meet, the leftmost strand is black when the triple is
violated. -/
theorem isViolated_triple_iff {y : unitInterval}
    (hy : ∀ s t : Strand l ν, s ≠ t → P.curve s y ≠ P.curve t y) :
    (P.triple y).IsViolated ↔
      ∃ a, ∀ s, s ≠ Sum.inr a → P.curve (Sum.inr a) y < P.curve s y := by
  have hr := fits_row hy
  constructor
  · rintro ⟨j, hj⟩
    have hn : 0 < Multiset.card ν := (Nat.zero_le _).trans_lt j.isLt
    refine ⟨(P.row y).order ⟨0, hn⟩, fun s hs => ?_⟩
    rcases s with m | b
    · exact (hr.lt_kappa_iff m ⟨0, hn⟩).1 ((Nat.zero_le _).trans_lt (hj m))
    · obtain ⟨k, rfl⟩ := (P.row y).order.surjective b
      refine hr.strictMono (lt_of_le_of_ne (Nat.zero_le _) fun e => hs ?_)
      rw [← e]
  · rintro ⟨a, ha⟩
    exact ⟨(P.row y).order.symm a, fun m => (hr.lt_red_iff a m).1 (ha _ Sum.inl_ne_inr)⟩

/-- There are heights without crossings and dots in every open set of heights. -/
theorem exists_mem_forall_not_hasEvent (P : StendhalPicture lam ν) {U : Set unitInterval}
    (hU : IsOpen U) (h : U.Nonempty) : ∃ z ∈ U, ∀ e, ¬ P.HasEvent z e := by
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  have hd : Dense (Set.univ \ (L.map Prod.fst).toFinset : Set unitInterval) :=
    dense_univ.sdiff_finset _
  obtain ⟨z, hz, hz'⟩ := hd.exists_mem_open hU h
  exact ⟨z, hz', fun e he => hz.2 (by simpa using ⟨e, (hL.2.2 z e).1 he⟩)⟩

theorem curve_ne_of_forall_not_hasEvent {y : unitInterval} (hy : ∀ e, ¬ P.HasEvent y e)
    (s t : Strand l ν) (hst : s ≠ t) : P.curve s y ≠ P.curve t y :=
  fun e => hy _ (Or.inl ⟨s, t, hst, e, rfl⟩)

/-- **A picture is violated when the triple at some height is.** -/
theorem isViolated_iff_exists_triple :
    P.IsViolated ↔ ∃ y, (∀ e, ¬ P.HasEvent y e) ∧ (P.triple y).IsViolated := by
  constructor
  · rintro ⟨a, y, ha⟩
    have ho : IsOpen {z | ∀ s, s ≠ Sum.inr a → P.curve (Sum.inr a) z < P.curve s z} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (P.curve _).continuous (P.curve _).continuous
    obtain ⟨z, hz, hze⟩ := P.exists_mem_forall_not_hasEvent ho ⟨y, ha⟩
    exact ⟨z, hze, (isViolated_triple_iff (curve_ne_of_forall_not_hasEvent hze)).2 ⟨a, hz⟩⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨a, ha⟩ := (isViolated_triple_iff (curve_ne_of_forall_not_hasEvent hy)).1 h
    exact ⟨a, y, ha⟩

/-- Without crossings and dots between two heights the rows are equal. -/
theorem row_eq_row {y z : unitInterval} (hyz : y ≤ z)
    (h : ∀ u e, y ≤ u → u ≤ z → ¬ P.HasEvent u e) : P.row y = P.row z := by
  have hcl : ∀ u, y ≤ u → u ≤ z → ∀ s t : Strand l ν, s ≠ t → P.curve s u ≠ P.curve t u :=
    fun u hu hu' s t hst e => h u _ hu hu' (Or.inl ⟨s, t, hst, e, rfl⟩)
  refine ((fits_row (hcl y le_rfl hyz)).congr fun s t => ?_).eq (fits_row (hcl z hyz le_rfl))
  rcases eq_or_ne s t with rfl | hst
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact lt_iff_lt_of_ne hyz fun u hu hu' => hcl u hu hu' s t hst

/-- Above a height without crossings and dots, the triples read off are those at the top of the
pieces. -/
theorem exists_isViolated_iff (L : List (unitInterval × Sym2 (Strand l ν))) (y : unitInterval)
    (hy : ∀ e, ¬ P.HasEvent y e) (hL : L.Pairwise fun p q => p.1 < q.1) (hyL : ∀ p ∈ L, y < p.1)
    (h : ∀ z e, y < z → (P.HasEvent z e ↔ (z, e) ∈ L)) {w : List (Piece lam ν)}
    {r : StrandRow l ν} (hw : Run P.label (P.row y) (L.map Prod.snd) w r) :
    (∃ z, y ≤ z ∧ (∀ e, ¬ P.HasEvent z e) ∧ (P.triple z).IsViolated) ↔
      (P.triple y).IsViolated ∨ ∃ p ∈ w, p.top.IsViolated := by
  induction L generalizing y w with
  | nil =>
    cases hw
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    refine ⟨fun ⟨z, hz, _, hv⟩ => ?_, fun hv => ⟨y, le_rfl, hy, hv⟩⟩
    rw [← triple_row, row_eq_row hz fun u e hu _ he => ?_]
    · exact hv
    · rcases hu.eq_or_lt with rfl | hlt
      exacts [hy e he, List.not_mem_nil ((h u e hlt).1 he)]
  | cons q L ih =>
    obtain ⟨v, e⟩ := q
    obtain ⟨hvL, hL⟩ := List.pairwise_cons.1 hL
    have hyv : y < v := hyL _ List.mem_cons_self
    have hv : P.HasEvent v e := (h v e hyv).2 List.mem_cons_self
    obtain ⟨z, hvz, hz⟩ : ∃ z, v < z ∧ ∀ p ∈ L, z < p.1 := by
      cases L with
      | nil => exact ⟨1, hv.pos_and_lt.2, fun p hp => absurd hp List.not_mem_nil⟩
      | cons p L =>
        obtain ⟨z, h1, h2⟩ := exists_between (hvL p List.mem_cons_self)
        refine ⟨z, h1, fun p' hp' => ?_⟩
        rcases List.mem_cons.1 hp' with rfl | hp'
        exacts [h2, h2.trans ((List.pairwise_cons.1 hL).1 p' hp')]
    have hu : ∀ u e', y ≤ u → u ≤ z → P.HasEvent u e' → u = v ∧ e' = e := fun u e' hu hu' he => by
      rcases hu.eq_or_lt with rfl | hlt
      · exact absurd he (hy e')
      · rcases List.mem_cons.1 ((h u e' hlt).1 he) with h3 | h3
        exacts [⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩, absurd (hz _ h3) hu'.not_gt]
    have hzc : ∀ e', ¬ P.HasEvent z e' := fun e' he =>
      hvz.ne' (hu z e' (hyv.trans hvz).le le_rfl he).1
    obtain ⟨p', hp'⟩ := exists_draws hyv hvz hv hu
    obtain _ | ⟨hd, hM⟩ := hw
    rename_i p w r₁
    obtain ⟨-, rfl⟩ := hd.unique hp' rfl
    have := ih z hzc hL hz (fun u e' hzu => by
      rw [h u e' (hyv.trans (hvz.trans hzu)), List.mem_cons, or_iff_right]
      exact fun h3 => (hvz.trans hzu).ne' (congrArg Prod.fst h3)) hM
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      hd.isValid.2.2, triple_row]
    rw [or_comm (b := (P.triple z).IsViolated), ← this]
    constructor
    · rintro ⟨u, hyu, huc, hv'⟩
      rcases le_total z u with hzu | huz
      · exact Or.inr ⟨u, hzu, huc, hv'⟩
      · rcases lt_trichotomy u v with huv | rfl | huv
        · refine Or.inl ?_
          rwa [← triple_row, row_eq_row hyu fun t e' ht ht' he =>
            (ht'.trans_lt huv).ne (hu t e' ht (ht'.trans huz) he).1]
        · exact absurd hv (huc e)
        · refine Or.inr ⟨z, le_rfl, hzc, ?_⟩
          rwa [← triple_row, ← row_eq_row huz fun t e' ht ht' he =>
            (huv.trans_le ht).ne' (hu t e' (hyu.trans ht) ht' he).1]
    · rintro (hv' | ⟨u, hzu, huc, hv'⟩)
      exacts [⟨y, le_rfl, hy, hv'⟩, ⟨u, (hyv.trans hvz).le.trans hzu, huc, hv'⟩]

/-- **A picture is violated** when the triple at its bottom or at the top of one of the pieces of
its stack is. -/
theorem Reads.isViolated_iff {L : List (unitInterval × Sym2 (Strand l ν))} (h : P.Reads L)
    {w : List (Piece lam ν)} {r : StrandRow l ν}
    (hw : Run P.label (P.row 0) (L.map Prod.snd) w r) :
    P.IsViolated ↔ (P.triple 0).IsViolated ∨ ∃ p ∈ w, p.top.IsViolated := by
  rw [isViolated_iff_exists_triple, ← exists_isViolated_iff L 0 (fun _ he => he.pos_and_lt.1.false)
    h.1 (fun p hp => ((h.2 p.1 p.2).2 hp).pos_and_lt.1) (fun z e _ => h.2 z e) hw]
  simp only [unitInterval.nonneg', true_and]

/-- A picture is violated when, at some height, a black strand is on the left of all red ones. -/
theorem isViolated_iff_exists_lt :
    P.IsViolated ↔ ∃ a y, ∀ m : Fin l, P.curve (Sum.inr a) y < P.curve (Sum.inl m) y := by
  refine ⟨fun ⟨a, y, h⟩ => ⟨a, y, fun m => h _ Sum.inl_ne_inr⟩, fun ⟨a, y, h⟩ => ?_⟩
  have ho : IsOpen {z | ∀ m : Fin l, P.curve (Sum.inr a) z < P.curve (Sum.inl m) z} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun m => isOpen_lt (P.curve _).continuous (P.curve _).continuous
  obtain ⟨z, hz, hze⟩ := P.exists_mem_forall_not_hasEvent ho ⟨y, h⟩
  have : Nonempty (Fin (Multiset.card ν)) := ⟨a⟩
  obtain ⟨b, hb⟩ := Finite.exists_min fun b => P.curve (Sum.inr b) z
  refine ⟨b, z, fun s hs => ?_⟩
  rcases s with m | b'
  · exact (hb a).trans_lt (hz m)
  · exact lt_of_le_of_ne (hb b') (curve_ne_of_forall_not_hasEvent hze _ _ hs.symm)

/-- Isotopic pictures are violated together. -/
theorem Isotopic.isViolated {P' : StendhalPicture lam ν} (h : P.Isotopic P') (hP : P.IsViolated) :
    P'.IsViolated := by
  rw [isViolated_iff_exists_lt] at hP ⊢
  obtain ⟨a, y, ha⟩ := hP
  by_contra! hn
  obtain ⟨m, -⟩ := hn a 0
  let r : Strand l ν := Sum.inl ⟨0, (Nat.zero_le _).trans_lt m.isLt⟩
  have hle (z) : P'.curve r z ≤ P'.curve (Sum.inr a) z := by
    obtain ⟨m', hm'⟩ := hn a z
    rcases (Nat.zero_le (m' : ℕ)).eq_or_lt with e | hlt
    · rwa [show r = Sum.inl m' from congrArg Sum.inl (Fin.ext e)]
    · exact (P'.red_lt (m := ⟨0, _⟩) hlt z).le.trans hm'
  have hne (z) : P'.curve r z ≠ P'.curve (Sum.inr a) z := fun e => by
    obtain ⟨h0, h1, h⟩ := P'.crosses Sum.inl_ne_inr e
    have := nhdsLT_neBot_of_exists_lt ⟨_, h0⟩
    have := nhdsGT_neBot_of_exists_gt ⟨_, h1⟩
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · obtain ⟨u, hu⟩ := h.exists; exact (hle u).not_gt hu
    · obtain ⟨u, hu⟩ := h.exists; exact (hle u).not_gt hu
  have hne' (z) : P.curve (Sum.inr a) z ≠ P.curve r z := fun e => by
    obtain ⟨φ, -, -, -, h1⟩ := h
    obtain h2 | ⟨b, -, h2⟩ := (h1.hasEvent_iff (Sym2.mem_mk_left r (Sum.inr a)) z).1
      (Or.inl ⟨r, _, Sum.inl_ne_inr, e.symm, rfl⟩)
    · obtain ⟨s, t, -, h3, h4⟩ := h2
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne _ h3, hne _ h3.symm]
    · simp [r] at h2
  have h1 := (lt_iff_lt_of_ne unitInterval.nonneg' fun u _ _ => hne' u).2 (ha ⟨0, _⟩)
  exact (hle 0).not_gt ((h.lt_iff _ _ (Or.inl rfl)).1 h1)

/-- A picture is violated when the diagram that it shows has a violated triple. -/
theorem Shows.isViolated_iff {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    {hw : StendhalDiagram.IsStack w s t} (h : P.Shows (StendhalDiagram.mk w hw)) :
    P.IsViolated ↔ s.IsViolated ∨ ∃ p ∈ w, p.top.IsViolated := by
  obtain ⟨P', L, h', hL, hr⟩ := exists_reads_stack hw
  have hP : P.Isotopic P' := (h.isotopic_iff h').2 rfl
  rw [show P.IsViolated ↔ P'.IsViolated from ⟨hP.isViolated, hP.symm.isViolated⟩,
    hL.isViolated_iff hr, h'.1]

end StendhalPicture

end KLR
