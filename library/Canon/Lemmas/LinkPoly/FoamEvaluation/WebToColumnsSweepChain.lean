/-
The chain of slices of a sweep.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The chain of slices of a sweep

At a level between two end points the segments that pass it, from left to right, cut the line
into regions, whose heights form a slice.  Passing an end point changes the slice by its event.

## Main definitions

* `GlFoam.PlaneWeb.regions`: the heights of the regions cut by a list of segments.
* `GlFoam.PlaneWeb.IsLevelList`: the segments of a level, from left to right.

## Main results

* `GlFoam.PlaneWeb.HasSweep.sliceChain`: the events of a sweep form a chain of slices from an
  empty level to an empty level.
-/

namespace GlFoam

namespace PlaneWeb

variable (Γ : PlaneWeb) (ε : ℝ)

/-- The heights of the regions cut by the segments of a list, from `x` at the left. -/
noncomputable def regions (x : ℤ) : List (Fin Γ.numEdges) → List ℤ
  | [] => [x]
  | e :: l => x :: regions (x - Γ.signedThickness ε e) l

/-- The segments that pass a height, from left to right. -/
def IsLevelList (c : ℝ) (l : List (Fin Γ.numEdges)) : Prop :=
  l.Pairwise (fun e e' => Γ.abscissa ε c e < Γ.abscissa ε c e') ∧
    ∀ e, e ∈ l ↔ e ∈ Γ.crossing ε c

variable {Γ : PlaneWeb} {ε : ℝ}

/-- A list of regions begins with its left height. -/
theorem head?_regions (x : ℤ) (l : List (Fin Γ.numEdges)) :
    (Γ.regions ε x l).head? = some x := by cases l <;> rfl

/-- A list of regions is not empty. -/
theorem exists_regions_eq_cons (x : ℤ) (l : List (Fin Γ.numEdges)) :
    ∃ r, Γ.regions ε x l = x :: r := by cases l <;> exact ⟨_, rfl⟩

/-- The right height of a list of regions. -/
theorem getLast?_regions (x : ℤ) (l : List (Fin Γ.numEdges)) :
    (Γ.regions ε x l).getLast? = some (x - (l.map (Γ.signedThickness ε)).sum) := by
  induction l generalizing x with
  | nil => simp [regions]
  | cons e l ih =>
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) (x - Γ.signedThickness ε e) l
    have h' := ih (x - Γ.signedThickness ε e)
    rw [regions, hr, List.getLast?_cons_cons, ← hr, h']
    simp [sub_sub]

/-- The regions of two lists one after the other. -/
theorem exists_regions_append (x : ℤ) (A : List (Fin Γ.numEdges)) :
    ∃ A' : List ℤ, A'.length = A.length ∧ ∀ X : List (Fin Γ.numEdges),
      Γ.regions ε x (A ++ X) =
        A' ++ Γ.regions ε (x - (A.map (Γ.signedThickness ε)).sum) X := by
  induction A generalizing x with
  | nil => exact ⟨[], rfl, fun X => by simp⟩
  | cons e A ih =>
    obtain ⟨A', hA', hX⟩ := ih (x - Γ.signedThickness ε e)
    exact ⟨x :: A', by simp [hA'], fun X => by simp [regions, hX, sub_sub]⟩

/-- Neighbouring regions differ, by at most `N` in a `gl_N` web. -/
theorem isChain_regions {N : ℕ} (hN : Γ.IsGl N) (x : ℤ) (l : List (Fin Γ.numEdges)) :
    List.IsChain (fun a b => a ≠ b ∧ |a - b| ≤ (N : ℤ)) (Γ.regions ε x l) := by
  induction l generalizing x with
  | nil => simp [regions]
  | cons e l ih =>
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) (x - Γ.signedThickness ε e) l
    rw [regions, hr, List.isChain_cons_cons, ← hr]
    refine ⟨?_, ih _⟩
    have h1 := Γ.thickness_pos e
    have h2 := hN e
    rw [sub_sub_cancel, abs_le]
    simp only [signedThickness]
    split_ifs <;> omega

/-- The regions of a level whose thicknesses balance form a slice. -/
theorem isSlice_regions {N : ℕ} (hN : Γ.IsGl N) {l : List (Fin Γ.numEdges)}
    (h : (l.map (Γ.signedThickness ε)).sum = 0) : IsSlice N (Γ.regions ε 0 l) :=
  ⟨head?_regions 0 l, by simp [getLast?_regions, h], isChain_regions hN 0 l⟩

/-- A strictly increasing list is determined by its entries. -/
theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} (f : α → ℝ) :
    ∀ {l l' : List α}, l.Pairwise (fun a b => f a < f b) → l'.Pairwise (fun a b => f a < f b) →
      (∀ a, a ∈ l ↔ a ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: l, b :: l', hl, hl', h => by
    rw [List.pairwise_cons] at hl hl'
    obtain rfl : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with rfl | ha
      · rfl
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with rfl | hb
      · rfl
      exact absurd (hl.1 b hb) (not_lt.2 (hl'.1 a ha).le)
    rw [eq_of_pairwise_lt_of_mem_iff f hl.2 hl'.2 fun x => ?_]
    constructor <;> intro hx
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (hl.1 x hx) (lt_irrefl _)
      · exact hx'
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (hl'.1 x hx) (lt_irrefl _)
      · exact hx'

/-- Segments going up from one point are ordered by their slopes. -/
theorem exists_sorted_upperEnds (h : Γ.IsSweep ε) (p : ℝ × ℝ) {c : ℝ} (hc : level ε p < c)
    (hmem : ∀ e ∈ Γ.upperEnds ε p, e ∈ Γ.crossing ε c) :
    ∃ U : List (Fin Γ.numEdges), U.Pairwise (fun e e' => Γ.abscissa ε c e < Γ.abscissa ε c e') ∧
      (∀ e, e ∈ U ↔ e ∈ Γ.upperEnds ε p) ∧ U.length = (Γ.upperEnds ε p).card ∧
      ∀ u u', U = [u, u'] → Γ.heightAbove ε p = Γ.heightBefore ε p - Γ.signedThickness ε u := by
  classical
  have hend : ∀ e ∈ Γ.upperEnds ε p, Γ.abscissa ε c e = p.1 + (c - level ε p) * Γ.slope ε e :=
    fun e he => by
      rw [abscissa_eq_add (level ε p) c, h.abscissa_end (by
        rcases mem_upperEnds.1 he with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h'])]
  rcases lt_trichotomy (Γ.upperEnds ε p).card 1 with h1 | h1 | h1
  · refine ⟨[], List.Pairwise.nil, ?_, by simp; omega, by simp⟩
    simp [Finset.card_eq_zero.1 (show (Γ.upperEnds ε p).card = 0 by omega)]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    exact ⟨[a], List.pairwise_singleton _ _, by simp [ha], by simp [ha], by simp⟩
  · obtain ⟨a, b, hab, hU⟩ := Finset.card_eq_two.1
      (show (Γ.upperEnds ε p).card = 2 by have := h.upper p; omega)
    wlog hs : Γ.slope ε a ≤ Γ.slope ε b generalizing a b
    · exact this b a hab.symm (by rw [hU, Finset.pair_comm]) (le_of_not_ge hs)
    have ha := hend a (by simp [hU])
    have hb := hend b (by simp [hU])
    have hne := abscissa_ne h hab (hmem a (by simp [hU])) (c := c) (by
      rcases mem_crossing.1 (hmem b (by simp [hU])) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Set.mem_uIcc_of_le h₁.le h₂.le
      · exact Set.mem_uIcc_of_ge h₁.le h₂.le)
    have hlt : Γ.slope ε a < Γ.slope ε b :=
      lt_of_le_of_ne hs fun he => hne (by rw [ha, hb, he])
    have habs : Γ.abscissa ε c a < Γ.abscissa ε c b := by
      rw [ha, hb]
      nlinarith
    refine ⟨[a, b], by simp [habs], by simp [hU], by simp [hU, hab], ?_⟩
    rintro u u' ⟨⟩
    rw [heightAbove]
    congr 1
    refine Finset.sum_eq_single_of_mem a (Finset.mem_filter.2 ⟨by simp [hU], by simp [hU, hs]⟩)
      fun e he hea => ?_
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    simp only [hU, Finset.mem_insert, Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | rfl
    · exact absurd rfl hea
    · exact absurd (he2 a (Or.inl rfl)) (not_le.2 hlt)

/-- Across one end point the segments of a level are those left of it, those at it and those
right of it. -/
theorem IsLevelList.exists_split (h : Γ.IsSweep ε) {p : ℝ × ℝ} {c c' : ℝ}
    {l : List (Fin Γ.numEdges)} (hl : Γ.IsLevelList ε c l) (hp : p ∈ Γ.points)
    (hc : c < level ε p) (hc' : level ε p < c')
    (hsep : ∀ q ∈ Γ.points, q ≠ p → level ε q < c ∨ c' < level ε q) :
    ∃ A D U B : List (Fin Γ.numEdges), l = A ++ D ++ B ∧ Γ.IsLevelList ε c' (A ++ U ++ B) ∧
      A.length = (Γ.strandsBefore ε p).card ∧
      (A.map (Γ.signedThickness ε)).sum = -Γ.heightBefore ε p ∧
      D.length = (Γ.lowerEnds ε p).card ∧ U.length = (Γ.upperEnds ε p).card ∧
      (D.map (Γ.signedThickness ε)).sum = (U.map (Γ.signedThickness ε)).sum ∧
      (∀ u u', U = [u, u'] → Γ.heightAbove ε p = Γ.heightBefore ε p - Γ.signedThickness ε u) ∧
      ((A ++ B).Pairwise fun e e' =>
        Γ.abscissa ε (level ε p) e < Γ.abscissa ε (level ε p) e') ∧
      (∀ e ∈ A, Γ.abscissa ε (level ε p) e < p.1) ∧ (∀ e ∈ B, p.1 < Γ.abscissa ε (level ε p) e) ∧
      ∀ e, e ∈ D ∨ e ∈ U → Γ.abscissa ε (level ε p) e = p.1 := by
  classical
  have K := h.mem_crossing_iff hp hc hc' hsep
  have hlow : ∀ d ∈ Γ.lowerEnds ε p, Γ.tail d = p ∨ Γ.head d = p := fun d hd => by
    rcases mem_lowerEnds.1 hd with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h']
  have hup : ∀ d ∈ Γ.upperEnds ε p, Γ.tail d = p ∨ Γ.head d = p := fun d hd => by
    rcases mem_upperEnds.1 hd with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h']
  have hcross : ∀ {a : Fin Γ.numEdges} {r s t : ℝ}, a ∈ Γ.crossing ε r → a ∈ Γ.crossing ε s →
      t ∈ Set.uIcc r s → a ∈ Γ.crossing ε t := by
    intro a r s t hr hs ht
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_crossing.1 hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases mem_crossing.1 hs with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      first
        | exact mem_crossing.2 (Or.inl ⟨by linarith, by linarith⟩)
        | exact mem_crossing.2 (Or.inr ⟨by linarith, by linarith⟩)
  have hclosed : ∀ {a : Fin Γ.numEdges} {r t : ℝ}, a ∈ Γ.crossing ε r →
      (Γ.tail a = p ∨ Γ.head a = p) → t ∈ Set.uIcc r (level ε p) →
      t ∈ Set.uIcc (level ε (Γ.tail a)) (level ε (Γ.head a)) := by
    intro a r t hr ha ht
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_crossing.1 hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases ha with rfl | rfl <;>
      first
        | exact Set.mem_uIcc_of_le (by linarith) (by linarith)
        | exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
  -- a passing segment keeps its side of the point
  have hside : ∀ {a : Fin Γ.numEdges}, a ∈ Γ.crossing ε (level ε p) →
      ∀ {d : Fin Γ.numEdges}, d ∈ Γ.lowerEnds ε p ∨ d ∈ Γ.upperEnds ε p →
      ∀ {r : ℝ}, r = c ∨ r = c' → d ∈ Γ.crossing ε r →
      (Γ.abscissa ε (level ε p) a < p.1 → Γ.abscissa ε r a < Γ.abscissa ε r d) ∧
      (¬Γ.abscissa ε (level ε p) a < p.1 → Γ.abscissa ε r d < Γ.abscissa ε r a) := by
    intro a ha d hd r hr hdr
    have hdp := hd.elim (hlow d) (hup d)
    have had : a ≠ d := fun hh => by
      subst hh
      exact hd.elim ((K a).2.2 ha).1 ((K a).2.2 ha).2
    have har : a ∈ Γ.crossing ε r := by
      rcases hr with rfl | rfl
      · exact (K a).1.2 (Or.inl ha)
      · exact (K a).2.1.2 (Or.inl ha)
    have hne : ∀ t ∈ Set.uIcc r (level ε p), Γ.abscissa ε t a ≠ Γ.abscissa ε t d :=
      fun t ht => abscissa_ne h had (hcross har ha ht) (hclosed hdr hdp ht)
    have hnep := hne _ Set.right_mem_uIcc
    rw [h.abscissa_end hdp] at hnep
    refine ⟨fun hlt => abscissa_lt_of_lt hne (by rwa [h.abscissa_end hdp]), fun hlt =>
      abscissa_lt_of_lt (fun t ht => (hne t ht).symm) ?_⟩
    rw [h.abscissa_end hdp]
    exact lt_of_le_of_ne (not_lt.1 hlt) hnep.symm
  -- two passing segments keep their order
  have horder : ∀ {a b : Fin Γ.numEdges} {r s : ℝ}, a ≠ b →
      a ∈ Γ.crossing ε r → a ∈ Γ.crossing ε s → b ∈ Γ.crossing ε r → b ∈ Γ.crossing ε s →
      Γ.abscissa ε s a < Γ.abscissa ε s b → Γ.abscissa ε r a < Γ.abscissa ε r b := by
    intro a b r s hab har has hbr hbs hlt
    refine abscissa_lt_of_lt (fun t ht => abscissa_ne h hab (hcross har has ht) ?_) hlt
    rcases mem_crossing.1 (hcross hbr hbs ht) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Set.mem_uIcc_of_le h₁.le h₂.le
    · exact Set.mem_uIcc_of_ge h₁.le h₂.le
  have hnd : l.Nodup := hl.1.imp (S := (· ≠ ·)) fun {a b} hlt (heq : a = b) =>
    (lt_irrefl _) (heq ▸ hlt)
  set A := l.filter fun e => decide (e ∈ Γ.strandsBefore ε p) with hA
  set D := l.filter fun e => decide (e ∈ Γ.lowerEnds ε p) with hD
  set B := l.filter fun e =>
    decide (e ∈ Γ.crossing ε (level ε p) ∧ e ∉ Γ.strandsBefore ε p) with hB
  have hmemA : ∀ e, e ∈ A ↔ e ∈ Γ.strandsBefore ε p := fun e => by
    simp only [hA, List.mem_filter, decide_eq_true_eq, hl.2, (K e).1]
    exact ⟨fun h' => h'.2, fun h' => ⟨Or.inl (Finset.mem_filter.1 h').1, h'⟩⟩
  have hmemD : ∀ e, e ∈ D ↔ e ∈ Γ.lowerEnds ε p := fun e => by
    simp only [hD, List.mem_filter, decide_eq_true_eq, hl.2, (K e).1]
    tauto
  have hmemB : ∀ e, e ∈ B ↔ e ∈ Γ.crossing ε (level ε p) ∧ e ∉ Γ.strandsBefore ε p := fun e => by
    simp only [hB, List.mem_filter, decide_eq_true_eq, hl.2, (K e).1]
    tauto
  have hAbef : ∀ a ∈ A, a ∈ Γ.crossing ε (level ε p) ∧ Γ.abscissa ε (level ε p) a < p.1 :=
    fun a ha => Finset.mem_filter.1 ((hmemA a).1 ha)
  have hBaft : ∀ b ∈ B, b ∈ Γ.crossing ε (level ε p) ∧ ¬Γ.abscissa ε (level ε p) b < p.1 :=
    fun b hb => ⟨((hmemB b).1 hb).1,
      fun hlt => ((hmemB b).1 hb).2 (Finset.mem_filter.2 ⟨((hmemB b).1 hb).1, hlt⟩)⟩
  have hAB : ∀ r, r = c ∨ r = c' → ∀ a ∈ A, ∀ b ∈ B,
      Γ.abscissa ε r a < Γ.abscissa ε r b := by
    intro r hr a ha b hb
    obtain ⟨ha1, ha2⟩ := hAbef a ha
    obtain ⟨hb1, hb2⟩ := hBaft b hb
    refine horder (s := level ε p) (fun hab => hb2 (hab ▸ ha2)) ?_ ha1 ?_ hb1
      (lt_of_lt_of_le ha2 (not_lt.1 hb2)) <;> rcases hr with rfl | rfl
    exacts [(K a).1.2 (Or.inl ha1), (K a).2.1.2 (Or.inl ha1), (K b).1.2 (Or.inl hb1),
      (K b).2.1.2 (Or.inl hb1)]
  have hkeep : ∀ X : List (Fin Γ.numEdges), X.Sublist l →
      (∀ x ∈ X, x ∈ Γ.crossing ε (level ε p)) →
      X.Pairwise fun e e' => Γ.abscissa ε c' e < Γ.abscissa ε c' e' := fun X hX hXc =>
    (hl.1.sublist hX).imp_of_mem fun {a b} ha hb hlt =>
      horder (s := c) (fun hab => (lt_irrefl _) (hab ▸ hlt)) ((K a).2.1.2 (Or.inl (hXc a ha)))
        ((K a).1.2 (Or.inl (hXc a ha))) ((K b).2.1.2 (Or.inl (hXc b hb)))
        ((K b).1.2 (Or.inl (hXc b hb))) hlt
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ :=
    exists_sorted_upperEnds h p hc' fun e he => (K e).2.1.2 (Or.inr he)
  have hsumU : (U.map (Γ.signedThickness ε)).sum =
      ∑ e ∈ Γ.upperEnds ε p, Γ.signedThickness ε e := by
    rw [← List.sum_toFinset _ (hU1.imp (S := (· ≠ ·)) fun {a b} hlt (heq : a = b) =>
      (lt_irrefl _) (heq ▸ hlt))]
    exact Finset.sum_congr (by ext e; simp [hU2]) fun _ _ => rfl
  have hstrict : ∀ b ∈ B, p.1 < Γ.abscissa ε (level ε p) b := fun b hb => by
    obtain ⟨e, he⟩ := mem_points_iff.1 hp
    obtain ⟨hb1, hb2⟩ := hBaft b hb
    have hmem : e ∈ Γ.lowerEnds ε p ∨ e ∈ Γ.upperEnds ε p := by
      rw [mem_lowerEnds, mem_upperEnds]
      rcases he with rfl | rfl <;> rcases lt_or_gt_of_ne (h.level_ne e) with h' | h' <;>
        simp [h', Γ.tail_ne_head e, (Γ.tail_ne_head e).symm]
    have hne := abscissa_ne h (c := level ε p) (e := b) (e' := e)
      (fun hbe => (hbe ▸ hmem).elim ((K b).2.2 hb1).1 ((K b).2.2 hb1).2) hb1 (by
        rcases he with rfl | rfl
        exacts [Set.left_mem_uIcc, Set.right_mem_uIcc])
    rw [h.abscissa_end he] at hne
    exact lt_of_le_of_ne (not_lt.1 hb2) hne.symm
  have hpair : (A ++ B).Pairwise fun e e' =>
      Γ.abscissa ε (level ε p) e < Γ.abscissa ε (level ε p) e' := by
    have hmid : ∀ X : List (Fin Γ.numEdges), X.Sublist l →
        (∀ x ∈ X, x ∈ Γ.crossing ε (level ε p)) →
        X.Pairwise fun e e' => Γ.abscissa ε (level ε p) e < Γ.abscissa ε (level ε p) e' :=
      fun X hX hXc => (hl.1.sublist hX).imp_of_mem fun {a b} ha hb hlt =>
        horder (s := c) (fun hab => (lt_irrefl _) (hab ▸ hlt)) (hXc a ha)
          ((K a).1.2 (Or.inl (hXc a ha))) (hXc b hb) ((K b).1.2 (Or.inl (hXc b hb))) hlt
    exact List.pairwise_append.2 ⟨hmid A List.filter_sublist fun x hx => (hAbef x hx).1,
      hmid B List.filter_sublist fun x hx => (hBaft x hx).1,
      fun a ha b hb => (hAbef a ha).2.trans (hstrict b hb)⟩
  have hends : ∀ e, e ∈ D ∨ e ∈ U → Γ.abscissa ε (level ε p) e = p.1 := fun e he =>
    h.abscissa_end (he.elim (fun he => hlow e ((hmemD e).1 he)) fun he => hup e ((hU2 e).1 he))
  refine ⟨A, D, U, B, ?_, ⟨?_, fun e => ?_⟩, ?_, ?_, ?_, hU3, ?_, hU4, hpair,
    fun a ha => (hAbef a ha).2, hstrict, hends⟩
  · refine eq_of_pairwise_lt_of_mem_iff (Γ.abscissa ε c) hl.1 ?_ fun e => ?_
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hl.1.sublist List.filter_sublist,
        hl.1.sublist List.filter_sublist, fun a ha d hd => ?_⟩,
        hl.1.sublist List.filter_sublist, fun x hx b hb => ?_⟩
      · have hd' := (hmemD d).1 hd
        exact (hside (hAbef a ha).1 (Or.inl hd') (Or.inl rfl) ((K d).1.2 (Or.inr hd'))).1
          (hAbef a ha).2
      · rcases List.mem_append.1 hx with hx | hx
        · exact hAB c (Or.inl rfl) x hx b hb
        · have hd' := (hmemD x).1 hx
          exact (hside (hBaft b hb).1 (Or.inl hd') (Or.inl rfl) ((K x).1.2 (Or.inr hd'))).2
            (hBaft b hb).2
    · simp only [List.mem_append, hmemA, hmemD, hmemB, hl.2, (K e).1, strandsBefore,
        Finset.mem_filter]
      tauto
  · refine List.pairwise_append.2 ⟨List.pairwise_append.2
      ⟨hkeep A List.filter_sublist fun x hx => (hAbef x hx).1, hU1, fun a ha d hd => ?_⟩,
      hkeep B List.filter_sublist fun x hx => (hBaft x hx).1, fun x hx b hb => ?_⟩
    · have hd' := (hU2 d).1 hd
      exact (hside (hAbef a ha).1 (Or.inr hd') (Or.inr rfl) ((K d).2.1.2 (Or.inr hd'))).1
        (hAbef a ha).2
    · rcases List.mem_append.1 hx with hx | hx
      · exact hAB c' (Or.inr rfl) x hx b hb
      · have hd' := (hU2 x).1 hx
        exact (hside (hBaft b hb).1 (Or.inr hd') (Or.inr rfl) ((K x).2.1.2 (Or.inr hd'))).2
          (hBaft b hb).2
  · simp only [List.mem_append, hmemA, hU2, hmemB, (K e).2.1, strandsBefore, Finset.mem_filter]
    tauto
  · rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    exact congrArg Finset.card (by ext e; simp [← hA, hmemA])
  · rw [← List.sum_toFinset _ (hnd.filter _), heightBefore, neg_neg]
    exact Finset.sum_congr (by ext e; simp [← hA, hmemA]) fun _ _ => rfl
  · rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    exact congrArg Finset.card (by ext e; simp [← hD, hmemD])
  · rw [← List.sum_toFinset _ (hnd.filter _), hsumU, ← sum_signedThickness_lowerEnds h p]
    exact Finset.sum_congr (by ext e; simp [← hD, hmemD]) fun _ _ => rfl

/-- At an end point two or three segments meet. -/
theorem IsSweep.card_lowerEnds_add (h : Γ.IsSweep ε) {p : ℝ × ℝ} (hp : p ∈ Γ.points) :
    (Γ.lowerEnds ε p).card + (Γ.upperEnds ε p).card ∈ ({2, 3} : Finset ℕ) := by
  classical
  obtain ⟨e, he⟩ := mem_points_iff.1 hp
  have hd := Γ.degree p (by rcases he with he | he <;> simp [← he])
  rw [← Finset.card_union_of_disjoint]
  · convert hd using 3
    ext a
    have := h.level_ne a
    simp only [Finset.mem_union, mem_lowerEnds, mem_upperEnds, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨h', -⟩ | ⟨h', -⟩) | ⟨h', -⟩ | ⟨h', -⟩) <;> simp [h']
    · rintro (h' | h') <;> subst h' <;> rcases lt_or_gt_of_ne this with h'' | h'' <;> simp [h'']
  · rw [Finset.disjoint_left]
    intro a ha ha'
    rcases mem_lowerEnds.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_upperEnds.1 ha' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      first
        | linarith
        | exact Γ.tail_ne_head a (h1.trans h3.symm)
        | exact Γ.tail_ne_head a (h3.trans h1.symm)

/-- The regions across one end point differ by its event, if it has one. -/
theorem exists_sliceStep {N : ℕ} (h : Γ.IsSweep ε) (hN : Γ.IsGl N) {p : ℝ × ℝ} {c c' : ℝ}
    {l : List (Fin Γ.numEdges)} (hl : Γ.IsLevelList ε c l) (hp : p ∈ Γ.points)
    (hc : c < level ε p) (hc' : level ε p < c')
    (hsep : ∀ q ∈ Γ.points, q ≠ p → level ε q < c ∨ c' < level ε q)
    (hsum : (l.map (Γ.signedThickness ε)).sum = 0) :
    ∃ l', Γ.IsLevelList ε c' l' ∧ (l'.map (Γ.signedThickness ε)).sum = 0 ∧
      ∀ S es, SliceChain N (Γ.regions ε 0 l') es S →
        SliceChain N (Γ.regions ε 0 l) ((Γ.eventAt ε p).toList ++ es) S := by
  obtain ⟨A, D, U, B, rfl, hl', hA, hAsum, hD, hU, hDU, habove, -⟩ :=
    hl.exists_split h hp hc hc' hsep
  have hsum' : ((A ++ U ++ B).map (Γ.signedThickness ε)).sum = 0 := by
    simp only [List.map_append, List.sum_append] at hsum ⊢
    omega
  refine ⟨A ++ U ++ B, hl', hsum', fun S es hrest => ?_⟩
  obtain ⟨A', hA', hreg⟩ := exists_regions_append (Γ := Γ) (ε := ε) 0 A
  rw [hAsum, zero_sub, neg_neg] at hreg
  have hS := isSlice_regions hN hsum
  have hS' := isSlice_regions hN hsum'
  rw [List.append_assoc, hreg] at hS hrest ⊢
  rw [List.append_assoc, hreg] at hS'
  have hdeg := h.card_lowerEnds_add hp
  have hup := h.upper p
  have hlow := h.lower p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  have hw : ∀ e : Fin Γ.numEdges, Γ.signedThickness ε e ≠ 0 := fun e => by
    have := Γ.thickness_pos e
    simp only [signedThickness]
    split_ifs <;> omega
  set L := Γ.heightBefore ε p with hL
  match D, hD, U, hU, hDU, habove with
  | [d], hD, [u], hU, hDU, _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp only [List.length_cons, List.length_nil, zero_add] at hD hU
    simpa [eventAt, ← hD, ← hU, regions, hDU] using hrest
  | [d₁, d₂], hD, [u], hU, hDU, _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.cons_append, List.nil_append, regions, sub_sub, hDU] at hS hS' hrest ⊢
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) (L - Γ.signedThickness ε u) B
    rw [hr] at hS hS' hrest ⊢
    simp only [eventAt, ← hD, ← hU, Option.toList_some, List.singleton_append, ← hA, ← hA']
    exact .cons hS (.merge A' r L _ _ (by have := hw u; omega)) hS' hrest
  | [d₁, d₂], hD, [], hU, hDU, _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.cons_append, List.nil_append, regions, sub_sub, hDU,
      sub_zero] at hS hS' hrest ⊢
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) L B
    rw [hr] at hS hS' hrest ⊢
    simp only [eventAt, ← hD, ← hU, Option.toList_some, List.singleton_append, ← hA, ← hA']
    exact .cons hS (.cap A' r L _) hS' hrest
  | [d], hD, [u, v], hU, hDU, habove =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.cons_append, List.nil_append, regions, sub_sub, ← hDU] at hS hS' hrest ⊢
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) (L - Γ.signedThickness ε d) B
    rw [hr] at hS hS' hrest ⊢
    simp only [eventAt, ← hD, ← hU, Option.toList_some, List.singleton_append, ← hA, ← hA',
      habove u v rfl]
    exact .cons hS (.split A' r L _ _ (by have := hw d; omega)) hS' hrest
  | [], hD, [u, v], hU, hDU, habove =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.cons_append, List.nil_append, regions, sub_sub, ← hDU,
      sub_zero] at hS hS' hrest ⊢
    obtain ⟨r, hr⟩ := exists_regions_eq_cons (Γ := Γ) (ε := ε) L B
    rw [hr] at hS hS' hrest ⊢
    simp only [eventAt, ← hD, ← hU, Option.toList_some, List.singleton_append, ← hA, ← hA',
      habove u v rfl]
    exact .cons hS (.cup A' r L _) hS' hrest
  | [], hD, [], hU, _, _ => simp at hD hU; omega
  | [], hD, [u], hU, _, _ => simp at hD hU; omega
  | [d], hD, [], hU, _, _ => simp at hD hU; omega
  | [d₁, d₂], hD, [u, v], hU, _, _ => simp at hD hU; omega
  | _ :: _ :: _ :: _, hD, _, _, _, _ => simp at hD; omega
  | _, _, _ :: _ :: _ :: _, hU, _, _ => simp at hU; omega

/-- The events of a sweep form a chain of slices from an empty level to an empty level. -/
theorem HasSweep.sliceChain {N : ℕ} {es : List SliceEvent} (h : Γ.HasSweep ε es)
    (hN : Γ.IsGl N) : SliceChain N [0] es [0] := by
  obtain ⟨hs, pts, hmem, hpair, rfl⟩ := h
  suffices key : ∀ (rest : List (ℝ × ℝ)) (c : ℝ) (l : List (Fin Γ.numEdges)),
      rest.Pairwise (fun p q => level ε p < level ε q) → (∀ q ∈ rest, q ∈ Γ.points) →
      (∀ q ∈ Γ.points, level ε q < c ∨ q ∈ rest) → (∀ q ∈ rest, c < level ε q) →
      Γ.IsLevelList ε c l → (l.map (Γ.signedThickness ε)).sum = 0 →
      SliceChain N (Γ.regions ε 0 l) (rest.filterMap (Γ.eventAt ε)) [0] by
    obtain ⟨c, hc⟩ : ∃ c, ∀ q ∈ pts, c < level ε q := by
      cases pts with
      | nil => exact ⟨0, by simp⟩
      | cons p pts =>
        rw [List.pairwise_cons] at hpair
        refine ⟨level ε p - 1, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · linarith
        · linarith [hpair.1 q hq]
    refine key pts c [] hpair (fun q hq => (hmem q).1 hq) (fun q hq => Or.inr ((hmem q).2 hq)) hc
      ⟨List.Pairwise.nil, fun e => ⟨by simp, fun he => ?_⟩⟩ rfl
    rcases mem_crossing.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · linarith [hc _ ((hmem _).2 (tail_mem_points e))]
    · linarith [hc _ ((hmem _).2 (head_mem_points e))]
  intro rest
  induction rest with
  | nil =>
    intro c l _ _ hcov _ hl _
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
      rcases mem_crossing.1 ((hl.2 e).1 he) with ⟨-, h2⟩ | ⟨-, h2⟩
      · rcases hcov _ (head_mem_points e) with h' | h'
        · linarith
        · simp at h'
      · rcases hcov _ (tail_mem_points e) with h' | h'
        · linarith
        · simp at h'
    exact .nil _
  | cons p rest ih =>
    intro c l hpair' hin hcov hlo hl hsum
    rw [List.pairwise_cons] at hpair'
    obtain ⟨c', hc', hhi⟩ : ∃ c', level ε p < c' ∧ ∀ q ∈ rest, c' < level ε q := by
      cases rest with
      | nil => exact ⟨level ε p + 1, by linarith, by simp⟩
      | cons r rest =>
        have hpr := hpair'.1 r List.mem_cons_self
        refine ⟨(level ε p + level ε r) / 2, by linarith, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · linarith
        · linarith [(List.pairwise_cons.1 hpair'.2).1 q hq]
    have hcp := hlo p List.mem_cons_self
    obtain ⟨l', hl', hsum', hstep⟩ := exists_sliceStep hs hN hl (hin p List.mem_cons_self) hcp hc'
      (fun q hq hqp => by
        rcases hcov q hq with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hhi q ((List.mem_cons.1 h').resolve_left hqp))) hsum
    have hrest := hstep _ _ (ih c' l' hpair'.2 (fun q hq => hin q (List.mem_cons_of_mem _ hq))
      (fun q hq => by
        rcases hcov q hq with h' | h'
        · exact Or.inl (by linarith)
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact Or.inl hc'
          · exact Or.inr h') hhi hl' hsum')
    rw [List.filterMap_cons]
    cases hev : Γ.eventAt ε p <;> simpa [hev] using hrest

end PlaneWeb

end GlFoam
