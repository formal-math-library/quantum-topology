/-
The arcs of the discs of a link with two positive punctures and pure chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PathWords
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLinks

/-!
# Arcs of the discs with two positive punctures

Let the degrees of two chords, one to the knot from the point and one to the point from the knot,
have the sum two.  Then the letters of the buildings of the Leibniz rule are pure, and the discs
with these letters lie on arcs, which are directed by the signs of the discs.

## Main results

* `KnotContact.CountData.IsGenericProduct.isPure_chord_hanging`, `isPure_chord_left`,
  `isPure_chord_right`: the letters of the discs of buildings.
* `KnotContact.CountData.IsGenericProduct.isPure`: the letters of buildings.
* `KnotContact.CountData.IsGenericProduct.exists_hasDiscArcs`: the arcs of discs.
-/

open Set
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.CountData.IsGenericProduct

open Compactness Gluing DiscKind.Count

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {C : (M.kind J).Count} {P : (M.productKind cocap J).Count} {a : LinkChord K p × LinkChord K p}
  {w : ChordWord (LinkChord K p)} {m : ℤ}

/-- The chords of a disc with two positive punctures. -/
theorem sorts (i : P.index a) : a.1.IsToKnot ∧ a.2.IsFromKnot ∧
    ∀ j, ((M.productKind cocap J).chord (P.disc i) j).IsPure := by
  obtain ⟨-, h1, -⟩ := (P.disc i).2.2.2
  have h2 : (((M.productKind cocap J).top (P.disc i)).1.IsToKnot ∧
    ((M.productKind cocap J).top (P.disc i)).2.IsFromKnot ∧ _) := h1
  rwa [P.top_eq] at h2

/-- The degrees of the letters of a rigid disc, if the two positive chords have degree two. -/
theorem sum_degree_eq (ha : a.1.degree + a.2.degree = 2) (i : P.index a) :
    ∑ j, ((M.productKind cocap J).chord (P.disc i) j).degree = 1 := by
  have h1 : ((M.productKind cocap J).top (P.disc i)).1.degree +
      ((M.productKind cocap J).top (P.disc i)).2.degree =
        ∑ j, ((M.productKind cocap J).chord (P.disc i) j).degree + 1 := P.isRigid i
  rw [P.top_eq, ha] at h1
  exact (Nat.succ_injective h1).symm

variable (h : M.IsGenericProduct cocap J) (ha : a.1.degree + a.2.degree = 2)
include h ha

theorem isPure_chord_hanging (t : P.Hanging C a w m) (i) :
    ((M.kind J).chord (C.disc t.1.2.2) i).IsPure := by
  have h1 := Finset.single_le_sum
    (f := fun i => ((M.productKind cocap J).chord (P.disc t.1.1) i).degree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1.2.1)
  rw [sum_degree_eq ha] at h1
  obtain ⟨h2, h3, -⟩ := h.hasPathWords h.exponent_eq C _ t.1.2.2
  have h4 (j) : ((M.kind J).chord (C.disc t.1.2.2) j).degree = 0 :=
    Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ (h3.trans_le h1))) j
      (Finset.mem_univ j)
  exact h2.isPure (h4 i) (fun j _ => h4 j) fun _ => ((sorts t.1.1).2.2 _).1

omit ha in
/-- Chords to the point have positive degree. -/
private theorem degree_pos {c : LinkChord K p} (hc : c.IsFromKnot) : 0 < c.degree :=
  LinkChord.degree_pos_of_notMem fun ⟨s, hs, _⟩ =>
    h.hasMorseLinkChords.notMem s (hs.trans hc.2.1)

/-- The letters of a disc on top at infinity have degree zero. -/
theorem degree_chord_left (t : LeftJoined C P a w m) (i) :
    ((M.kind J).chord (C.disc t.1.top) i).degree = 0 := by
  have h1 : ∑ j, ((M.kind J).chord (C.disc t.1.top) j).degree + 1 = a.1.degree :=
    (h.hasPathWords h.exponent_eq C _ t.1.top).2.1
  have h2 : 0 < a.2.degree := h.degree_pos (sorts t.1.centre).2.1
  exact Finset.sum_eq_zero_iff.1 (by omega :
    ∑ j, ((M.kind J).chord (C.disc t.1.top) j).degree = 0) i (Finset.mem_univ i)

theorem isPure_chord_left (t : LeftJoined C P a w m) {i} (hi : i ≠ t.1.letter) :
    ((M.kind J).chord (C.disc t.1.top) i).IsPure := by
  have h1 := h.degree_chord_left ha t
  refine (h.hasPathWords h.exponent_eq C _ t.1.top).1.isPure (h1 i) (fun j _ => h1 j)
    fun h2 => (hi (Fin.ext ?_)).elim
  have := t.1.letter_add_one
  omega

/-- The letters of a disc on top at the second positive puncture have degree zero, but for that
where the other disc hangs. -/
theorem degree_chord_right (t : RightJoined C P a w m) :
    ((M.kind J).chord (C.disc t.1.top) t.1.letter).degree = 1 ∧ ∀ i ≠ t.1.letter,
      ((M.kind J).chord (C.disc t.1.top) i).degree = 0 := by
  have h1 : ∑ j, ((M.kind J).chord (C.disc t.1.top) j).degree + 1 = a.2.degree :=
    (h.hasPathWords h.exponent_eq C _ t.1.top).2.1
  have h2 : 0 < ((M.kind J).chord (C.disc t.1.top) t.1.letter).degree :=
    h.degree_pos (sorts t.1.centre).2.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1.letter)] at h1
  refine ⟨by omega, fun i hi => Finset.sum_eq_zero_iff.1 (by omega :
    ∑ j ∈ Finset.univ.erase t.1.letter, ((M.kind J).chord (C.disc t.1.top) j).degree = 0) i
      (by simpa using hi)⟩

theorem isPure_chord_right (ha' : a.2.IsFromKnot) (t : RightJoined C P a w m) {i}
    (hi : i ≠ t.1.letter) : ((M.kind J).chord (C.disc t.1.top) i).IsPure := by
  have h1 := (h.degree_chord_right ha t).2
  refine (h.hasPathWords h.exponent_eq C _ t.1.top).1.isPure (h1 i hi)
    (fun j hj => h1 j fun h2 => ?_) fun _ => ha'.1
  have := t.1.letter_eq
  rw [h2] at hj
  omega

/-- **The letters of the buildings of the Leibniz rule are pure.** -/
theorem isPure (ha' : a.2.IsFromKnot) {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {e : Fin k → LinkChord K p} (t : P.Hanging C a (alternatingWord β e) m ⊕
      LeftJoined C P a (alternatingWord β e) m ⊕ RightJoined C P a (alternatingWord β e) m) (i) :
    (e i).IsPure := by
  classical
  let f (c : LinkChord K p) : ℤ := if c.IsPure then 0 else 1
  have h0 {c : LinkChord K p} (hc : c.IsPure) : f c = 0 := if_pos hc
  have h1 : ∑ i, f (e i) = 0 := by
    rw [← toAdd_wordDegree_alternatingWord f β]
    have h1 {b} (i : P.index b) : ∑ j, f ((M.productKind cocap J).chord (P.disc i) j) = 0 :=
      Finset.sum_eq_zero fun j _ => h0 ((sorts i).2.2 j)
    rcases t with t | t | t
    · have h2 := t.toAdd_wordDegree (deg := f)
      rwa [C.top_eq, h0 ((sorts t.1.1).2.2 _), h1, Finset.sum_eq_zero fun i _ =>
        h0 (h.isPure_chord_hanging ha t i), add_zero, add_zero] at h2
    · have h2 := t.toAdd_wordDegree (deg := f)
      rwa [h1, Finset.sum_eq_single_of_mem _ (Finset.mem_univ t.1.letter) fun i _ hi =>
        h0 (h.isPure_chord_left ha t hi), add_zero, add_eq_right] at h2
    · have h2 := t.toAdd_wordDegree (deg := f)
      rwa [h1, Finset.sum_eq_single_of_mem _ (Finset.mem_univ t.1.letter) fun i _ hi =>
        h0 (h.isPure_chord_right ha ha' t hi), add_zero, add_eq_right] at h2
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    simp only [f]; split_ifs <;> simp).1 h1 i (Finset.mem_univ i)
  by_contra h3
  exact one_ne_zero ((if_neg h3).symm.trans h2)

omit ha in
/-- **The discs with two positive punctures and pure letters lie on arcs** with directions. -/
theorem exists_hasDiscArcs (h₁ : a.1.IsToKnot) (h₂ : a.2.IsFromKnot) {k : ℕ}
    {e : Fin k → LinkChord K p} (he : ∀ i, (e i).IsPure)
    (hdeg : (a.1.degree + a.2.degree : ℤ) = ∑ i, ((e i).degree : ℤ) + 2) {R δ : ℝ}
    {N : Phase → Phase} (hG : IsGluingSetting (cylindricalTargets J)
      (conormalCone K ∪ fibreCone p) R (chordCylinders (conormalCone K ∪ fibreCone p)) N δ)
    (hdisc : ∀ {k : ℕ} (b : Fin k → ℝ) (u : ℂ → Phase) (a : LinkChord K p)
      (c : Fin k → LinkChord K p) (s : Fin k → Bool), StrictMono b →
      (IsDisc (conormalCone K ∪ fibreCone p) J b u (a.cylinder false)
        (fun i => (c i).cylinder (s i)) ↔
      IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) b
        (.ofLinkChord a, false) (fun i => (.ofLinkChord (c i), s i)) u)) :
    ∃ U κ, (linkTarget K p J).HasDiscArcs (Units.posSubgroup ℝ) (cylindricalTargets J)
      ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) N δ
      (M.cylinder a.1) (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) :
        Fin (k + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool)
      ((M.chord a.1).cylinder false) U ((M.chord a.1).radial J) (M.cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => M.cap (e i)) (cocap a.2)) κ 3 := by
  let b : Fin (k + 1) → LinkChord K p := Fin.snoc e a.2
  let s : Fin (k + 1) → Bool := Fin.snoc (fun _ => false) true
  have hv : (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) :
      Fin (k + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool) =
      fun i => (.ofLinkChord (b i), s i) := by
    refine funext (Fin.lastCases ?_ fun i => ?_) <;>
      simp [b, s, CountData.cylinder, flipCylinder, h.chord_eq]
  have hcap (c) : IsCapping J c (M.cap c) := by simpa only [h.chord_eq] using h.isCapping c
  rw [hv, show M.cylinder a.1 = (.ofLinkChord a.1, false) by rw [CountData.cylinder, h.chord_eq],
    h.chord_eq]
  have hs := h₁.shape_snoc h₂ he
  refine ⟨_, _, h.hasMorseLinkChords.hasDiscArcs h.isAdmissible (b := b) (s := s)
    (fun hu => (LinkDisc.isRegular_iff _).1 (h.isRegular_product
      ⟨.ofIsDisc h.isAdmissible.1 hu hs, k, ⟨(a.2, e), rfl, ⟨h₁, h₂, he⟩, ⟨?_, ?_⟩,
        fun i => ⟨?_, ?_⟩⟩⟩)) ?_ hs (hcap _) ?_ hG fun x u hx => hdisc x u _ _ _ hx⟩
  · simp [LinkDisc.ofIsDisc, s]
  · simp [LinkDisc.ofIsDisc, b]
  · simp [LinkDisc.ofIsDisc, s]
  · simp [LinkDisc.ofIsDisc, b]
  · simp only [Fin.sum_univ_castSucc, b, s, Fin.snoc_castSucc, Fin.snoc_last, if_true,
      Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
    linarith
  · refine Fin.lastCases ?_ fun i => ?_
    · simpa [b, s] using (h.isCocapping a.2 h₂).1
    · simpa [b, s] using hcap (e i)

end KnotContact.CountData.IsGenericProduct

end
