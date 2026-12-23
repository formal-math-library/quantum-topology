/-
Normal forms of G2 webs whose lower ends are single strands.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Inclusion

/-!
# Normal forms of G2 webs

A web whose lower ends are single strands is a combination of webs of single strands followed by
joins of two single strands into a double one and by nested arcs of double strands.  This file
gives these normal forms and shows that any upper double end can be taken to be made last.

* `FurtherTheory.G2Spider.Normal`: the normal forms and their combinations.
* `FurtherTheory.G2Spider.Normal.peel`: the double end made last.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory

variable {K : Type u} [CommRing K]

/-- Two single strands. -/
abbrev singlePair : List signature.Colour := [Strand.single, Strand.single]

/-- One double strand. -/
abbrev oneDouble : List signature.Colour := [Strand.double]

/-- The layers that join two single strands into a double one. -/
def mergeLayers : List signature.Layer :=
  [([], .vertex (some 2), singlePair), ([Strand.double, Strand.single], .cap Strand.single,
    [Strand.single]), ([Strand.double], .cap Strand.single, [])]

/-- The join of two single strands into a double one. -/
abbrev mergeWeb : signature.Diagram K := layerProd K mergeLayers

/-- An arc of a double strand around a combination of webs from nothing. -/
abbrev arcWeb (k : signature.Diagram K) : signature.Diagram K :=
  layer K [] (.cup Strand.double) [] * whisk K oneDouble oneDouble k

variable (v : Kˣ)

/-- Combinations of the normal forms from a word of single strands. -/
inductive Normal : List singleSignature.Colour → List signature.Colour → signature.Diagram K → Prop
  /-- A combination of webs of single strands. -/
  | single {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
      (hm : m ∈ webSpan K s t) : Normal s (singleWord t) (embedSingle m)
  /-- A join of two single upper ends. -/
  | merge {s l r m} (h : Normal s (l ++ singlePair ++ r) m) :
      Normal s (l ++ oneDouble ++ r) (m * whisk K l r mergeWeb)
  /-- An arc of a double strand around a normal form. -/
  | arc {s l r w m k} (h : Normal s (l ++ r) m) (hk : Normal [] w k) :
      Normal s (l ++ (oneDouble ++ w ++ oneDouble) ++ r) (m * whisk K l r (arcWeb k))
  /-- Zero. -/
  | zero {s y} : Normal s y 0
  /-- Sums. -/
  | add {s y m n} (h : Normal s y m) (h' : Normal s y n) : Normal s y (m + n)
  /-- Multiples. -/
  | smul {s y m} (c : K) (h : Normal s y m) : Normal s y (c • m)
  /-- Combinations that give the same web. -/
  | congr {s y m n} (h : Normal s y m) (e : DiagEq (relations v) (singleWord s) y m n) :
      Normal s y n

/-- A picture keeps normal forms when it is put anywhere above them. -/
def Closed (x y : List signature.Colour) (f : signature.Diagram K) : Prop :=
  ∀ ⦃s l r m⦄, Normal v s (l ++ x ++ r) m → Normal v s (l ++ y ++ r) (m * whisk K l r f)

variable {v}

/-- Normal forms on equal words. -/
theorem Normal.cast {s y y' m} (h : Normal v s y m) (e : y = y') : Normal v s y' m :=
  e ▸ h

/-- The join is a web. -/
theorem mergeWeb_mem : (mergeWeb : signature.Diagram K) ∈ webSpan K singlePair oneDouble :=
  prod_mem_cells (by repeat' constructor)

/-- An arc around a combination of webs is one. -/
theorem arcWeb_mem {w : List signature.Colour} {k : signature.Diagram K}
    (hk : k ∈ webSpan K [] w) : arcWeb k ∈ webSpan K [] (oneDouble ++ w ++ oneDouble) :=
  mul_mem_cells (y := oneDouble ++ [] ++ oneDouble)
    (ι_mem_cells (l := (([] : List signature.Colour), (.cup Strand.double : signature.Piece),
      ([] : List signature.Colour))) ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩)
    (whisk_mem_cells (a := ()) oneDouble oneDouble hk)

/-- Normal forms are combinations of webs. -/
theorem Normal.mem {s y m} (h : Normal v s y m) : m ∈ webSpan K (singleWord s) y := by
  induction h with
  | single hm => exact embedSingle_mem hm
  | @merge s l r m _ ih => exact mul_mem_cells ih (whisk_mem_cells (a := ()) l r mergeWeb_mem)
  | @arc s l r w m k _ _ ih ih' =>
    refine mul_mem_cells ih ?_
    simpa using whisk_mem_cells (a := ()) l r (arcWeb_mem ih')
  | zero => exact zero_mem _
  | add _ _ ih ih' => exact add_mem ih ih'
  | smul c _ ih => exact Submodule.smul_mem _ c ih
  | congr _ e _ => exact e.mem_right

/-- The join keeps normal forms. -/
theorem closed_merge : Closed v singlePair oneDouble (mergeWeb : signature.Diagram K) :=
  fun _ _ _ _ h => h.merge

/-- An arc around a normal form keeps normal forms. -/
theorem closed_arc {w k} (hk : Normal v [] w k) :
    Closed v [] (oneDouble ++ w ++ oneDouble) (arcWeb k) :=
  fun _ _ _ _ h => (h.cast (by simp)).arc hk

/-- Pictures on disjoint strands above a combination exchange their heights. -/
theorem above_exchange {s o z w x y x' y' : List signature.Colour} {m n f : signature.Diagram K}
    (hm : m ∈ webSpan K s (o ++ x ++ z ++ x' ++ w)) (hn : n ∈ webSpan K x y)
    (hf : f ∈ webSpan K x' y') :
    DiagEq (relations v) s (o ++ y ++ z ++ y' ++ w)
      (m * whisk K o (z ++ x' ++ w) n * whisk K (o ++ y ++ z) w f)
      (m * whisk K (o ++ x ++ z) w f * whisk K o (z ++ y' ++ w) n) := by
  have h := (DiagEq.refl hm).mul (exchange_between (rel := relations v) o z w hn hf)
  simpa only [mul_assoc] using h

/-- A marked strand is left or right of a stretch of others. -/
theorem cut {x l r l' r' : List signature.Colour} (hx : Strand.double ∉ x)
    (h : l ++ oneDouble ++ r = l' ++ x ++ r') :
    (∃ z, l' = l ++ oneDouble ++ z ∧ r = z ++ x ++ r') ∨
      ∃ z, r' = z ++ oneDouble ++ r ∧ l = l' ++ x ++ z := by
  simp only [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨c, hl, hc⟩ | ⟨c, hl, hc⟩
  · cases c with
    | nil =>
      cases x with
      | nil => exact .inr ⟨[], by simpa using hc.symm, by simpa using hl.symm⟩
      | cons d x => simp at hc; exact absurd (hc.1 ▸ List.mem_cons_self) hx
    | cons d c =>
      simp at hc
      exact .inl ⟨c, by simp [hl, hc.1], by simp [hc.2]⟩
  · rcases List.append_eq_append_iff.1 hc with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
    · exact .inr ⟨e, by simp [hr], by simp [hl, he]⟩
    · cases e with
      | nil => exact .inr ⟨[], by simpa using hr.symm, by simp [hl, he]⟩
      | cons d e =>
        simp at hr
        exact absurd (by rw [he]; simp [hr.1]) hx

/-- Two marked strands are the same or in one of two orders. -/
theorem cut_double {l r l' r' : List signature.Colour}
    (h : l ++ oneDouble ++ r = l' ++ oneDouble ++ r') :
    (l = l' ∧ r = r') ∨ (∃ z, l' = l ++ oneDouble ++ z ∧ r = z ++ oneDouble ++ r') ∨
      ∃ z, r' = z ++ oneDouble ++ r ∧ l = l' ++ oneDouble ++ z := by
  simp only [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨c, hl, hc⟩ | ⟨c, hl, hc⟩
  · cases c with
    | nil => exact .inl ⟨by simp [hl], by simpa using hc⟩
    | cons d c =>
      simp at hc
      exact .inr (.inl ⟨c, by simp [hl, hc.1], by simp [hc.2]⟩)
  · cases c with
    | nil => exact .inl ⟨by simp [hl], by simpa [eq_comm] using hc⟩
    | cons d c =>
      simp at hc
      exact .inr (.inr ⟨c, by simp [hc.2], by simp [hl, hc.1]⟩)

/-- A combination in which the double end between `l` and `r` is made last. -/
inductive Peel (v : Kˣ) (s : List singleSignature.Colour) (l r : List signature.Colour) :
    signature.Diagram K → Prop
  /-- It is made by a join. -/
  | merge {m} (h : Normal v s (l ++ singlePair ++ r) m) : Peel v s l r (m * whisk K l r mergeWeb)
  /-- It is the left end of an arc. -/
  | arcLeft {m w r' k} (e : r = w ++ oneDouble ++ r') (h : Normal v s (l ++ r') m)
      (hk : Normal v [] w k) : Peel v s l r (m * whisk K l r' (arcWeb k))
  /-- It is the right end of an arc. -/
  | arcRight {m w l' k} (e : l = l' ++ oneDouble ++ w) (h : Normal v s (l' ++ r) m)
      (hk : Normal v [] w k) : Peel v s l r (m * whisk K l' r (arcWeb k))
  /-- Zero. -/
  | zero : Peel v s l r 0
  /-- Sums. -/
  | add {m n} (h : Peel v s l r m) (h' : Peel v s l r n) : Peel v s l r (m + n)
  /-- Multiples. -/
  | smul {m} (c : K) (h : Peel v s l r m) : Peel v s l r (c • m)
  /-- Combinations that give the same web. -/
  | congr {m n} (h : Peel v s l r m)
      (e : DiagEq (relations v) (singleWord s) (l ++ oneDouble ++ r) m n) : Peel v s l r n

/-- A picture to the right of the double end goes below the step that makes it. -/
theorem Peel.push_right {s l z r x y m f} (h : Peel v s l (z ++ x ++ r) m)
    (hx : Strand.double ∉ x) (hf : f ∈ webSpan K x y) (hc : Closed v x y f) :
    Peel v s l (z ++ y ++ r) (m * whisk K (l ++ oneDouble ++ z) r f) := by
  generalize hR : z ++ x ++ r = R at h
  induction h with
  | @merge m h =>
    subst hR
    have e := above_exchange (v := v) (o := l) (z := z) (w := r) (x := singlePair) (y := oneDouble)
      (x' := x) (y' := y) (by simpa [List.append_assoc] using h.mem) mergeWeb_mem hf
    have h' := hc (l := l ++ singlePair ++ z) (r := r) (h.cast (by simp))
    refine (Peel.merge (h'.cast (by simp))).congr ?_
    simpa [List.append_assoc] using e.symm
  | @arcLeft m w r' k e₀ h hk =>
    rcases cut hx (e₀.symm.trans hR.symm) with ⟨z', hz, hr'⟩ | ⟨z', hr, hw⟩
    · subst hz hr'
      have e := above_exchange (v := v) (o := l) (z := z') (w := r) (x := [])
        (y := oneDouble ++ w ++ oneDouble) (x' := x) (y' := y)
        (by simpa [List.append_assoc] using h.mem) (arcWeb_mem hk.mem) hf
      have h' := hc (l := l ++ z') (r := r) (h.cast (by simp))
      refine (Peel.arcLeft (w := w) (r' := z' ++ y ++ r) (by simp) (h'.cast (by simp)) hk).congr ?_
      simpa [List.append_assoc] using e.symm
    · subst hr hw
      refine (Peel.arcLeft (w := z ++ y ++ z') (r' := r') (by simp) h (hc hk)).congr
        (DiagEq.of_eq ?_ ?_)
      · refine mul_mem_cells h.mem ?_
        simpa [List.append_assoc] using
          whisk_mem_cells (a := ()) l r' (arcWeb_mem (hc hk).mem)
      · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
  | @arcRight m w l' k e₀ h hk =>
    subst hR e₀
    have e := above_exchange (v := v) (o := l') (z := z) (w := r) (x := [])
      (y := oneDouble ++ w ++ oneDouble) (x' := x) (y' := y)
      (by simpa [List.append_assoc] using h.mem) (arcWeb_mem hk.mem) hf
    have h' := hc (l := l' ++ z) (r := r) (h.cast (by simp))
    refine (Peel.arcRight (w := w) (l' := l') (by simp) (h'.cast (by simp)) hk).congr ?_
    simpa [List.append_assoc] using e.symm
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | smul c _ ih => rw [smul_mul_assoc]; exact ih.smul c
  | congr _ e ih =>
    refine ih.congr ?_
    have hw := whisk_mem_cells (a := ()) (l ++ oneDouble ++ z) r hf
    subst hR
    have e' := (e.cast rfl (by simp [List.append_assoc])).mul (DiagEq.refl (rel := relations v) hw)
    exact e'.cast rfl (by simp [List.append_assoc])

/-- A picture to the left of the double end goes below the step that makes it. -/
theorem Peel.push_left {s l z r x y m f} (h : Peel v s (l ++ x ++ z) r m)
    (hx : Strand.double ∉ x) (hf : f ∈ webSpan K x y) (hc : Closed v x y f) :
    Peel v s (l ++ y ++ z) r (m * whisk K l (z ++ oneDouble ++ r) f) := by
  generalize hL : l ++ x ++ z = L at h
  induction h with
  | @merge m h =>
    subst hL
    have e := above_exchange (v := v) (o := l) (z := z) (w := r) (x := x) (y := y)
      (x' := singlePair) (y' := oneDouble) (by simpa [List.append_assoc] using h.mem) hf
      mergeWeb_mem
    have h' := hc (l := l) (r := z ++ singlePair ++ r) (h.cast (by simp))
    refine (Peel.merge (h'.cast (by simp))).congr ?_
    simpa [List.append_assoc] using e
  | @arcRight m w l' k e₀ h hk =>
    rcases cut hx (show l' ++ oneDouble ++ w = l ++ x ++ z from e₀.symm.trans hL.symm) with
      ⟨z', hl, hw⟩ | ⟨z', hz, hl'⟩
    · subst hl hw
      refine (Peel.arcRight (w := z' ++ y ++ z) (l' := l') (by simp) h (hc hk)).congr
        (DiagEq.of_eq ?_ ?_)
      · refine mul_mem_cells h.mem ?_
        simpa [List.append_assoc] using
          whisk_mem_cells (a := ()) l' r (arcWeb_mem (hc hk).mem)
      · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
    · subst hz hl'
      have e := above_exchange (v := v) (o := l) (z := z') (w := r) (x := x) (y := y) (x' := [])
        (y' := oneDouble ++ w ++ oneDouble) (by simpa [List.append_assoc] using h.mem) hf
        (arcWeb_mem hk.mem)
      have h' := hc (l := l) (r := z' ++ r) (h.cast (by simp))
      refine (Peel.arcRight (w := w) (l' := l ++ y ++ z') (by simp) (h'.cast (by simp)) hk).congr ?_
      simpa [List.append_assoc] using e
  | @arcLeft m w r' k e₀ h hk =>
    subst hL e₀
    have e := above_exchange (v := v) (o := l) (z := z) (w := r') (x := x) (y := y) (x' := [])
      (y' := oneDouble ++ w ++ oneDouble) (by simpa [List.append_assoc] using h.mem) hf
      (arcWeb_mem hk.mem)
    have h' := hc (l := l) (r := z ++ r') (h.cast (by simp))
    refine (Peel.arcLeft (w := w) (r' := r') (by simp) (h'.cast (by simp)) hk).congr ?_
    simpa [List.append_assoc] using e
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | smul c _ ih => rw [smul_mul_assoc]; exact ih.smul c
  | congr _ e ih =>
    refine ih.congr ?_
    have hw := whisk_mem_cells (a := ()) l (z ++ oneDouble ++ r) hf
    subst hL
    have e' := (e.cast rfl (by simp [List.append_assoc])).mul (DiagEq.refl (rel := relations v) hw)
    exact e'.cast rfl (by simp [List.append_assoc])

/-- A double end inside an arc is made last together with the arc. -/
theorem Peel.outer {z z' : List signature.Colour} {k : signature.Diagram K}
    (h : Peel v [] z z' k) {s l r m} (hm : Normal v s (l ++ r) m) :
    Peel v s (l ++ oneDouble ++ z) (z' ++ oneDouble ++ r) (m * whisk K l r (arcWeb k)) := by
  induction h with
  | @merge k h =>
    refine (Peel.merge ((hm.arc h).cast (by simp))).congr (DiagEq.of_eq ?_ ?_)
    · refine mul_mem_cells (Normal.mem ((hm.arc h).cast (y' :=
        l ++ oneDouble ++ z ++ singlePair ++ (z' ++ oneDouble ++ r)) (by simp))) ?_
      exact whisk_mem_cells (a := ()) _ _ mergeWeb_mem
    · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
  | @arcLeft k w r' k' e h hk =>
    subst e
    refine (Peel.arcLeft (w := w) (r' := r' ++ oneDouble ++ r) (by simp)
      ((hm.arc h).cast (by simp)) hk).congr (DiagEq.of_eq ?_ ?_)
    · refine mul_mem_cells (Normal.mem ((hm.arc h).cast (y' :=
        l ++ oneDouble ++ z ++ [] ++ (r' ++ oneDouble ++ r)) (by simp))) ?_
      simpa [List.append_assoc] using
        whisk_mem_cells (a := ()) (l ++ oneDouble ++ z) (r' ++ oneDouble ++ r)
          (arcWeb_mem hk.mem)
    · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
  | @arcRight k w l' k' e h hk =>
    subst e
    refine (Peel.arcRight (w := w) (l' := l ++ oneDouble ++ l') (by simp)
      ((hm.arc h).cast (by simp)) hk).congr (DiagEq.of_eq ?_ ?_)
    · refine mul_mem_cells (Normal.mem ((hm.arc h).cast (y' :=
        l ++ oneDouble ++ l' ++ [] ++ (z' ++ oneDouble ++ r)) (by simp))) ?_
      simpa [List.append_assoc] using
        whisk_mem_cells (a := ()) (l ++ oneDouble ++ l') (z' ++ oneDouble ++ r)
          (arcWeb_mem hk.mem)
    · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
  | zero => simpa [arcWeb] using Peel.zero
  | add _ _ ih ih' => simpa [arcWeb, map_add, mul_add] using ih.add ih'
  | smul c _ ih => simpa [arcWeb, map_smul, mul_smul_comm] using ih.smul c
  | congr _ e ih =>
    refine ih.congr ?_
    have e' := ((DiagEq.refl (rel := relations v) (ι_mem_cells (k := K)
      (l := (([] : List signature.Colour), (.cup Strand.double : signature.Piece), []))
        ⟨rfl, rfl, rfl, rfl⟩)).mul (e.whisk oneDouble oneDouble)).whisk l r
    have e'' := (DiagEq.refl (rel := relations v) hm.mem).mul (e'.cast (by simp [Piece.dom]) rfl)
    exact e''.cast rfl (by simp [List.append_assoc])

/-- Every double upper end can be made last. -/
theorem Normal.peel {s y m} (h : Normal v s y m) :
    ∀ {l r}, y = l ++ oneDouble ++ r → Peel v s l r m := by
  induction h with
  | @single s t m hm =>
    intro l r e
    have : Strand.double ∈ singleWord t := by rw [e]; simp
    simp at this
  | @merge s l₀ r₀ m h ih =>
    intro l r e
    rcases cut_double e with ⟨hl, hr⟩ | ⟨z, hl, hr⟩ | ⟨z, hr, hl⟩
    · subst hl hr
      exact .merge h
    · subst hl hr
      exact (ih (l := l₀ ++ singlePair ++ z) (r := r) (by simp)).push_left (by simp)
        mergeWeb_mem closed_merge
    · subst hl hr
      exact (ih (l := l) (r := z ++ singlePair ++ r₀) (by simp)).push_right (by simp)
        mergeWeb_mem closed_merge
  | @arc s l₀ r₀ w m k h hk ih ihk =>
    intro l r e
    rcases cut_double (show l₀ ++ oneDouble ++ (w ++ oneDouble ++ r₀) = l ++ oneDouble ++ r by
      simpa using e) with ⟨hl, hr⟩ | ⟨z, hl, hz⟩ | ⟨z, hr, hl⟩
    · subst hl hr
      exact .arcLeft rfl h hk
    · subst hl
      rcases cut_double hz with ⟨hw, hr⟩ | ⟨z', hw, hr⟩ | ⟨z', hr, hw⟩
      · subst hw hr
        exact .arcRight rfl h hk
      · subst hw hr
        have h' := (ih (l := l₀ ++ [] ++ z') (r := r) (by simp)).push_left (by simp)
          (arcWeb_mem hk.mem) (closed_arc hk)
        simpa [List.append_assoc] using h'
      · subst hw hr
        exact (ihk rfl).outer h
    · subst hl hr
      have h' := (ih (l := l) (r := z ++ [] ++ r₀) (by simp)).push_right (by simp)
        (arcWeb_mem hk.mem) (closed_arc hk)
      simpa [List.append_assoc] using h'
  | zero => intro l r _; exact .zero
  | add _ _ ih ih' => intro l r e; exact (ih e).add (ih' e)
  | smul c _ ih => intro l r e; exact (ih e).smul c
  | congr _ e ih => intro l r h; exact (ih h).congr (e.cast rfl h)

end FurtherTheory.G2Spider
