/-
The large grading group of points on an interval, and the gradings of strand diagrams and domains.
-/
import Canon.Lemmas.BorderedFloer.ChordIota
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The large grading group

For `n` points on a line, the group of pairs of a Maslov component and a class relative to the
points, with the linking as cocycle.  The chords of a strand diagram are graded in it so that
composition is multiplicative and the differential lowers the Maslov component by one.  The Maslov
component of a sequence of sets of chords is that of the product of their gradings.

## Main definitions

* `BorderedFloer.LargeGrading n`: the group.
* `BorderedFloer.LargeGrading.ofChords`: the grading of a set of chords.

## Main results

* `BorderedFloer.LargeGrading.prod_ofChords`: the product over a sequence of sets of chords.
* `BorderedFloer.LargeGrading.ofChords_comp`: composition of strand diagrams.
* `BorderedFloer.LargeGrading.ofChords_of_ends`: diagrams with the same ends, as in the
  differential.
-/

open Finset

namespace BorderedFloer

/-- A Maslov component and a class on the line cut at `n` points, given by its coefficients on the
`n + 1` intervals; the classes relative to the points are those that vanish on the first and the
last. -/
@[ext]
structure LargeGrading (n : ℕ) where
  /-- The Maslov component. -/
  maslov : ℚ
  /-- The coefficients of the intervals: the point `p` lies between those of index `p` and
  `p + 1`. -/
  interval : Fin (n + 1) → ℤ

namespace LargeGrading

variable {n : ℕ}

/-- The linking: the average multiplicity of the second class along the boundary of the first. -/
def linking (a b : Fin (n + 1) → ℤ) : ℚ :=
  (∑ p : Fin n, (a p.castSucc - a p.succ) * (b p.castSucc + b p.succ) : ℤ) / 2

theorem linking_add_left (a a' b : Fin (n + 1) → ℤ) :
    linking (a + a') b = linking a b + linking a' b := by
  simp only [linking, ← add_div, ← Int.cast_add, ← Finset.sum_add_distrib, Pi.add_apply]
  congr 3 with p
  ring

theorem linking_add_right (a b b' : Fin (n + 1) → ℤ) :
    linking a (b + b') = linking a b + linking a b' := by
  simp only [linking, ← add_div, ← Int.cast_add, ← Finset.sum_add_distrib, Pi.add_apply]
  congr 3 with p
  ring

instance : Mul (LargeGrading n) :=
  ⟨fun a b => ⟨a.maslov + b.maslov + linking a.interval b.interval, a.interval + b.interval⟩⟩

instance : One (LargeGrading n) := ⟨⟨0, 0⟩⟩

instance : Inv (LargeGrading n) :=
  ⟨fun a => ⟨-a.maslov + linking a.interval a.interval, -a.interval⟩⟩

@[simp] theorem maslov_mul (a b : LargeGrading n) :
    (a * b).maslov = a.maslov + b.maslov + linking a.interval b.interval := rfl

@[simp] theorem interval_mul (a b : LargeGrading n) :
    (a * b).interval = a.interval + b.interval := rfl

@[simp] theorem maslov_one : (1 : LargeGrading n).maslov = 0 := rfl

@[simp] theorem interval_one : (1 : LargeGrading n).interval = 0 := rfl

@[simp] theorem maslov_inv (a : LargeGrading n) :
    a⁻¹.maslov = -a.maslov + linking a.interval a.interval := rfl

@[simp] theorem interval_inv (a : LargeGrading n) : a⁻¹.interval = -a.interval := rfl

@[simp] theorem linking_zero_left (b : Fin (n + 1) → ℤ) : linking 0 b = 0 := by
  simp [linking]

@[simp] theorem linking_zero_right (a : Fin (n + 1) → ℤ) : linking a 0 = 0 := by
  simp [linking]

theorem linking_neg_left (a b : Fin (n + 1) → ℤ) : linking (-a) b = -linking a b :=
  eq_neg_of_add_eq_zero_left (by rw [← linking_add_left]; simp)

instance : Group (LargeGrading n) :=
  Group.ofLeftAxioms
    (fun a b c => LargeGrading.ext
      (by simp only [maslov_mul, interval_mul, linking_add_left, linking_add_right]; ring)
      (add_assoc _ _ _))
    (fun a => LargeGrading.ext (by simp) (by simp))
    fun a => LargeGrading.ext (by simp [linking_neg_left]) (by simp)

/-- The coefficients of a chord: one on the intervals between its ends. -/
def chordInterval (c : Fin n × Fin n) (j : Fin (n + 1)) : ℤ :=
  if c.1.castSucc < j ∧ j ≤ c.2.castSucc then 1 else 0

/-- The grading of a set of chords: its Maslov component and the sum of its chords. -/
def ofChords (ρ : Finset (Fin n × Fin n)) : LargeGrading n :=
  ⟨twiceIota ρ / 2, ∑ c ∈ ρ, chordInterval c⟩

theorem interval_ofChords (ρ : Finset (Fin n × Fin n)) (j : Fin (n + 1)) :
    (ofChords ρ).interval j = ∑ c ∈ ρ, chordInterval c j :=
  Finset.sum_apply ..

theorem twiceMultiplicity_eq (c : Fin n × Fin n) (hc : c.1 < c.2) (p : Fin n) :
    twiceMultiplicity c p = chordInterval c p.castSucc + chordInterval c p.succ := by
  rcases c with ⟨⟨a, _⟩, ⟨b, _⟩⟩
  rcases p with ⟨p, _⟩
  simp only [twiceMultiplicity, chordInterval, Fin.lt_def, Fin.le_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ] at *
  grind

theorem sum_chordInterval_sub (c : Fin n × Fin n) (hc : c.1 < c.2) (f : Fin n → ℤ) :
    ∑ p : Fin n, (chordInterval c p.castSucc - chordInterval c p.succ) * f p =
      f c.2 - f c.1 := by
  have h : ∀ p : Fin n, chordInterval c p.castSucc - chordInterval c p.succ =
      (if p = c.2 then 1 else 0) - if p = c.1 then 1 else 0 := by
    intro p
    rcases c with ⟨⟨a, _⟩, ⟨b, _⟩⟩
    rcases p with ⟨p, _⟩
    simp only [chordInterval, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at *
    grind
  simp [h, sub_mul, Finset.sum_sub_distrib]

/-- The linking of the classes of two sets of chords that go up is their linking. -/
theorem linking_ofChords {ρ σ : Finset (Fin n × Fin n)} (hρ : ∀ c ∈ ρ, c.1 < c.2)
    (hσ : ∀ c ∈ σ, c.1 < c.2) :
    linking (ofChords ρ).interval (ofChords σ).interval = (twiceLink ρ σ : ℚ) / 2 := by
  have h : ∀ p : Fin n, (∑ b ∈ σ, chordInterval b) p.castSucc + (∑ b ∈ σ, chordInterval b) p.succ =
      ∑ b ∈ σ, twiceMultiplicity b p := fun p => by
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => (twiceMultiplicity_eq b (hσ b hb) p).symm
  simp only [linking, ofChords, h]
  congr 2
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, twiceLink]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_chordInterval_sub a (hρ a ha), ← Finset.sum_sub_distrib]

/-- **The grading of a sequence of sets of chords.**  The Maslov component of a sequence is that of
the product of the gradings of its sets. -/
theorem prod_ofChords {l : List (Finset (Fin n × Fin n))} (h : ∀ ρ ∈ l, ∀ c ∈ ρ, c.1 < c.2) :
    (l.map ofChords).prod =
      ⟨(twiceIotaSequence l : ℚ) / 2, (l.map fun ρ => ∑ c ∈ ρ, chordInterval c).sum⟩ := by
  induction l with
  | nil => exact LargeGrading.ext (by simp [twiceIotaSequence]) (by simp)
  | cons ρ l ih =>
    have hl := fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
    have key : linking (ofChords ρ).interval (l.map fun ρ => ∑ c ∈ ρ, chordInterval c).sum =
        ((l.map (twiceLink ρ)).sum : ℚ) / 2 := by
      clear ih
      induction l with
      | nil => simp
      | cons σ l ih =>
        have hσ := hl σ List.mem_cons_self
        rw [List.map_cons, List.sum_cons, linking_add_right, List.map_cons, List.sum_cons,
          ih (fun τ hτ => h τ (by grind)) fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ)]
        have := linking_ofChords (h ρ List.mem_cons_self) hσ
        simp only [ofChords] at this ⊢
        rw [this]
        push_cast
        ring
    rw [List.map_cons, List.prod_cons, ih hl]
    refine LargeGrading.ext ?_ ?_
    · rw [maslov_mul, key]
      simp only [ofChords, twiceIotaSequence]
      push_cast
      ring
    · simp [ofChords]

/-- The class of a strand diagram counts the initial points less the final points below. -/
theorem interval_ofChords_moving (f : Strand n) (j : Fin (n + 1)) :
    (ofChords f.moving).interval j =
      ∑ i ∈ f.source, (if i.castSucc < j then 1 else 0) -
        ∑ i ∈ f.target, if i.castSucc < j then 1 else 0 := by
  rw [interval_ofChords, ChordIota.sum_moving, ← ChordIota.image_endOf,
    Finset.sum_image (ChordIota.endOf_injOn f), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ChordIota.le_endOf f i
  generalize ChordIota.endOf f i = e at *
  rcases i with ⟨i, _⟩
  rcases e with ⟨e, _⟩
  rcases j with ⟨j, _⟩
  simp only [chordInterval, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc] at *
  grind

/-- **Products are graded.**  Where the product of two strand diagrams is not zero, its grading is
the product of the gradings. -/
theorem ofChords_comp {f g : Strand n} (h : Strand.Composable f g) :
    ofChords (f.comp g).moving = ofChords f.moving * ofChords g.moving := by
  refine LargeGrading.ext ?_ (funext fun j => ?_)
  · rw [maslov_mul, linking_ofChords (fun _ => ChordIota.lt_of_mem_moving)
      fun _ => ChordIota.lt_of_mem_moving]
    simp only [ofChords, (ChordIota.twiceIota_comp_eq_iff h.1).2 h]
    push_cast
    ring
  · simp only [interval_mul, Pi.add_apply, interval_ofChords_moving, (Strand.target_comp h.1).1,
      (Strand.target_comp h.1).2, h.1]
    ring

/-- The multiplicity of a point in a strand diagram, from its class. -/
theorem mult_moving (f : Strand n) (p : Fin n) : ChordIota.mult f.moving p =
    (ofChords f.moving).interval p.castSucc + (ofChords f.moving).interval p.succ := by
  rw [interval_ofChords, interval_ofChords, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc => twiceMultiplicity_eq c (ChordIota.lt_of_mem_moving hc) p

/-- **The differential is graded.**  Two strand diagrams with the same ends have the same class,
and their Maslov components differ by their numbers of inversions. -/
theorem ofChords_of_ends {f g : Strand n} (hs : f.source = g.source) (ht : f.target = g.target) :
    ofChords f.moving = ⟨(f.inv : ℚ) - g.inv, 0⟩ * ofChords g.moving := by
  have hi : (ofChords f.moving).interval = (ofChords g.moving).interval :=
    funext fun j => by rw [interval_ofChords_moving, interval_ofChords_moving, hs, ht]
  refine LargeGrading.ext ?_ (by simp [hi])
  have h : twiceIota f.moving = twiceIota g.moving + 2 * ((f.inv : ℤ) - g.inv) := by
    rw [ChordIota.twiceIota_moving, ChordIota.twiceIota_moving, hs]
    simp only [mult_moving, hi]
    ring
  rw [maslov_mul, linking_zero_left]
  simp only [ofChords, h]
  push_cast
  ring

end LargeGrading

end BorderedFloer
