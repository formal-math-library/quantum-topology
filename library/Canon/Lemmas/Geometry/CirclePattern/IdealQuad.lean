/-
The four faces at an ideal vertex of a triangulated sphere.
-/
import Canon.Lemmas.Geometry.CirclePattern.Layout

/-!
# An ideal vertex sent to infinity

A four-valent ideal vertex appears in a triangulated sphere as two triangles across a diagonal.
When it is sent to infinity the four circles of their corners become lines bounding a rectangle:
`line i` is perpendicular to the direction `i π / 2`. Every dart at one of these corners gets a
direction, as if the four corners were far out on the axes and all other vertices near the origin.

## Main definitions and results

* `CirclePattern.Sphere.IdealQuad`: the two triangles; `IdealQuad.line`: the four corners.
* `CirclePattern.Sphere.IdealQuad.third_ascending`, `IdealQuad.third_descending`: the faces at
  the sides of the quadrilateral.
* `CirclePattern.Sphere.IdealQuad.lineDir_mate`: opposite darts have opposite directions.
-/

noncomputable section

open Real
open scoped Real

namespace CirclePattern

/-- The direction `i π / 2`. -/
def axisDir (i : Fin 4) : Real.Angle := (((i : ℕ) : ℝ) * (π / 2) : ℝ)

/-- The coordinate along the axis of direction `i π / 2`. -/
def axisCoord (i : Fin 4) (z : ℂ) : ℝ := ![z.re, z.im, -z.re, -z.im] i

/-- Axes add. -/
theorem axisDir_add (i k : Fin 4) : axisDir (i + k) = axisDir i + axisDir k := by
  rw [axisDir, axisDir, axisDir, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, ((i + k : Fin 4) : ℕ) + 4 * q = (i : ℕ) + k :=
    ⟨((i : ℕ) + k) / 4, by rw [Fin.val_add]; omega⟩
  refine ⟨-(q : ℤ), ?_⟩
  have h := congrArg (Nat.cast : ℕ → ℝ) hq
  push_cast at h ⊢
  linear_combination (π / 2) * h

/-- Successive axes are a right angle apart. -/
theorem axisDir_succ (i : Fin 4) : axisDir (i + 1) = axisDir i + (π / 2 : ℝ) := by
  rw [axisDir_add]
  simp [axisDir]

/-- Opposite axes. -/
theorem axisDir_add_two (i : Fin 4) : axisDir (i + 2) = axisDir i + (π : ℝ) := by
  rw [axisDir_add]
  simp [axisDir, show (2 : ℝ) * (π / 2) = π by ring]

/-- The coordinate of a unit vector. -/
theorem axisCoord_unitVec (i : Fin 4) (t : Real.Angle) :
    axisCoord i (unitVec t) = (t - axisDir i).cos := by
  induction t using Real.Angle.induction_on with
  | _ x =>
    rw [axisDir, ← Real.Angle.coe_sub, Real.Angle.cos_coe, unitVec_coe, Real.cos_sub]
    have e3 : (3 : ℝ) * (π / 2) = π / 2 + π := by ring
    have e2 : (2 : ℝ) * (π / 2) = π := by ring
    fin_cases i <;>
      simp [axisCoord, e2, e3, Real.cos_add_pi, Real.sin_add_pi, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]

/-- Coordinates are linear. -/
theorem axisCoord_add (i : Fin 4) (z w : ℂ) :
    axisCoord i (z + w) = axisCoord i z + axisCoord i w := by
  fin_cases i <;> simp [axisCoord, add_comm]

/-- Coordinates are linear. -/
theorem axisCoord_sub (i : Fin 4) (z w : ℂ) :
    axisCoord i (z - w) = axisCoord i z - axisCoord i w := by
  fin_cases i <;> simp [axisCoord]; all_goals ring

/-- Coordinates are linear. -/
theorem axisCoord_ofReal_mul (i : Fin 4) (a : ℝ) (z : ℂ) :
    axisCoord i (a * z) = a * axisCoord i z := by
  fin_cases i <;> simp [axisCoord]

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F]

/-- The third corner of the face of a dart. -/
def third (S : Sphere V F) (d : F × Fin 3) : V := S.head (next d)

/-- A four-valent ideal vertex: a diagonal whose two opposite corners are distinct and not
adjacent, and no repeated edges at all. -/
structure IdealQuad (S : Sphere V F) where
  /-- The diagonal. -/
  diag : F × Fin 3
  third_ne : S.third diag ≠ S.third (S.mate diag)
  not_adjacent : ∀ d, ¬(S.tail d = S.third diag ∧ S.head d = S.third (S.mate diag))
  simple : Function.Injective fun d => (S.tail d, S.head d)

variable {S : Sphere V F}

omit [Fintype F] in
/-- Three steps in a face return. -/
theorem next_next_next (d : F × Fin 3) : next (next (next d)) = d := by
  simp [next, add_assoc]

/-- The end of the previous dart is the start of a dart. -/
theorem head_next_next (d : F × Fin 3) : S.head (next (next d)) = S.tail d :=
  (congrArg S.tail (next_next_next d) :)

/-- The third corner seen from the previous dart. -/
theorem third_next_next (d : F × Fin 3) : S.third (next (next d)) = S.head d :=
  (congrArg S.head (next_next_next d) :)

/-- A dart is no loop. -/
theorem tail_ne_head (d : F × Fin 3) : S.tail d ≠ S.head d := fun h => by
  simpa using S.corner_injective d.1 h

/-- The third corner is neither end. -/
theorem third_ne_tail (d : F × Fin 3) : S.third d ≠ S.tail d := fun h =>
  tail_ne_head (next (next d)) ((head_next_next (S := S) d).symm ▸ h)

/-- The third corner is neither end. -/
theorem third_ne_head (d : F × Fin 3) : S.third d ≠ S.head d := fun h =>
  tail_ne_head (next d) h.symm

namespace IdealQuad

variable (Q : S.IdealQuad)

/-- The four faces at the ideal vertex, in cyclic order. -/
def line : Fin 4 → V :=
  ![S.tail Q.diag, S.third Q.diag, S.head Q.diag, S.third (S.mate Q.diag)]

/-- They are distinct. -/
theorem line_injective : Function.Injective Q.line := by
  have h1 := tail_ne_head (S := S) Q.diag
  have h2 := third_ne_tail (S := S) Q.diag
  have h3 := third_ne_head (S := S) Q.diag
  have h4 := third_ne_tail (S := S) (S.mate Q.diag)
  have h5 := third_ne_head (S := S) (S.mate Q.diag)
  rw [S.tail_mate] at h4
  rw [S.head_mate] at h5
  have h6 := Q.third_ne
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [line] at h ⊢ <;>
    first
    | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h3 h | exact h3 h.symm
    | exact h4 h | exact h4 h.symm | exact h5 h | exact h5 h.symm | exact h6 h | exact h6 h.symm

/-- The vertices other than the four lines. -/
def IsDisc (v : V) : Prop := ∀ i, Q.line i ≠ v

/-- A vertex is a line or a disc. -/
theorem isDisc_or_line (v : V) : Q.IsDisc v ∨ ∃ i, Q.line i = v := by
  by_cases h : ∃ i, Q.line i = v
  · exact Or.inr h
  · exact Or.inl fun i hi => h ⟨i, hi⟩

/-- A side from a corner back to the previous one lies in one of the two triangles. -/
theorem third_descending {d : F × Fin 3} {i : Fin 4} (ht : S.tail d = Q.line (i + 1))
    (hh : S.head d = Q.line i) : ¬Q.IsDisc (S.third d) := by
  intro hdisc
  have key : ∀ d', S.tail d' = S.tail d → S.head d' = S.head d → ∀ j, S.third d' ≠ Q.line j :=
    fun d' h1 h2 j hj => hdisc j (by rw [Q.simple (a₁ := d') (a₂ := d) (Prod.ext h1 h2)] at hj; exact hj.symm)
  fin_cases i
  · exact key (next (next Q.diag)) (by simp only [ht]; rfl)
      (by simp only [hh, head_next_next]; rfl) 2 (by rw [third_next_next]; rfl)
  · exact key (next Q.diag) (by simp only [ht]; rfl) (by simp only [hh]; rfl) 0
      (by rw [third, head_next_next]; rfl)
  · exact key (next (next (S.mate Q.diag))) (by simp only [ht]; rfl)
      (by simp only [hh, head_next_next, S.tail_mate]; rfl) 0
      (by rw [third_next_next, S.head_mate]; rfl)
  · exact key (next (S.mate Q.diag)) (by simp only [ht]; exact S.head_mate _)
      (by simp only [hh]; rfl) 2
      (by rw [third, head_next_next, S.tail_mate]; rfl)

/-- The other triangle on a side of the quadrilateral has its third corner at a disc. -/
theorem third_ascending {d : F × Fin 3} {i : Fin 4} (ht : S.tail d = Q.line i)
    (hh : S.head d = Q.line (i + 1)) : Q.IsDisc (S.third d) := by
  intro j hj
  have hd : S.head (next (next d)) = S.tail d := head_next_next d
  have hji : j ≠ i := fun e => third_ne_tail (S := S) d (by rw [ht, ← hj, e])
  have hji1 : j ≠ i + 1 := fun e => third_ne_head (S := S) d (by rw [hh, ← hj, e])
  have n13 : ∀ d', ¬(S.tail d' = Q.line 1 ∧ S.head d' = Q.line 3) := Q.not_adjacent
  have n31 : ∀ d', ¬(S.tail d' = Q.line 3 ∧ S.head d' = Q.line 1) := fun d' h =>
    n13 (S.mate d') ⟨(S.tail_mate _).trans h.2, (S.head_mate _).trans h.1⟩
  have e0 : ∀ d', S.tail d' = Q.line 0 → S.head d' = Q.line 2 → S.third d' = Q.line 1 :=
    fun d' h1 h2 => by rw [Q.simple (a₁ := d') (a₂ := Q.diag) (Prod.ext h1 h2)]; rfl
  have e2 : ∀ d', S.tail d' = Q.line 2 → S.head d' = Q.line 0 → S.third d' = Q.line 3 :=
    fun d' h1 h2 => by
      rw [Q.simple (a₁ := d') (a₂ := S.mate Q.diag) (Prod.ext (h1.trans (S.tail_mate _).symm)
        (h2.trans (S.head_mate _).symm))]
      rfl
  have t1 : S.tail (next (next d)) = Q.line j := hj.symm
  have h1' : S.tail (next d) = Q.line (i + 1) := hh
  have h2' : S.head (next d) = Q.line j := hj.symm
  have hd' : S.head (next (next d)) = Q.line i := hd.trans ht
  have q1 : S.third (next (next d)) = Q.line (i + 1) := (third_next_next d).trans hh
  have q2 : S.third (next d) = Q.line i := hd.trans ht
  have hinj := Q.line_injective
  fin_cases i <;> fin_cases j <;>
    first
    | exact hji rfl
    | exact hji1 rfl
    | exact n13 _ ⟨h1', h2'⟩
    | exact n31 _ ⟨h1', h2'⟩
    | exact n13 _ ⟨t1, hd'⟩
    | exact n31 _ ⟨t1, hd'⟩
    | exact absurd (hinj ((e0 _ t1 hd').symm.trans q1)) (by decide)
    | exact absurd (hinj ((e2 _ t1 hd').symm.trans q1)) (by decide)
    | exact absurd (hinj ((e0 _ h1' h2').symm.trans q2)) (by decide)
    | exact absurd (hinj ((e2 _ h1' h2').symm.trans q2)) (by decide)

/-- There is a dart along every side of the quadrilateral. -/
theorem exists_side (i : Fin 4) : ∃ d, S.tail d = Q.line i ∧ S.head d = Q.line (i + 1) := by
  fin_cases i
  · exact ⟨S.mate (next (next Q.diag)), by simp only [S.tail_mate, head_next_next]; rfl,
      by simp only [S.head_mate]; rfl⟩
  · exact ⟨S.mate (next Q.diag), by simp only [S.tail_mate]; rfl,
      by simp only [S.head_mate]; rfl⟩
  · exact ⟨S.mate (next (next (S.mate Q.diag))),
      by simp only [S.tail_mate, head_next_next]; rfl, by simp only [S.head_mate]; rfl⟩
  · exact ⟨S.mate (next (S.mate Q.diag)), by simp only [S.tail_mate]; rfl,
      by simp only [S.head_mate]; exact S.head_mate _⟩

open Classical in
/-- The direction of a dart from `a` to `b`, one of which is a line, seen with the lines far out
on the axes and the discs at the origin. -/
def lineDir (a b : V) : Real.Angle :=
  if ha : ∃ i, Q.line i = a then
    if hb : ∃ j, Q.line j = b then
      axisDir ha.choose + ((π / 2 + ((hb.choose - ha.choose : Fin 4) : ℕ) * (π / 4) : ℝ) : Real.Angle)
    else axisDir ha.choose + (π : ℝ)
  else if hb : ∃ j, Q.line j = b then axisDir hb.choose else 0

/-- The direction between two lines. -/
theorem lineDir_line_line (i j : Fin 4) : Q.lineDir (Q.line i) (Q.line j) =
    axisDir i + ((π / 2 + ((j - i : Fin 4) : ℕ) * (π / 4) : ℝ) : Real.Angle) := by
  have ha : ∃ k, Q.line k = Q.line i := ⟨i, rfl⟩
  have hb : ∃ k, Q.line k = Q.line j := ⟨j, rfl⟩
  rw [lineDir, dif_pos ha, dif_pos hb, Q.line_injective ha.choose_spec,
    Q.line_injective hb.choose_spec]

/-- The direction from a line to a disc. -/
theorem lineDir_line_disc (i : Fin 4) {b : V} (hb : Q.IsDisc b) :
    Q.lineDir (Q.line i) b = axisDir i + (π : ℝ) := by
  have ha : ∃ k, Q.line k = Q.line i := ⟨i, rfl⟩
  rw [lineDir, dif_pos ha, dif_neg fun ⟨j, hj⟩ => hb j hj, Q.line_injective ha.choose_spec]

/-- The direction from a disc to a line. -/
theorem lineDir_disc_line {a : V} (ha : Q.IsDisc a) (j : Fin 4) :
    Q.lineDir a (Q.line j) = axisDir j := by
  have hb : ∃ k, Q.line k = Q.line j := ⟨j, rfl⟩
  rw [lineDir, dif_neg fun ⟨i, hi⟩ => ha i hi, dif_pos hb, Q.line_injective hb.choose_spec]

/-- Opposite darts have opposite directions. -/
theorem lineDir_mate (d : F × Fin 3) (h : ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d))) :
    Q.lineDir (S.tail (S.mate d)) (S.head (S.mate d)) =
      Q.lineDir (S.tail d) (S.head d) + (π : ℝ) := by
  rw [S.tail_mate, S.head_mate]
  rcases Q.isDisc_or_line (S.tail d) with ha | ⟨i, hi⟩
  · rcases Q.isDisc_or_line (S.head d) with hb | ⟨j, hj⟩
    · exact absurd ⟨ha, hb⟩ h
    · rw [← hj, Q.lineDir_line_disc j ha, Q.lineDir_disc_line ha j]
  · rcases Q.isDisc_or_line (S.head d) with hb | ⟨j, hj⟩
    · rw [← hi, Q.lineDir_line_disc i hb, Q.lineDir_disc_line hb i, add_assoc,
        ← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi, add_zero]
    · have hne : i ≠ j := fun e => tail_ne_head (S := S) d (by rw [← hi, ← hj, e])
      have hk : ((i - j : Fin 4) : ℕ) + ((j - i : Fin 4) : ℕ) = 4 := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | rfl
      rw [← hi, ← hj, lineDir_line_line, lineDir_line_line,
        show axisDir j = axisDir (i + (j - i)) by rw [add_sub_cancel], axisDir_add, axisDir,
        axisDir, add_assoc, add_assoc, ← Real.Angle.coe_add, ← Real.Angle.coe_add]
      congr 2
      have hk' := congrArg (Nat.cast : ℕ → ℝ) hk
      push_cast at hk'
      linear_combination (π / 4) * hk'

end IdealQuad

end Sphere

end CirclePattern
