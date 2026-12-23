/-
Developing a circle pattern into the rectangle between four lines.
-/
import Canon.Lemmas.Geometry.CirclePattern.IdealQuad
import Canon.Lemmas.Geometry.CirclePattern.Potential

/-!
# The layout in the rectangle

Radii at the discs of a sphere with an ideal quadrilateral, with a full turn at every disc when
the triangles reaching a line count a right angle, develop into the plane: the discs next to the
line `i` have their centres on a common line perpendicular to the direction `i π / 2`.

## Main definitions and results

* `CirclePattern.Sphere.IdealQuad.IsRectangleRadii`: the hypothesis on the radii.
* `CirclePattern.Sphere.IdealQuad.RectangleLayout`: the layout.
* `CirclePattern.Sphere.IdealQuad.exists_rectangleLayout`: existence.
-/

noncomputable section

open Real Set
open scoped Real

namespace CirclePattern

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]

namespace IdealQuad

variable {S : Sphere V F} (Q : S.IdealQuad)

/-- The three corners of the face of a dart are discs. -/
def IsDiscFace (d : F × Fin 3) : Prop :=
  Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d) ∧ Q.IsDisc (S.third d)

omit [DecidableEq F] in
/-- The property is one of the face. -/
theorem isDiscFace_next (d : F × Fin 3) : Q.IsDiscFace (next d) ↔ Q.IsDiscFace d := by
  simp only [IsDiscFace, third, head_next_next, show S.tail (next d) = S.head d from rfl]
  tauto

open Classical in
/-- Radii for which every disc has a full turn, counting a right angle in each triangle that
reaches a line, and lies in some triangle of discs. -/
structure IsRectangleRadii (θ : V → V → ℝ) (r : V → ℝ) : Prop where
  mem_Icc : ∀ u v, θ u v ∈ Icc 0 (π / 2)
  symm : ∀ u v, θ u v = θ v u
  pos : ∀ v, 0 < r v
  full : ∀ v, Q.IsDisc v →
    ∑ d with S.tail d = v, (if Q.IsDiscFace d then S.cornerAt θ r d else π / 2) = 2 * π
  exists_discFace : ∀ v, Q.IsDisc v → ∃ d, S.tail d = v ∧ Q.IsDiscFace d

/-- Discs in the plane with radii `r`, and the levels of the four lines. -/
structure RectangleLayout (θ : V → V → ℝ) (r : V → ℝ) where
  /-- The centre of a disc. -/
  pos : V → ℂ
  /-- The direction of a dart. -/
  dir : F × Fin 3 → Real.Angle
  /-- The angle at the start of a dart that starts at a disc. -/
  angle : F × Fin 3 → ℝ
  /-- The level of a line. -/
  level : Fin 4 → ℝ
  pos_sub : ∀ d, Q.IsDisc (S.tail d) → Q.IsDisc (S.head d) →
    pos (S.head d) - pos (S.tail d) =
      √(sideSq (Real.cos (θ (S.tail d) (S.head d))) (r (S.tail d)) (r (S.head d))) *
        unitVec (dir d)
  dir_line : ∀ d, ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)) →
    dir d = Q.lineDir (S.tail d) (S.head d)
  dir_mate : ∀ d, dir (S.mate d) = dir d + (π : ℝ)
  dir_next : ∀ d, Q.IsDisc (S.head d) →
    dir (next d) = dir d + ((π - angle (next d) : ℝ) : Real.Angle)
  angle_discFace : ∀ d, Q.IsDiscFace d → angle d ∈ Ioo (0 : ℝ) π
  angle_lineFace : ∀ d, ¬Q.IsDiscFace d → angle d = π / 2
  coord_eq : ∀ d j, Q.IsDisc (S.tail d) → S.head d = Q.line j →
    axisCoord j (pos (S.tail d)) = level j

omit [DecidableEq F] in
/-- A dart between two lines whose third corner is a disc runs along a side, forwards. -/
theorem eq_succ_of_third {d : F × Fin 3} {i j : Fin 4} (ht : S.tail d = Q.line i)
    (hh : S.head d = Q.line j) (h : Q.IsDisc (S.third d)) : j = i + 1 := by
  have hne : i ≠ j := fun e => tail_ne_head (S := S) d (by rw [ht, hh, e])
  have h1 : i ≠ j + 1 := fun e => Q.third_descending (i := j) (e ▸ ht) hh h
  have e0 : ¬(i = 0 ∧ j = 2) := by
    rintro ⟨rfl, rfl⟩
    rw [Q.simple (a₁ := d) (a₂ := Q.diag) (Prod.ext ht hh)] at h
    exact h 1 rfl
  have e2 : ¬(i = 2 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    rw [Q.simple (a₁ := d) (a₂ := S.mate Q.diag)
      (Prod.ext (ht.trans (S.tail_mate _).symm) (hh.trans (S.head_mate _).symm))] at h
    exact h 3 rfl
  have e1 : ¬(i = 1 ∧ j = 3) := by
    rintro ⟨rfl, rfl⟩
    exact Q.not_adjacent d ⟨ht, hh⟩
  have e3 : ¬(i = 3 ∧ j = 1) := by
    rintro ⟨rfl, rfl⟩
    exact Q.not_adjacent (S.mate d) ⟨(S.tail_mate d).trans hh, (S.head_mate d).trans ht⟩
  revert hne h1 e0 e1 e2 e3
  fin_cases i <;> fin_cases j <;> decide

/-- Radii for a rectangle develop into a layout. -/
theorem exists_rectangleLayout {θ : V → V → ℝ} {r : V → ℝ} (hQ : Q.IsRectangleRadii θ r) :
    Nonempty (Q.RectangleLayout θ r) := by
  classical
  have : Nonempty F := ⟨Q.diag.1⟩
  let ang : F × Fin 3 → ℝ := fun d => if Q.IsDiscFace d then S.cornerAt θ r d else π / 2
  let L : F × Fin 3 → Real.Angle := fun d => Q.lineDir (S.tail d) (S.head d)
  let α : F × Fin 3 → Real.Angle := fun d =>
    if Q.IsDisc (S.tail d) then (ang d : Real.Angle) else (π : ℝ) - L d + L (next (next d))
  have h2π : ((π : ℝ) : Real.Angle) + (π : ℝ) = 0 := by
    rw [← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi]
  have hpp : ((π / 2 : ℝ) : Real.Angle) + (π / 2 : ℝ) = (π : ℝ) := by
    rw [← Real.Angle.coe_add, add_halves]
  have hαline : ∀ d, ¬Q.IsDisc (S.tail d) → α d = (π : ℝ) - L d + L (next (next d)) :=
    fun d h => if_neg h
  have hαhalf : ∀ d, Q.IsDisc (S.tail d) → ¬Q.IsDiscFace d → α d = ((π / 2 : ℝ) : Real.Angle) :=
    fun d h h' => by simp only [α, ang, if_pos h, if_neg h']
  have hone : ∀ d, ¬Q.IsDisc (S.tail d) → Q.IsDisc (S.head d) → Q.IsDisc (S.third d) →
      α d + α (next d) + α (next (next d)) = (π : ℝ) := by
    intro d h0 h1 h2
    have hnf : ¬Q.IsDiscFace d := fun h => h0 h.1
    rw [hαline d h0, hαhalf (next d) h1 (mt (Q.isDiscFace_next d).1 hnf),
      hαhalf (next (next d)) h2 (mt ((Q.isDiscFace_next _).trans (Q.isDiscFace_next d)).1 hnf)]
    obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.tail d)).resolve_left h0
    simp only [L, head_next_next, ← hi, Q.lineDir_line_disc i h1,
      Q.lineDir_disc_line (show Q.IsDisc (S.tail (next (next d))) from h2)]
    rw [add_assoc, hpp]; abel
  have htwo : ∀ d, Q.IsDisc (S.tail d) → ¬Q.IsDisc (S.head d) → ¬Q.IsDisc (S.third d) →
      α d + α (next d) + α (next (next d)) = (π : ℝ) := by
    intro d h0 h1 h2
    obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.head d)).resolve_left h1
    obtain ⟨j, hj⟩ := (Q.isDisc_or_line (S.third d)).resolve_left h2
    have hji : j = i + 1 := Q.eq_succ_of_third (d := next d) hi.symm hj.symm
      (by rw [third, head_next_next]; exact h0)
    rw [hαhalf d h0 fun h => h1 h.2.1, hαline (next d) h1, hαline (next (next d)) h2]
    simp only [L, next_next_next, head_next_next, show S.head (next d) = S.third d from rfl,
      show S.tail (next d) = S.head d from rfl,
      show S.tail (next (next d)) = S.third d from rfl, ← hi, ← hj,
      Q.lineDir_line_disc j h0, Q.lineDir_disc_line h0 i]
    rw [hji, axisDir_succ]
    generalize Q.lineDir (Q.line i) (Q.line (i + 1)) = X
    rw [← hpp, show ((π / 2 : ℝ) : Real.Angle) + (π / 2 : ℝ) = (π : ℝ) from hpp]
    have : ∀ p q a : Real.Angle, q + q = p → p + p = 0 →
        q + (p - X + a) + (p - (a + q + p) + X) = p := fun p q a hq hp => by
      calc q + (p - X + a) + (p - (a + q + p) + X) = p := by abel
        _ = p := rfl
    exact this _ _ _ hpp h2π
  have hcor : ∀ f, S.tail (f, 0) = S.third (f, 1) := fun f =>
    congrArg (S.corner f) (show (0 : Fin 3) = 1 + 1 + 1 by decide)
  have hface : ∀ f, α (f, 0) + α (f, 1) + α (f, 2) = (π : ℝ) := by
    intro f
    by_cases hf : Q.IsDiscFace (f, 0)
    · have hf1 : Q.IsDiscFace (f, 1) := (Q.isDiscFace_next (f, 0)).2 hf
      have hf2 : Q.IsDiscFace (f, 2) := (Q.isDiscFace_next (f, 1)).2 hf1
      simp only [α, ang, if_pos hf.1, if_pos hf1.1, if_pos hf2.1, if_pos hf, if_pos hf1, if_pos hf2]
      rw [← Real.Angle.coe_add, ← Real.Angle.coe_add, cornerAt_sum hQ.mem_Icc hQ.symm hQ.pos]
    by_cases h0 : Q.IsDisc (S.tail (f, 0)) <;> by_cases h1 : Q.IsDisc (S.tail (f, 1)) <;>
      by_cases h2 : Q.IsDisc (S.tail (f, 2))
    · exact absurd ⟨h0, h1, h2⟩ hf
    · have h := hone (f, 2) h2 h0 h1
      simp only [next, show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h
      rw [← h]; abel
    · have h := hone (f, 1) h1 h2 (hcor f ▸ h0)
      simp only [next, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h
      rw [← h]; abel
    · have h := htwo (f, 0) h0 h1 h2
      simpa only [next, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] using h
    · have h := hone (f, 0) h0 h1 h2
      simpa only [next, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] using h
    · have h := htwo (f, 1) h1 h2 (hcor f ▸ h0)
      simp only [next, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h
      rw [← h]; abel
    · have h := htwo (f, 2) h2 h0 h1
      simp only [next, show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h
      rw [← h]; abel
    · rw [hαline _ h0, hαline _ h1, hαline _ h2]
      simp only [next, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl]
      generalize ((π : ℝ) : Real.Angle) = p at h2π ⊢
      calc p - L (f, 0) + L (f, 2) + (p - L (f, 1) + L (f, 0)) + (p - L (f, 2) + L (f, 1))
          = p + p + p := by abel
        _ = p := by rw [h2π, zero_add]
  have hrotα : ∀ d, ¬Q.IsDisc (S.tail d) → α (S.rot d) = L d - L (S.rot d) := fun d h => by
    rw [hαline _ (by rwa [S.tail_rot])]
    simp only [rot, next_next_next]
    rw [show L (S.mate d) = L d + (π : ℝ) from Q.lineDir_mate d fun hh => h hh.1]
    generalize ((π : ℝ) : Real.Angle) = p at h2π ⊢
    calc p - L (next (S.mate d)) + (L d + p) = p + p + (L d - L (next (S.mate d))) := by abel
      _ = _ := by rw [h2π, zero_add]
  have hvert : ∀ v, ∑ d with S.tail d = v, α d = 0 := fun v => by
    by_cases hv : Q.IsDisc v
    · rw [Finset.sum_congr rfl fun d hd => if_pos ((Finset.mem_filter.1 hd).2.symm ▸ hv),
        show ∑ d with S.tail d = v, (ang d : Real.Angle) =
          ((∑ d with S.tail d = v, ang d : ℝ) : Real.Angle) from
          (map_sum Real.Angle.coeHom _ _).symm,
        show ∑ d with S.tail d = v, ang d = 2 * π from hQ.full v hv, Real.Angle.coe_two_pi]
    · rw [← S.sum_rot α v, Finset.sum_congr rfl fun d hd =>
        hrotα d (by rw [(Finset.mem_filter.1 hd).2]; exact hv), Finset.sum_sub_distrib,
        S.sum_rot L v, sub_self]
  obtain ⟨φ₁, hφm, hφn⟩ := S.exists_direction α hface hvert
  let δ : F × Fin 3 → Real.Angle := fun d => φ₁ d - L d
  have hδm : ∀ d, ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)) → δ (S.mate d) = δ d :=
    fun d h => by
      simp only [δ, hφm, show L (S.mate d) = L d + (π : ℝ) from Q.lineDir_mate d h]
      abel
  have hδc : ∀ d e, ¬Q.IsDisc (S.tail d) → S.tail e = S.tail d → δ e = δ d := by
    intro d e h hde
    obtain ⟨n, rfl⟩ := S.cycle d e hde.symm
    clear hde
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      set m := (fun d => ((S.mate d).1, (S.mate d).2 + 1))^[n] d with hm
      have htail : S.tail m = S.tail d := by
        rw [hm]; clear ih hm m
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact (S.tail_rot _).trans ih
      show δ (S.rot m) = δ m
      have hn := hφn (S.mate m)
      rw [show next (S.mate m) = S.rot m from rfl, hφm, hrotα m (by rwa [htail])] at hn
      simp only [δ, hn]
      generalize ((π : ℝ) : Real.Angle) = p at h2π ⊢
      calc φ₁ m + p + (p - (L m - L (S.rot m))) - L (S.rot m) = p + p + (φ₁ m - L m) := by abel
        _ = _ := by rw [h2π, zero_add]
  obtain ⟨side, hs1, hs2⟩ : ∃ side : Fin 4 → F × Fin 3,
      (∀ i, S.tail (side i) = Q.line i) ∧ ∀ i, S.head (side i) = Q.line (i + 1) := by
    choose side h using Q.exists_side
    exact ⟨side, fun i => (h i).1, fun i => (h i).2⟩
  have hline : ∀ i, ¬Q.IsDisc (Q.line i) := fun i h => h i rfl
  have hstep : ∀ i, δ (side (i + 1)) = δ (side i) := fun i =>
    (hδc (S.mate (side i)) _ (by rw [S.tail_mate, hs2]; exact hline _)
      (by rw [S.tail_mate, hs2, hs1])).trans
      (hδm _ fun h => hline i (hs1 i ▸ h.1))
  have hδ0 : ∀ d, ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)) → δ d = δ (side 0) := by
    have hsides : ∀ i, δ (side i) = δ (side 0) := fun i => by
      fin_cases i
      · rfl
      · exact hstep 0
      · exact (hstep 1).trans (hstep 0)
      · exact (hstep 2).trans ((hstep 1).trans (hstep 0))
    intro d h
    by_cases h0 : Q.IsDisc (S.tail d)
    · obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.head d)).resolve_left fun h1 => h ⟨h0, h1⟩
      rw [← hδm d h, hδc (side i) (S.mate d) (by rw [hs1]; exact hline i)
        (by rw [S.tail_mate, hs1, hi]), hsides]
    · obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.tail d)).resolve_left h0
      rw [hδc (side i) d (by rw [hs1]; exact hline i) (by rw [hs1, hi]), hsides]
  let φ : F × Fin 3 → Real.Angle := fun d => φ₁ d - δ (side 0)
  have hφm' : ∀ d, φ (S.mate d) = φ d + (π : ℝ) := fun d => by simp only [φ, hφm]; abel
  have hφn' : ∀ d, Q.IsDisc (S.head d) →
      φ (next d) = φ d + ((π - ang (next d) : ℝ) : Real.Angle) := fun d h => by
    simp only [φ, hφn, Real.Angle.coe_sub]
    rw [show α (next d) = (ang (next d) : Real.Angle) from
      if_pos (show Q.IsDisc (S.tail (next d)) from h)]
    abel
  have hφL : ∀ d, ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)) → φ d = L d := fun d h => by
    simp only [φ, ← hδ0 d h, δ, sub_sub_cancel]
  let ℓ : F × Fin 3 → ℝ := fun d =>
    √(sideSq (Real.cos (θ (S.tail d) (S.head d))) (r (S.tail d)) (r (S.head d)))
  have hℓ : ∀ d, ℓ (S.mate d) = ℓ d := fun d => by
    simp only [ℓ, S.tail_mate, S.head_mate, hQ.symm (S.head d) (S.tail d), sideSq]
    ring_nf
  let w : F × Fin 3 → ℂ := fun d => ℓ d * unitVec (φ d)
  let C : Set F := {f | ¬Q.IsDiscFace (f, 0)}
  have hclosed : ∀ f ∉ C, ∑ d : F × Fin 3 with d.1 = f, w d = 0 := by
    intro f hf
    have hf0 : Q.IsDiscFace (f, 0) := not_not.1 hf
    have hf1 : Q.IsDiscFace (f, 1) := (Q.isDiscFace_next (f, 0)).2 hf0
    have hf2 : Q.IsDiscFace (f, 2) := (Q.isDiscFace_next (f, 1)).2 hf1
    rw [sum_face]
    have e1 : φ (f, 1) = φ (f, 0) + ((π - ang (f, 1) : ℝ) : Real.Angle) := hφn' (f, 0) hf0.2.1
    have e2 : φ (f, 2) = φ (f, 1) + ((π - ang (f, 2) : ℝ) : Real.Angle) := hφn' (f, 1) hf1.2.1
    have e2' : φ (f, 2) = φ (f, 0) + ((π + ang (f, 0) : ℝ) : Real.Angle) := by
      rw [e2, e1, add_assoc, ← Real.Angle.coe_add]
      congr 2
      simp only [ang, if_pos hf0, if_pos hf1, if_pos hf2]
      linarith [cornerAt_sum (S := S) hQ.mem_Icc hQ.symm hQ.pos f]
    simp only [w, e1, e2', unitVec_add]
    have h := triangle_closes (cos_mem_Icc (hQ.mem_Icc (S.corner f 1) (S.corner f 2)))
      (cos_mem_Icc (hQ.mem_Icc (S.corner f 0) (S.corner f 2)))
      (cos_mem_Icc (hQ.mem_Icc (S.corner f 0) (S.corner f 1))) (hQ.pos (S.corner f 0))
      (hQ.pos (S.corner f 1)) (hQ.pos (S.corner f 2))
    simp only [ang, if_pos hf0, if_pos hf1, cornerAt, ℓ, tail, head, next,
      hQ.symm (S.corner f 2) (S.corner f 0), hQ.symm (S.corner f 1) (S.corner f 0),
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (0 : Fin 3) + 1 = 1 from rfl] at h ⊢
    linear_combination unitVec (φ (f, 0)) * h
  let Lset : Finset V := Finset.univ.image Q.line
  have hLset : ∀ {v}, Q.IsDisc v ↔ v ∉ Lset := fun {v} => by
    simp [Lset, IsDisc]
  have hmem : ∀ i, Q.line i ∈ Lset := fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hconn : ∀ a ∈ Lset, ∀ b ∈ Lset, Relation.ReflTransGen
      (fun a b => ∃ d, S.tail d = a ∧ S.head d = b ∧ b ∈ Lset) a b := by
    intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have step : ∀ i, Relation.ReflTransGen
        (fun a b => ∃ d, S.tail d = a ∧ S.head d = b ∧ b ∈ Lset) (Q.line i) (Q.line (i + 1)) :=
      fun i => .single ⟨side i, hs1 i, hs2 i, hmem _⟩
    have around : ∀ k : Fin 4, Relation.ReflTransGen
        (fun a b => ∃ d, S.tail d = a ∧ S.head d = b ∧ b ∈ Lset) (Q.line i) (Q.line (i + k)) := by
      intro k
      fin_cases k
      · exact (add_zero i).symm ▸ .refl
      · exact step i
      · exact (step i).trans (add_assoc i 1 1 ▸ step (i + 1))
      · exact ((step i).trans (add_assoc i 1 1 ▸ step (i + 1))).trans
          (add_assoc i 2 1 ▸ step (i + 2))
    simpa using around (j - i)
  have hanti : ∀ d, w (S.mate d) = -w d := fun d => by simp [w, hℓ, hφm', unitVec_add_pi]
  obtain ⟨p, hp⟩ := S.exists_potential_off hconn ⟨_, hmem 0⟩ hanti (S.sum_antisymm hanti)
    fun f hf => hclosed f fun hC => hC ⟨hLset.2 (hf 0), hLset.2 (hf 1), hLset.2 (hf 2)⟩
  have hsub : ∀ d, Q.IsDisc (S.tail d) → Q.IsDisc (S.head d) →
      p (S.head d) - p (S.tail d) = ℓ d * unitVec (φ d) := fun d h1 h2 => by
    rw [← hp d (hLset.1 h1) (hLset.1 h2)]
  refine ⟨⟨p, φ, ang, fun j => axisCoord j (p (S.third (side (j + 3)))), hsub, hφL, hφm', hφn',
    fun d hd => ?_, fun d hd => if_neg hd, fun d j hd hj => ?_⟩⟩
  · simp only [ang, if_pos hd]; exact cornerAt_mem hQ.mem_Icc hQ.pos d
  · let it : ℕ → F × Fin 3 := fun n =>
      (fun d => ((S.mate d).1, (S.mate d).2 + 1))^[n] (S.mate (side (j + 3)))
    suffices hgoal : ∀ n, S.tail (it n) = Q.line j ∧ (Q.IsDisc (S.head (it n)) →
        axisCoord j (p (S.head (it n))) = axisCoord j (p (S.third (side (j + 3))))) by
      have ht : S.tail (S.mate (side (j + 3))) = S.tail (S.mate d) := by
        rw [S.tail_mate, S.tail_mate, hs2, hj, add_assoc, show (3 : Fin 4) + 1 = 0 from rfl,
          add_zero]
      obtain ⟨n, hn⟩ := S.cycle _ _ ht
      have := (hgoal n).2
      simp only [it, hn, S.head_mate] at this
      exact this hd
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun h => absurd h ?_⟩
      · simp only [it, Function.iterate_zero, id, S.tail_mate, hs2, add_assoc,
          show (3 : Fin 4) + 1 = 0 from rfl, add_zero]
      · simp only [it, Function.iterate_zero, id, S.head_mate, hs1]; exact hline _
    | succ n ih =>
      simp only [it, Function.iterate_succ_apply'] at ih ⊢
      obtain ⟨iht, ihh⟩ := ih
      generalize (fun d => ((S.mate d).1, (S.mate d).2 + 1))^[n] (S.mate (side (j + 3))) = m at *
      change S.tail (S.rot m) = Q.line j ∧ (Q.IsDisc (S.third (S.mate m)) →
        axisCoord j (p (S.third (S.mate m))) = _)
      refine ⟨(S.tail_rot m).trans iht, fun h3 => ?_⟩
      by_cases hm : Q.IsDisc (S.head m)
      · rw [← ihh hm]
        set e := next (next (S.mate m)) with he
        have te : S.tail e = S.third (S.mate m) := rfl
        have he' : S.head e = S.head m := by
          rw [he, head_next_next, S.tail_mate]
        have hnd : ¬Q.IsDiscFace (S.mate m) := fun h => hline j (by
          have := h.2.1; rwa [S.head_mate, iht] at this)
        have hdir := hφn' e (he' ▸ hm)
        rw [he, next_next_next, hφL (S.mate m) fun h => hline j (by
          have := h.2; rwa [S.head_mate, iht] at this), show ang (S.mate m) = π / 2 from if_neg hnd]
          at hdir
        simp only [L, S.tail_mate, S.head_mate, iht, Q.lineDir_disc_line hm] at hdir
        have hval := hsub e (te ▸ h3) (he' ▸ hm)
        rw [te, he'] at hval
        rw [← sub_eq_zero, ← axisCoord_sub, ← neg_sub, hval, ← neg_mul, ← Complex.ofReal_neg,
          axisCoord_ofReal_mul, axisCoord_unitVec, he, hdir, sub_add_cancel_left,
          Real.Angle.cos_neg, Real.Angle.cos_coe]
        simp
      · obtain ⟨i, hi⟩ := (Q.isDisc_or_line _).resolve_left hm
        have hij := Q.eq_succ_of_third (d := S.mate m) ((S.tail_mate m).trans hi.symm)
          ((S.head_mate m).trans iht) h3
        have : i = j + 3 := by subst hij; rw [add_assoc, show (1 : Fin 4) + 3 = 0 from rfl, add_zero]
        rw [Q.simple (a₁ := S.mate m) (a₂ := side (j + 3)) (Prod.ext
          (by simp only [S.tail_mate, hs1, ← hi, this]) (by simp only [S.head_mate, hs2, iht, add_assoc,
            show (3 : Fin 4) + 1 = 0 from rfl, add_zero]))]

end IdealQuad

end Sphere

end CirclePattern
