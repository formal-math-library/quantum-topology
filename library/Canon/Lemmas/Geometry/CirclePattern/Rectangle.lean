/-
The discs of a rectangle layout tile the rectangle between the four lines.
-/
import Canon.Lemmas.Geometry.CirclePattern.RectangleLayout

/-!
# The geometry of a rectangle layout

In a rectangle layout the triangles of discs are positively oriented, so the crossings of a ray
with their sides count how often a point is covered. Those sides with a line on the other side
telescope to the four sides of the rectangle, whence every generic point of the rectangle lies in
exactly one triangle.

## Main results

* `CirclePattern.Sphere.IdealQuad.RectangleLayout.card_inFace_eq`: the covering count.
-/

noncomputable section

open Real Set Complex
open scoped Real

namespace CirclePattern

/-- The axis `i` seen from the axis `j`. -/
theorem axisCoord_axisDir (i j : Fin 4) :
    axisCoord j (unitVec (axisDir i)) = ![1, 0, -1, 0] (i - j) := by
  rw [axisCoord_unitVec, axisDir, axisDir, ← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.cos_sub]
  have e3 : (3 : ℝ) * (π / 2) = π / 2 + π := by ring
  have e2 : (2 : ℝ) * (π / 2) = π := by ring
  fin_cases i <;> fin_cases j <;>
    simp [e2, e3, Real.cos_add_pi, Real.sin_add_pi]

/-- A direction between two others, as a combination of them. -/
theorem unitVec_sector (φ : Real.Angle) (s α : ℝ) :
    (Real.sin α : ℂ) * unitVec (φ + (s : Real.Angle)) =
      (Real.sin (α - s) : ℂ) * unitVec φ + (Real.sin s : ℂ) * unitVec (φ + (α : Real.Angle)) := by
  rw [unitVec_add, unitVec_add, unitVec_coe, unitVec_coe, Real.sin_sub]
  push_cast
  ring

namespace Sphere

namespace IdealQuad

variable {V F : Type*} [Fintype V] [Fintype F]
  {S : Sphere V F} {Q : S.IdealQuad} {θ : V → V → ℝ} {r : V → ℝ}

namespace RectangleLayout

variable (hQ : Q.IsRectangleRadii θ r) (P : Q.RectangleLayout θ r)

/-- The area at `z` on the left of a dart. -/
def area (z : ℂ) (d : F × Fin 3) : ℝ :=
  cross (P.pos (S.head d) - P.pos (S.tail d)) (z - P.pos (S.tail d))

/-- The open triangle of a face. -/
def InFace (f : F) (z : ℂ) : Prop := ∀ i, 0 < P.area z (f, i)

/-- The open rectangle. -/
def InRect (z : ℂ) : Prop := ∀ j, axisCoord j z < P.level j

/-- A point level with no centre, on no line through two neighbours and on none of the four
lines. -/
def IsGeneric (z : ℂ) : Prop :=
  (∀ d, Q.IsDisc (S.tail d) → Q.IsDisc (S.head d) →
    z.im ≠ (P.pos (S.tail d)).im ∧ P.area z d ≠ 0) ∧ ∀ j, axisCoord j z ≠ P.level j

/-- A disc face has all three darts between discs. -/
theorem isDiscFace_dart {f : F} (hf : Q.IsDiscFace (f, 0)) (i : Fin 3) : Q.IsDiscFace (f, i) := by
  have h1 : Q.IsDiscFace (f, 1) := (Q.isDiscFace_next (f, 0)).2 hf
  have h2 : Q.IsDiscFace (f, 2) := (Q.isDiscFace_next (f, 1)).2 h1
  fin_cases i
  · exact hf
  · exact h1
  · exact h2

/-- The property does not depend on the dart. -/
theorem isDiscFace_iff (d : F × Fin 3) : Q.IsDiscFace d ↔ Q.IsDiscFace (d.1, 0) := by
  obtain ⟨f, i⟩ := d
  fin_cases i
  · rfl
  · exact Q.isDiscFace_next (f, 0)
  · exact (Q.isDiscFace_next (f, 1)).trans (Q.isDiscFace_next (f, 0))

include hQ

/-- The sides between discs are non-degenerate. -/
theorem sideLen_pos (d : F × Fin 3) :
    0 < √(sideSq (Real.cos (θ (S.tail d) (S.head d))) (r (S.tail d)) (r (S.head d))) :=
  Real.sqrt_pos.2 (sideSq_pos (cos_mem_Icc (hQ.mem_Icc _ _)).1 (hQ.pos _) (hQ.pos _).le)

/-- The squared length of a side between discs. -/
theorem normSq_side {d : F × Fin 3} (h1 : Q.IsDisc (S.tail d)) (h2 : Q.IsDisc (S.head d)) :
    normSq (P.pos (S.head d) - P.pos (S.tail d)) =
      sideSq (Real.cos (θ (S.tail d) (S.head d))) (r (S.tail d)) (r (S.head d)) := by
  rw [P.pos_sub d h1 h2, map_mul, normSq_ofReal, unitVec, Circle.normSq_coe, mul_one,
    Real.mul_self_sqrt (sideSq_pos (cos_mem_Icc (hQ.mem_Icc _ _)).1 (hQ.pos _) (hQ.pos _).le).le]

/-- The distance of two neighbouring centres. -/
theorem dist_sq {d : F × Fin 3} (h1 : Q.IsDisc (S.tail d)) (h2 : Q.IsDisc (S.head d)) :
    dist (P.pos (S.tail d)) (P.pos (S.head d)) ^ 2 = r (S.tail d) ^ 2 + r (S.head d) ^ 2 +
      2 * r (S.tail d) * r (S.head d) * Real.cos (θ (S.tail d) (S.head d)) := by
  rw [dist_comm, Complex.dist_eq, ← normSq_eq_norm_sq, P.normSq_side hQ h1 h2, sideSq]
  ring

/-- The triangles of discs are positively oriented. -/
theorem cross_pos {d : F × Fin 3} (h : Q.IsDiscFace d) :
    0 < cross (P.pos (S.head d) - P.pos (S.tail d)) (P.pos (S.third d) - P.pos (S.tail d)) := by
  have h' := (Q.isDiscFace_next d).2 h
  have e : cross (P.pos (S.head d) - P.pos (S.tail d)) (P.pos (S.third d) - P.pos (S.tail d)) =
      cross (P.pos (S.head d) - P.pos (S.tail d))
        (P.pos (S.head (next d)) - P.pos (S.tail (next d))) := by
    simp only [cross, sub_re, sub_im, third, show S.tail (next d) = S.head d from rfl]; ring
  rw [e, P.pos_sub d h.1 h.2.1, P.pos_sub (next d) h'.1 h'.2.1, cross_unitVec,
    P.dir_next d h.2.1, add_sub_cancel_left, Real.Angle.sin_coe, Real.sin_pi_sub]
  exact mul_pos (mul_pos (sideLen_pos hQ _) (sideLen_pos hQ _))
    (Real.sin_pos_of_mem_Ioo (P.angle_discFace _ h'))

omit hQ

/-- The direction from a disc to the third corner of the face of a dart. -/
theorem dir_mate_next_next {d : F × Fin 3} (h : Q.IsDisc (S.tail d)) :
    P.dir (S.mate (next (next d))) = P.dir d + (P.angle d : Real.Angle) := by
  have hd := P.dir_next (next (next d)) (by rwa [head_next_next])
  rw [next_next_next] at hd
  rw [P.dir_mate, hd, add_assoc, ← Real.Angle.coe_add, sub_add_cancel]

/-- A side between discs with a line across runs against the direction a quarter turn before
that line. -/
theorem boundary {d : F × Fin 3} (h1 : Q.IsDisc (S.tail d)) (h2 : Q.IsDisc (S.head d))
    (hnf : ¬Q.IsDiscFace d) :
    ∃ j, S.third d = Q.line j ∧ P.dir d = axisDir j + ((-(π / 2) : ℝ) : Real.Angle) := by
  obtain ⟨j, hj⟩ := (Q.isDisc_or_line (S.third d)).resolve_left fun h => hnf ⟨h1, h2, h⟩
  refine ⟨j, hj.symm, ?_⟩
  have hn := P.dir_next d h2
  rw [P.dir_line (next d) fun h => h.2 j hj, show S.tail (next d) = S.head d from rfl,
    show S.head (next d) = S.third d from rfl, ← hj, Q.lineDir_disc_line h2,
    P.angle_lineFace _ fun h => hnf ((Q.isDiscFace_next d).1 h)] at hn
  rw [hn, add_assoc, ← Real.Angle.coe_add, show π - π / 2 + -(π / 2) = 0 by ring,
    Real.Angle.coe_zero, add_zero]

/-- The centres of both ends of such a side lie on that line. -/
theorem coord_eq_of_boundary {d : F × Fin 3} {j : Fin 4} (h1 : Q.IsDisc (S.tail d))
    (h2 : Q.IsDisc (S.head d)) (hj : S.third d = Q.line j) :
    axisCoord j (P.pos (S.tail d)) = P.level j ∧ axisCoord j (P.pos (S.head d)) = P.level j :=
  ⟨(S.tail_mate (next (next d))).trans (head_next_next d) ▸
      P.coord_eq (S.mate (next (next d))) j (by rwa [S.tail_mate, head_next_next])
        ((S.head_mate _).trans hj),
    P.coord_eq (next d) j h2 hj⟩

/-- Crossings of a vertical segment. -/
theorem crossing_vertical {a b z : ℂ} {A : ℝ} (ha : a.re = A) (hb : b.re = A) (hA : z.re ≠ A)
    (hza : z.im ≠ a.im) (hzb : z.im ≠ b.im) :
    crossing a b z = (if z.re < A then 1 else 0) *
      ((if a.im < z.im then 1 else 0) - if b.im < z.im then 1 else 0) := by
  have e : cross (b - a) (z - a) = -((b.im - a.im) * (z.re - A)) := by
    simp only [cross, sub_re, sub_im, ha, hb]; ring
  rw [crossing, e]
  rcases hA.lt_or_gt with hA | hA <;> rcases hza.lt_or_gt with hza | hza <;>
    rcases hzb.lt_or_gt with hzb | hzb <;>
    simp [hA, hA.not_gt, hza, hza.not_gt, hzb, hzb.not_gt] <;> nlinarith

/-- Crossings of a horizontal segment. -/
theorem crossing_horizontal {a b z : ℂ} (h : a.im = b.im) : crossing a b z = 0 := by
  rw [crossing, if_neg fun h' => lt_asymm h'.1 (h ▸ h'.2.1),
    if_neg fun h' => lt_asymm h'.1 (h ▸ h'.2.1)]

include hQ

open Classical in
/-- A generic point is in as many triangles as it is times inside the four sides. -/
theorem card_inFace_eq {z : ℂ} (hz : P.IsGeneric z) :
    ((Finset.univ.filter fun f => Q.IsDiscFace (f, 0) ∧ P.InFace f z).card : ℤ) =
      ((if z.re < P.level 0 then (1 : ℤ) else 0) - if z.re < -P.level 2 then 1 else 0) *
        ((if -P.level 3 < z.im then (1 : ℤ) else 0) - if P.level 1 < z.im then 1 else 0) := by
  let χ : Fin 4 → ℤ :=
    ![if z.re < P.level 0 then 1 else 0, 0, if z.re < -P.level 2 then 1 else 0, 0]
  let ψ : Fin 4 → ℂ → ℤ := fun j x => χ j * if x.im < z.im then 1 else 0
  let ω : F × Fin 3 → ℤ := fun d =>
    if Q.IsDisc (S.tail d) then
      if Q.IsDisc (S.head d) then crossing (P.pos (S.tail d)) (P.pos (S.head d)) z
      else ∑ j, if Q.line j = S.head d then ψ j (P.pos (S.tail d)) else 0
    else
      if Q.IsDisc (S.head d) then -∑ j, if Q.line j = S.tail d then ψ j (P.pos (S.head d)) else 0
      else 0
  have hanti : ∀ d, ω (S.mate d) = -ω d := fun d => by
    simp only [ω, S.tail_mate, S.head_mate]
    split_ifs
    · rw [crossing_swap]
    all_goals simp
  have hωto : ∀ d j, Q.IsDisc (S.tail d) → S.head d = Q.line j → ω d = ψ j (P.pos (S.tail d)) :=
    fun d j h1 h2 => by
      have hn : ¬Q.IsDisc (S.head d) := fun h => h j h2.symm
      simp only [ω, if_pos h1, if_neg hn]
      simp only [h2, Q.line_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hωfrom : ∀ d i, Q.IsDisc (S.head d) → S.tail d = Q.line i → ω d = -ψ i (P.pos (S.head d)) :=
    fun d i h1 h2 => by
      have hn : ¬Q.IsDisc (S.tail d) := fun h => h i h2.symm
      simp only [ω, if_pos h1, if_neg hn]
      simp only [h2, Q.line_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hωll : ∀ d, ¬Q.IsDisc (S.tail d) → ¬Q.IsDisc (S.head d) → ω d = 0 := fun d h1 h2 => by
    simp only [ω, if_neg h1, if_neg h2]
  let g : Fin 4 → ℤ := ![χ 0 * if P.level 1 < z.im then 1 else 0,
    -(χ 2 * if P.level 1 < z.im then 1 else 0), χ 2 * if -P.level 3 < z.im then 1 else 0,
    -(χ 0 * if -P.level 3 < z.im then 1 else 0)]
  obtain ⟨side, hs1, hs2⟩ : ∃ side : Fin 4 → F × Fin 3,
      (∀ i, S.tail (side i) = Q.line i) ∧ ∀ i, S.head (side i) = Q.line (i + 1) := by
    choose side h using Q.exists_side
    exact ⟨side, fun i => (h i).1, fun i => (h i).2⟩
  have hline : ∀ i, ¬Q.IsDisc (Q.line i) := fun i h => h i rfl
  let K : F → ℤ := fun f => ∑ i, if (side i).1 = f then g i else 0
  have hK : ∀ d, Q.IsDisc (S.third d) → ¬Q.IsDisc (S.tail d) → ¬Q.IsDisc (S.head d) →
      ω d + ω (next d) + ω (next (next d)) = K d.1 := by
    intro d h3 h1 h2
    obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.tail d)).resolve_left h1
    obtain ⟨j, hj⟩ := (Q.isDisc_or_line (S.head d)).resolve_left h2
    have hji := Q.eq_succ_of_third hi.symm hj.symm h3
    subst hji
    have hd : side i = d :=
      Q.simple (Prod.ext (show S.tail (side i) = S.tail d from (hs1 i).trans hi)
        (show S.head (side i) = S.head d from (hs2 i).trans hj))
    have hKd : K d.1 = g i := by
      simp only [K]
      rw [Finset.sum_eq_single i (fun k _ hki => if_neg fun hk => ?_) (by simp), if_pos (by rw [hd])]
      have hk3 : S.third d = S.third (side k) ∨ S.third d = S.tail (side k) ∨
          S.third d = S.head (side k) := by
        have h : ∀ a b : Fin 3, a + 1 + 1 = b + 1 + 1 ∨ a + 1 + 1 = b ∨ a + 1 + 1 = b + 1 := by
          decide
        obtain ⟨f, a⟩ := d
        have hk' : side k = (f, (side k).2) := Prod.ext hk rfl
        rw [hk']
        rcases h a (side k).2 with e | e | e
        · exact Or.inl (congrArg (S.corner f) e)
        · exact Or.inr (Or.inl (congrArg (S.corner f) e))
        · exact Or.inr (Or.inr (congrArg (S.corner f) e))
      rcases hk3 with e | e | e
      · have : d.2 = (side k).2 := by
          obtain ⟨f, a⟩ := d
          have hk' : side k = (f, (side k).2) := Prod.ext hk rfl
          rw [hk'] at e
          have := S.corner_injective f e
          simpa [next, add_left_inj] using this
        exact hki (Q.line_injective (by
          rw [← hs1 k, ← hs1 i, hd, show side k = d from Prod.ext hk this.symm]))
      · exact hline k (hs1 k ▸ e ▸ h3)
      · exact hline (k + 1) (hs2 k ▸ e ▸ h3)
    have hto := hωfrom (next d) (i + 1) h3 hj.symm
    have hfrom := hωto (next (next d)) i h3 (by rw [head_next_next]; exact hi.symm)
    have c0 := P.coord_eq (next (next d)) i h3 (by rw [head_next_next]; exact hi.symm)
    have c1 := P.coord_eq (S.mate (next d)) (i + 1)
      (by rw [S.tail_mate]; exact h3) (by rw [S.head_mate]; exact hj.symm)
    rw [S.tail_mate] at c1
    rw [hωll d h1 h2, hto, hfrom, zero_add, hKd]
    simp only [show S.head (next d) = S.third d from rfl,
      show S.tail (next (next d)) = S.third d from rfl] at c0 c1 ⊢
    generalize P.pos (S.third d) = c at c0 c1 ⊢
    fin_cases i <;> simp [axisCoord] at c0 c1 <;>
      simp [g, ψ, χ, ← c0, ← c1]
  have hK0 : ∀ f, (∀ a : Fin 3, Q.IsDisc (S.tail (f, a)) ∨ Q.IsDisc (S.head (f, a))) → K f = 0 :=
    fun f hf => Finset.sum_eq_zero fun i _ => if_neg fun h => by
      rcases hf (side i).2 with e | e <;> rw [← h] at e
      · exact hline i (hs1 i ▸ e)
      · exact hline (i + 1) (hs2 i ▸ e)
  have hone : ∀ d, ¬Q.IsDisc (S.tail d) → Q.IsDisc (S.head d) → Q.IsDisc (S.third d) →
      ω d + ω (next d) + ω (next (next d)) = 0 := by
    intro d h1 h2 h3
    obtain ⟨i, hi⟩ := (Q.isDisc_or_line (S.tail d)).resolve_left h1
    obtain ⟨c0, c1⟩ := P.coord_eq_of_boundary (d := next d) h2 h3
      (show S.third (next d) = Q.line i by rw [third, head_next_next]; exact hi.symm)
    rw [hωfrom d i h2 hi.symm, hωto (next (next d)) i h3 (by rw [head_next_next]; exact hi.symm)]
    simp only [ω, show S.tail (next d) = S.head d from rfl,
      show S.head (next d) = S.third d from rfl, show S.tail (next (next d)) = S.third d from rfl,
      if_pos h2, if_pos h3] at c0 c1 ⊢
    obtain ⟨ha, -⟩ := hz.1 (next d) h2 h3
    have hb := (hz.1 (S.mate (next d)) (by rw [S.tail_mate]; exact h3)
      (by rw [S.head_mate]; exact h2)).1
    rw [S.tail_mate] at hb
    have hzj := hz.2 i
    simp only [show S.tail (next d) = S.head d from rfl,
      show S.head (next d) = S.third d from rfl] at ha hb
    generalize P.pos (S.head d) = a at *
    generalize P.pos (S.third d) = b at *
    fin_cases i <;> simp [axisCoord] at c0 c1 hzj <;> simp [ψ, χ]
    · rw [crossing_vertical c0 c1 hzj ha hb]; split_ifs <;> simp
    · exact crossing_horizontal (c0.trans c1.symm)
    · rw [crossing_vertical (A := -P.level 2) (by linarith) (by linarith) (by
        intro h; exact hzj (by linarith)) ha hb]; split_ifs <;> simp
    · exact crossing_horizontal (by linarith)
  have hcor : ∀ f, S.tail (f, 0) = S.third (f, 1) := fun f =>
    congrArg (S.corner f) (show (0 : Fin 3) = 1 + 1 + 1 by decide)
  have hcor' : ∀ f, S.tail (f, 1) = S.third (f, 2) := fun f =>
    congrArg (S.corner f) (show (1 : Fin 3) = 2 + 1 + 1 by decide)
  have hface : ∀ f, ω (f, 0) + ω (f, 1) + ω (f, 2) =
      (if Q.IsDiscFace (f, 0) ∧ P.InFace f z then 1 else 0) + K f := by
    intro f
    by_cases hf : Q.IsDiscFace (f, 0)
    · have hf1 : Q.IsDiscFace (f, 1) := (Q.isDiscFace_next (f, 0)).2 hf
      have hf2 : Q.IsDiscFace (f, 2) := (Q.isDiscFace_next (f, 1)).2 hf1
      rw [hK0 f (fun a => Or.inl (isDiscFace_dart hf a).1), add_zero]
      simp only [ω, if_pos hf.1, if_pos hf.2.1, if_pos hf1.1, if_pos hf1.2.1, if_pos hf2.1,
        if_pos hf2.2.1]
      have hc := P.cross_pos hQ hf
      obtain ⟨i0, a0⟩ := hz.1 (f, 0) hf.1 hf.2.1
      obtain ⟨i1, a1⟩ := hz.1 (f, 1) hf1.1 hf1.2.1
      obtain ⟨i2, a2⟩ := hz.1 (f, 2) hf2.1 hf2.2.1
      simp only [area, show S.head (f, (0 : Fin 3)) = S.tail (f, 1) from rfl,
        show S.head (f, (1 : Fin 3)) = S.tail (f, 2) from rfl,
        show S.head (f, (2 : Fin 3)) = S.tail (f, 0) from rfl,
        show S.third (f, (0 : Fin 3)) = S.tail (f, 2) from rfl] at hc a0 a1 a2 ⊢
      rw [crossing_triangle hc a0 a1 a2 i0 i1 i2]
      refine if_congr ?_ rfl rfl
      simp only [hf, true_and, InFace, area, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      rfl
    rw [if_neg fun h => hf h.1, zero_add]
    by_cases h0 : Q.IsDisc (S.tail (f, 0)) <;> by_cases h1 : Q.IsDisc (S.tail (f, 1)) <;>
      by_cases h2 : Q.IsDisc (S.tail (f, 2))
    · exact absurd ⟨h0, h1, h2⟩ hf
    · have h := hone (f, 2) h2 h0 h1
      simp only [next, show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h
      rw [hK0 f fun a => by
        fin_cases a
        exacts [Or.inl h0, Or.inl h1, Or.inr h0]]
      linear_combination h
    · have h := hone (f, 1) h1 h2 (hcor f ▸ h0)
      simp only [next, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h
      rw [hK0 f fun a => by
        fin_cases a
        exacts [Or.inl h0, Or.inr h2, Or.inl h2]]
      linear_combination h
    · have h := hK (f, 1) (hcor f ▸ h0) h1 h2
      simp only [next, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h
      linear_combination h
    · have h := hone (f, 0) h0 h1 h2
      simp only [next, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at h
      rw [hK0 f fun a => by
        fin_cases a
        exacts [Or.inr h1, Or.inl h1, Or.inl h2]]
      linear_combination h
    · have h := hK (f, 2) (hcor' f ▸ h1) h2 h0
      simp only [next, show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 1 = 1 from rfl] at h
      linear_combination h
    · exact hK (f, 0) h2 h0 h1
    · have e : K f = 0 := Finset.sum_eq_zero fun i _ => if_neg fun h => by
        have hd := Q.third_ascending (hs1 i) (hs2 i)
        have hcases : ∀ a : Fin 3, ¬Q.IsDisc (S.tail (f, a)) := fun a => by
          fin_cases a
          exacts [h0, h1, h2]
        exact hcases ((side i).2 + 1 + 1) (h ▸ hd)
      rw [e, hωll (f, 0) h0 h1, hωll (f, 1) h1 h2, hωll (f, 2) h2 h0]; rfl
  have hsum := S.sum_antisymm hanti
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fin.sum_univ_three, hface, Finset.sum_add_distrib, Finset.sum_boole, K] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_four, g, χ,
    Matrix.cons_val] at hsum
  linear_combination hsum

end RectangleLayout

end IdealQuad

end Sphere

end CirclePattern
