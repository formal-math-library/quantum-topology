/-
Homeomorphisms of the plane that bend the lines in one direction.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves

/-!
# Bends of the plane

A bend moves one point of each vertical line within a fixed interval and is linear on the two
sides of that point.  It is isotopic to the identity through bends and moves nothing outside the
strip of that interval.

* `FoamCat.PlaneBends.bend`: the bend of one line.
* `FoamCat.PlaneBends.Track`: where the points of all vertical lines are and where they go.
* `FoamCat.PlaneBends.Track.isotopy`: the isotopy from the identity to the bend of a track.
* `FoamCat.PlaneBends.stretchIsotopy`: the isotopy to the stretch of the left half plane.
* `FoamCat.PlaneBends.swapIsotopy`, `FoamCat.PlaneBends.transIsotopy`: an isotopy seen with the
  coordinates exchanged, and one isotopy followed by another.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FoamCat.PlaneBends

/-- The height of the tent over `[a, b]` with apex over `p`. -/
def tent (a b p s : ℝ) : ℝ := max 0 (min ((s - a) / (p - a)) ((b - s) / (b - p)))

/-- The line bent over `[a, b]` so that `p` goes to `q`. -/
def bend (a b p q s : ℝ) : ℝ := s + (q - p) * tent a b p s

theorem bend_of_eq (a b p s : ℝ) : bend a b p p s = s := by simp [bend]

theorem tent_le_one {a b p : ℝ} (hp : p ∈ Ioo a b) (s : ℝ) : tent a b p s ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total s p with h | h
  · exact (min_le_left _ _).trans ((div_le_one (sub_pos.2 hp.1)).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (sub_pos.2 hp.2)).2 (by linarith))

theorem tent_of_le {a b p s : ℝ} (hp : p ∈ Ioo a b) (h₁ : a ≤ s) (h₂ : s ≤ p) :
    tent a b p s = (s - a) / (p - a) := by
  have ha := sub_pos.2 hp.1
  have hb := sub_pos.2 hp.2
  have h : (s - a) / (p - a) ≤ 1 := (div_le_one ha).2 (by linarith)
  have h' : 1 ≤ (b - s) / (b - p) := (one_le_div hb).2 (by linarith)
  rw [tent, min_eq_left (h.trans h'), max_eq_right (div_nonneg (by linarith) ha.le)]

theorem tent_of_ge {a b p s : ℝ} (hp : p ∈ Ioo a b) (h₁ : p ≤ s) (h₂ : s ≤ b) :
    tent a b p s = (b - s) / (b - p) := by
  have ha := sub_pos.2 hp.1
  have hb := sub_pos.2 hp.2
  have h : (b - s) / (b - p) ≤ 1 := (div_le_one hb).2 (by linarith)
  have h' : 1 ≤ (s - a) / (p - a) := (one_le_div ha).2 (by linarith)
  rw [tent, min_eq_right (h.trans h'), max_eq_right (div_nonneg (by linarith) hb.le)]

theorem tent_outside {a b p s : ℝ} (hp : p ∈ Ioo a b) (h : s ≤ a ∨ b ≤ s) :
    tent a b p s = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.2 hp.1).le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.2 hp.2).le)

/-- Bending back undoes a bend. -/
theorem bend_bend {a b p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (s : ℝ) :
    bend a b q p (bend a b p q s) = s := by
  have ha := sub_pos.2 hp.1
  have hb := sub_pos.2 hp.2
  have ha' := sub_pos.2 hq.1
  have hb' := sub_pos.2 hq.2
  by_cases hout : s ≤ a ∨ b ≤ s
  · simp [bend, tent_outside hp hout, tent_outside hq hout]
  · push Not at hout
    rcases le_total s p with h | h
    · have e : bend a b p q s = a + (s - a) * ((q - a) / (p - a)) := by
        rw [bend, tent_of_le hp hout.1.le h]
        field_simp
        ring
      have hr : (s - a) * ((q - a) / (p - a)) ≤ q - a := by
        rw [mul_div_assoc', div_le_iff₀ ha]
        nlinarith
      have hr0 : 0 ≤ (s - a) * ((q - a) / (p - a)) :=
        mul_nonneg (by linarith) (div_nonneg ha'.le ha.le)
      rw [e, bend, tent_of_le hq (by linarith) (by linarith)]
      field_simp
      ring
    · have e : bend a b p q s = b - (b - s) * ((b - q) / (b - p)) := by
        rw [bend, tent_of_ge hp h hout.2.le]
        field_simp
        ring
      have hr : (b - s) * ((b - q) / (b - p)) ≤ b - q := by
        rw [mul_div_assoc', div_le_iff₀ hb]
        nlinarith
      have hr0 : 0 ≤ (b - s) * ((b - q) / (b - p)) :=
        mul_nonneg (by linarith) (div_nonneg hb'.le hb.le)
      rw [e, bend, tent_of_ge hq (by linarith) (by linarith)]
      field_simp
      ring

/-- On each vertical line the point `p x` is to go to `q x`, both inside `(a, b)`, unless they are
equal. -/
structure Track (a b : ℝ) where
  /-- The point. -/
  p : ℝ → ℝ
  /-- Where it goes. -/
  q : ℝ → ℝ
  /-- The points move continuously with the line. -/
  continuous_p : Continuous p
  /-- So do their images. -/
  continuous_q : Continuous q
  /-- A point that moves is inside, and so is its image. -/
  mem : ∀ x, p x = q x ∨ p x ∈ Ioo a b ∧ q x ∈ Ioo a b

namespace Track

variable {a b : ℝ} (T : Track a b)

/-- The place of the moving point at the time `t`. -/
def place (t x : ℝ) : ℝ := T.p x + DrawnCurves.clampUnit t * (T.q x - T.p x)

theorem place_mem (t x : ℝ) :
    T.p x = T.place t x ∨ T.p x ∈ Ioo a b ∧ T.place t x ∈ Ioo a b := by
  rcases T.mem x with h | ⟨h₁, h₂⟩
  · left
    simp [place, h]
  · refine Or.inr ⟨h₁, ?_⟩
    obtain ⟨h0, h1⟩ := DrawnCurves.clampUnit_mem t
    have h := convex_Ioo a b h₁ h₂ (a := 1 - DrawnCurves.clampUnit t) (by linarith) h0 (by ring)
    rwa [smul_eq_mul, smul_eq_mul, show (1 - DrawnCurves.clampUnit t) * T.p x +
      DrawnCurves.clampUnit t * T.q x = T.place t x by simp [place]; ring] at h

theorem place_zero (x : ℝ) : T.place 0 x = T.p x := by simp [place, DrawnCurves.clampUnit_zero]

theorem place_one (x : ℝ) : T.place 1 x = T.q x := by simp [place, DrawnCurves.clampUnit_one]

theorem continuous_place : Continuous fun z : ℝ × ℝ => T.place z.1 z.2 :=
  (T.continuous_p.comp continuous_snd).add ((DrawnCurves.continuous_clampUnit.comp continuous_fst).mul
    ((T.continuous_q.comp continuous_snd).sub (T.continuous_p.comp continuous_snd)))

/-- Bends along continuous places are continuous. -/
theorem continuous_bend {ι : Type*} [TopologicalSpace ι] {P Q S : ι → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hS : Continuous S)
    (h : ∀ i, P i = Q i ∨ P i ∈ Ioo a b ∧ Q i ∈ Ioo a b) :
    Continuous fun i => bend a b (P i) (Q i) (S i) := by
  have hle : ∀ i, |(Q i - P i) * tent a b (P i) (S i)| ≤ |Q i - P i| := fun i => by
    rcases h i with e | ⟨e, -⟩
    · simp [e]
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (by rw [abs_of_nonneg (le_max_left _ _)]; exact tent_le_one e _)
  refine continuous_iff_continuousAt.2 fun i => ?_
  rcases h i with e | ⟨e, -⟩
  · refine hS.continuousAt.add ?_
    show Tendsto _ _ (𝓝 ((Q i - P i) * tent a b (P i) (S i)))
    rw [show (Q i - P i) * tent a b (P i) (S i) = 0 by simp [e]]
    refine squeeze_zero_norm (fun j => hle j) ?_
    have h0 := ((hQ.sub hP).abs).tendsto i
    simpa [e] using h0
  · have hp := e.1.ne'
    have hb := e.2.ne
    unfold bend tent
    refine hS.continuousAt.add ((hQ.sub hP).continuousAt.mul (continuousAt_const.max ?_))
    exact ((hS.sub continuous_const).continuousAt.div (hP.sub continuous_const).continuousAt
      (sub_ne_zero.2 hp)).min ((continuous_const.sub hS).continuousAt.div
        (continuous_const.sub hP).continuousAt (sub_ne_zero.2 hb.symm))

/-- The bend at the time `t`. -/
def homeo (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1, bend a b (T.p z.1) (T.place t z.1) z.2)
  invFun z := (z.1, bend a b (T.place t z.1) (T.p z.1) z.2)
  left_inv z := by
    rcases T.place_mem t z.1 with h | ⟨h₁, h₂⟩
    · simp [← h, bend_of_eq]
    · simp [bend_bend h₁ h₂]
  right_inv z := by
    rcases T.place_mem t z.1 with h | ⟨h₁, h₂⟩
    · simp [← h, bend_of_eq]
    · simp [bend_bend h₂ h₁]
  continuous_toFun := continuous_fst.prodMk (continuous_bend (T.continuous_p.comp continuous_fst)
    (T.continuous_place.comp (continuous_const.prodMk continuous_fst)) continuous_snd
    fun z => T.place_mem t z.1)
  continuous_invFun := continuous_fst.prodMk (continuous_bend
    (T.continuous_place.comp (continuous_const.prodMk continuous_fst))
    (T.continuous_p.comp continuous_fst) continuous_snd
    fun z => (T.place_mem t z.1).imp Eq.symm And.symm)

/-- The isotopy to the bend of the track. -/
def isotopy : PlaneIsotopy :=
  ⟨T.homeo, (continuous_fst.comp continuous_snd).prodMk (continuous_bend
      (T.continuous_p.comp (continuous_fst.comp continuous_snd))
      (T.continuous_place.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (continuous_snd.comp continuous_snd) fun z => T.place_mem z.1 z.2.1),
    fun z => by
      show (z.1, bend a b (T.p z.1) (T.place 0 z.1) z.2) = z
      simp [T.place_zero, bend_of_eq]⟩

theorem isotopy_one (z : ℝ × ℝ) :
    T.isotopy.toFun 1 z = (z.1, bend a b (T.p z.1) (T.q z.1) z.2) := by
  show (z.1, bend a b (T.p z.1) (T.place 1 z.1) z.2) = _
  rw [T.place_one]

/-- The moving point arrives. -/
theorem isotopy_one_p (x : ℝ) : T.isotopy.toFun 1 (x, T.p x) = (x, T.q x) := by
  rw [T.isotopy_one]
  rcases T.mem x with h | ⟨h, -⟩
  · simp [h, bend_of_eq]
  · show (x, bend a b (T.p x) (T.q x) (T.p x)) = _
    rw [bend, tent_of_le h h.1.le le_rfl, div_self (sub_pos.2 h.1).ne']
    simp

/-- Nothing moves on lines where the point rests, nor outside the interval. -/
theorem isotopy_one_fixed {z : ℝ × ℝ} (h : T.p z.1 = T.q z.1 ∨ z.2 ≤ a ∨ b ≤ z.2) :
    T.isotopy.toFun 1 z = z := by
  rw [T.isotopy_one]
  rcases h with h | h
  · simp [h, bend_of_eq]
  · rcases T.mem z.1 with e | ⟨e, -⟩
    · simp [e, bend_of_eq]
    · simp [bend, tent_outside e h]

end Track

/-- The left half plane stretched by the factor two at the end of the time. -/
def stretch (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1 + DrawnCurves.clampUnit t * min z.1 0, z.2)
  invFun z := (z.1 - DrawnCurves.clampUnit t / (1 + DrawnCurves.clampUnit t) * min z.1 0, z.2)
  left_inv z := by
    have h := DrawnCurves.clampUnit_mem t
    have h1 : 1 + DrawnCurves.clampUnit t ≠ 0 := by linarith
    rcases le_total z.1 0 with hz | hz
    · have : z.1 + DrawnCurves.clampUnit t * z.1 ≤ 0 := by nlinarith
      simp only [min_eq_left hz, min_eq_left this]
      refine Prod.ext ?_ rfl
      field_simp
      ring
    · simp [min_eq_right hz]
  right_inv z := by
    have h := DrawnCurves.clampUnit_mem t
    have h1 : 1 + DrawnCurves.clampUnit t ≠ 0 := by linarith
    rcases le_total z.1 0 with hz | hz
    · have e : z.1 - DrawnCurves.clampUnit t / (1 + DrawnCurves.clampUnit t) * z.1 =
          z.1 / (1 + DrawnCurves.clampUnit t) := by
        field_simp
        ring
      simp only [min_eq_left hz, e,
        min_eq_left (div_nonpos_of_nonpos_of_nonneg hz (by linarith : 0 ≤ 1 + DrawnCurves.clampUnit t))]
      refine Prod.ext ?_ rfl
      field_simp
    · simp [min_eq_right hz]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The isotopy to the stretch of the left half plane. -/
def stretchIsotopy : PlaneIsotopy :=
  ⟨stretch, by
    show Continuous fun p : ℝ × ℝ × ℝ =>
      (p.2.1 + DrawnCurves.clampUnit p.1 * min p.2.1 0, p.2.2)
    have := DrawnCurves.continuous_clampUnit
    fun_prop, fun z => by
      show (z.1 + DrawnCurves.clampUnit 0 * min z.1 0, z.2) = z
      simp [DrawnCurves.clampUnit_zero]⟩

theorem stretchIsotopy_one (z : ℝ × ℝ) :
    stretchIsotopy.toFun 1 z = (z.1 + min z.1 0, z.2) := by
  show (z.1 + DrawnCurves.clampUnit 1 * min z.1 0, z.2) = _
  simp [DrawnCurves.clampUnit_one]

/-- An isotopy seen with the two coordinates exchanged. -/
def swapIsotopy (ψ : PlaneIsotopy) : PlaneIsotopy :=
  ⟨fun t => ((Homeomorph.prodComm ℝ ℝ).trans (ψ.toFun t)).trans (Homeomorph.prodComm ℝ ℝ),
    continuous_swap.comp (ψ.2.1.comp (continuous_fst.prodMk (continuous_swap.comp continuous_snd))),
    fun z => by
      show Prod.swap (ψ.toFun 0 z.swap) = z
      rw [show ψ.toFun 0 z.swap = z.swap from ψ.2.2 _, Prod.swap_swap]⟩

theorem swapIsotopy_one (ψ : PlaneIsotopy) (z : ℝ × ℝ) :
    (swapIsotopy ψ).toFun 1 z = (ψ.toFun 1 z.swap).swap :=
  rfl

/-- One isotopy followed by another. -/
def transIsotopy (φ ψ : PlaneIsotopy) : PlaneIsotopy :=
  ⟨fun t => (φ.toFun t).trans (ψ.toFun t), ψ.2.1.comp (continuous_fst.prodMk φ.2.1), fun z => by
    show ψ.toFun 0 (φ.toFun 0 z) = z
    rw [show φ.toFun 0 z = z from φ.2.2 z]
    exact ψ.2.2 z⟩

theorem transIsotopy_one (φ ψ : PlaneIsotopy) (z : ℝ × ℝ) :
    (transIsotopy φ ψ).toFun 1 z = ψ.toFun 1 (φ.toFun 1 z) :=
  rfl

end FoamCat.PlaneBends

end
