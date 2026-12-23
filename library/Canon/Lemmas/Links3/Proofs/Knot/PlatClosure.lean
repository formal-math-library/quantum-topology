import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel
import Canon.Published3.Knot.DiffeomorphismPlat

/-!
# Plats of plane diffeomorphisms

The proofs about two-bridge links make a plat of a diffeomorphism `f` of the plane that permutes the
four points `(± 1, ± 1)`: two caps above the plane, which are vertical near the plane, and their
mirror images, moved by `f`, below it. In the official plat closure the four points are in a row and
the caps are half circles.

## Main definitions

* `Published3.Links.PlatClosure.row`: the diffeomorphism of the plane that puts the points in a row.

## Main results

* `Published3.Links.PlatClosure.ambientIsotopic_platSet`: the plats are ambient isotopic.
* `Published3.Links.PlatClosure.row_endPoints`: the points in a row are the official pegs.
-/

open Canon.PlatModel Real Knot
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.PlatClosure

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A smooth function that rises from `-1` at `-1` to `1` at `1`, and is constant outside. -/
def bend (u : ℝ) : ℝ := 2 * smoothTransition ((u + 1) / 2) - 1

theorem bend_of_le {u : ℝ} (h : u ≤ -1) : bend u = -1 := by
  rw [bend, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem bend_of_ge {u : ℝ} (h : 1 ≤ u) : bend u = 1 := by
  rw [bend, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const

/-- A diffeomorphism of the plane that puts the four points `(± 1, ± 1)` in a row: it takes the
segment of length two about `(0, -1)` to that from `0` to `1`, and the segment about `(0, 1)` to
that from `2` to `3`. -/
def row : (ℝ × ℝ) ≃ₘ[ℝ] ℂ where
  toFun p := ⟨(p.1 + 2 * p.2 + 3) / 2, p.2 - bend (p.1 + 2 * p.2)⟩
  invFun z := (2 * z.re - 3 - 2 * (z.im + bend (2 * z.re - 3)), z.im + bend (2 * z.re - 3))
  left_inv p := by
    have h : 2 * ((p.1 + 2 * p.2 + 3) / 2) - 3 = p.1 + 2 * p.2 := by ring
    simp [h]
  right_inv z := by
    refine Complex.ext ?_ ?_ <;> simp
  contMDiff_toFun := by
    have h := contDiff_bend
    have h' : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((p.1 + 2 * p.2 + 3) / 2, p.2 - bend (p.1 + 2 * p.2)) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.contDiff.comp h').contMDiff
  contMDiff_invFun := by
    have h := contDiff_bend
    have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    have h' : ContDiff ℝ ∞ fun z : ℂ =>
      (2 * z.re - 3 - 2 * (z.im + bend (2 * z.re - 3)), z.im + bend (2 * z.re - 3)) := by fun_prop
    exact h'.contMDiff

theorem row_apply (p : ℝ × ℝ) :
    row p = ⟨(p.1 + 2 * p.2 + 3) / 2, p.2 - bend (p.1 + 2 * p.2)⟩ := rfl

/-- The four points become the pegs `0`, `1`, `2` and `3`. -/
theorem row_endPoints :
    row (-1, -1) = 0 ∧ row (1, -1) = 1 ∧ row (-1, 1) = 2 ∧ row (1, 1) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [row_apply, Complex.ext_iff, bend_of_le, bend_of_ge]

/-- Space as a product of a plane and a line. -/
def levels : (ℝ × ℝ) × ℝ ≃ₜ E where
  toFun m := !₂[m.1.1, m.1.2, m.2]
  invFun q := ((q 0, q 1), q 2)
  left_inv _ := rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem levels_apply (m : (ℝ × ℝ) × ℝ) : levels m = !₂[m.1.1, m.1.2, m.2] := rfl

/-- Maps that are inverse to each other at each time form an ambient isotopy. -/
theorem ambientIsotopic_of_maps {A B : Set E} (F G : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hF : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) => F p.1 p.2)
    (hG : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) => G p.1 p.2)
    (h₁ : ∀ t : unitInterval, ∀ m, G t (F t m) = m) (h₂ : ∀ t : unitInterval, ∀ m, F t (G t m) = m)
    (h₀ : ∀ m, F 0 m = m) (h : ∀ m, levels (F 1 m) ∈ B ↔ levels m ∈ A) :
    AmbientIsotopic A B := by
  rw [← Set.image_preimage_eq A levels.surjective, ← Set.image_preimage_eq B levels.surjective]
  refine AmbientIsotopic.image ⟨fun t => ⟨⟨F t, G t, h₁ t, h₂ t⟩,
    hF.comp (Continuous.prodMk_right t), hG.comp (Continuous.prodMk_right t)⟩, hF,
    Homeomorph.ext h₀, ?_⟩ levels
  ext m
  refine ⟨?_, fun hm => ⟨G 1 m, (h _).1 ?_, h₂ 1 m⟩⟩
  · rintro ⟨m, hm, rfl⟩
    exact (h m).2 hm
  · rwa [show F 1 (G 1 m) = m from h₂ 1 m]

/-- The points at the height `z` of the unit circles in the planes `y = ± 1`. -/
def cup (z : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + z ^ 2 = 1 ∧ p.2 ^ 2 = 1}

/-- The plat of `f` whose caps are half circles over the points `(± 1, ± 1)`. -/
def roundPlat (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : Set E :=
  {q | 0 ≤ q 2 ∧ (q 0, q 1) ∈ cup (q 2) ∨ q 2 ≤ 0 ∧ f.symm (q 0, q 1) ∈ cup (q 2)}

/-- The compression of the plane that takes the straightened circles at the height `s` to the round
ones. -/
def press (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((verticalStretch s)⁻¹ * p.1, p.2)

theorem mem_platSet {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {m : (ℝ × ℝ) × ℝ} :
    levels m ∈ platSet f ↔ 0 ≤ m.2 ∧ press m.2 m.1 ∈ cup m.2 ∨
      m.2 ≤ 0 ∧ press m.2 (f.symm m.1) ∈ cup m.2 := by
  obtain ⟨q, rfl⟩ := levels.symm.surjective m
  rw [levels.apply_symm_apply, show levels.symm q = ((q 0, q 1), q 2) from rfl]
  refine or_congr ⟨?_, fun h => ?_⟩ ⟨?_, fun h => ?_⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    refine ⟨h, ?_⟩
    simpa [press, cup, cups, straighten_apply, (verticalStretch_pos _).ne'] using ha
  · exact ⟨straighten.symm q, ⟨h.2, h.1⟩, straighten.apply_symm_apply q⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    refine ⟨h, ?_⟩
    simpa [press, cup, cups, lowerMap_apply, planeLift_apply, straighten_apply,
      (verticalStretch_pos _).ne'] using ha
  · exact ⟨(lowerMap f).symm q, ⟨h.2, h.1⟩, (lowerMap f).apply_symm_apply q⟩

theorem mem_roundPlat {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {m : (ℝ × ℝ) × ℝ} :
    levels m ∈ roundPlat f ↔ 0 ≤ m.2 ∧ m.1 ∈ cup m.2 ∨ m.2 ≤ 0 ∧ f.symm m.1 ∈ cup m.2 :=
  Iff.rfl

theorem ambientIsotopic_roundPlat (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) :
    AmbientIsotopic (platSet f) (roundPlat f) := by
  have h0 : verticalStretch 0 = 1 := by simp [verticalStretch, heightCutoff]
  have hs : Continuous verticalStretch := contDiff_verticalStretch.continuous
  have hp : Continuous fun p : ℝ × ℝ × ℝ => press p.1 p.2 :=
    (((hs.inv₀ fun s => (verticalStretch_pos s).ne').comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hf := f.continuous
  have hf' := f.symm.continuous
  refine ambientIsotopic_of_maps
    (fun t m => (press (t * max m.2 0) (f (press (t * min m.2 0) (f.symm m.1))), m.2))
    (fun t m => (f ((verticalStretch (t * min m.2 0) * (f.symm
      (verticalStretch (t * max m.2 0) * m.1.1, m.1.2)).1),
      (f.symm (verticalStretch (t * max m.2 0) * m.1.1, m.1.2)).2), m.2)) ?_ ?_ ?_ ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro t m
    simp [press, (verticalStretch_pos _).ne']
  · intro t m
    simp [press, (verticalStretch_pos _).ne']
  · intro m
    simp [press, h0]
  · intro m
    rw [mem_platSet, mem_roundPlat]
    obtain h | h | h := lt_trichotomy m.2 0
    · simp [h.not_ge, h.le, press, h0]
    · simp [h, press, h0]
    · simp [h.not_ge, h.le, press, h0]

/-- The diffeomorphism `row` takes the upper half circles, made half as big, to the caps over the
pegs. -/
theorem exists_mem_cap {p : ℝ × ℝ} {z : ℝ} :
    (∃ i < 2, (row p, z / 2) ∈ cap i) ↔ 0 ≤ z ∧ p ∈ cup z := by
  constructor
  · rintro ⟨i, hi, h₁, h₂, h₃⟩
    replace h₂ : 0 ≤ z / 2 := h₂
    refine ⟨by linarith, ?_⟩
    simp only [row_apply] at h₁ h₃
    interval_cases i
    · have h : p.1 + 2 * p.2 ≤ -1 := by
        nlinarith [sq_nonneg (p.1 + 2 * p.2 + 1), sq_nonneg z]
      rw [bend_of_le h] at h₁
      have h' : p.2 = -1 := by linarith
      rw [h'] at h₃
      exact ⟨by norm_num at h₃; linarith, by rw [h']; norm_num⟩
    · have h : 1 ≤ p.1 + 2 * p.2 := by
        norm_num at h₃
        nlinarith [sq_nonneg (p.1 + 2 * p.2 - 1), sq_nonneg z]
      rw [bend_of_ge h] at h₁
      have h' : p.2 = 1 := by linarith
      rw [h'] at h₃
      exact ⟨by norm_num at h₃; linarith, by rw [h']; norm_num⟩
  · rintro ⟨hz, h₁, h₂⟩
    have h₃ : p.1 ≤ 1 := by nlinarith [sq_nonneg z]
    have h₄ : -1 ≤ p.1 := by nlinarith [sq_nonneg z]
    obtain h | h : p.2 = 1 ∨ p.2 = -1 := by simpa using h₂
    · refine ⟨1, one_lt_two, ?_, div_nonneg hz zero_le_two, ?_⟩
      · simp [row_apply, h, bend_of_ge (show 1 ≤ p.1 + 2 by linarith)]
      · simp only [row_apply, h]
        norm_num
        linarith
    · refine ⟨0, two_pos, ?_, div_nonneg hz zero_le_two, ?_⟩
      · simp [row_apply, h, bend_of_le (show p.1 + -2 ≤ -1 by linarith)]
      · simp only [row_apply, h]
        norm_num
        linarith

theorem mem_platClosure {n : ℕ} {φ : ℂ ≃ₘ[ℝ] ℂ} {w : ℂ} {h : ℝ} :
    !₂[w.re, w.im, h] ∈ platClosure n φ ↔
      (∃ i < n, (w, h) ∈ cap i) ∨ ∃ i < n, (φ.symm w, -h) ∈ cap i := by
  have h₀ {v : ℂ} {k : ℝ} (e : !₂[w.re, w.im, h] = !₂[v.re, v.im, k]) : w = v ∧ h = k :=
    ⟨Complex.ext (congrArg (fun x : E => x 0) e) (congrArg (fun x : E => x 1) e),
      congrArg (fun x : E => x 2) e⟩
  constructor
  · rintro ⟨i, hi, p, hp, e | e⟩ <;> obtain ⟨rfl, rfl⟩ := h₀ e
    · exact .inl ⟨i, hi, hp⟩
    · exact .inr ⟨i, hi, by simpa using hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
    · exact ⟨i, hi, _, hp, .inl rfl⟩
    · exact ⟨i, hi, _, hp, .inr (by simp)⟩

/-- **The plat of the proofs is the official plat closure** of the diffeomorphism that `f` becomes
when the four points are put in a row. -/
theorem ambientIsotopic_platSet (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) :
    AmbientIsotopic (platSet f) (platClosure 2 ((row.symm.trans f).trans row)) := by
  refine (ambientIsotopic_roundPlat f).trans ?_
  have hb := contDiff_bend.continuous
  have hc (t : unitInterval) : 1 - (t : ℝ) / 2 ≠ 0 := by linarith [t.2.2]
  refine ambientIsotopic_of_maps
    (fun t m => (((1 - t / 2) * (m.1.1 + 2 * t * m.1.2) + 3 * t / 2,
      m.1.2 - t * bend (m.1.1 + 2 * t * m.1.2)), (1 - t / 2) * m.2))
    (fun t m => (((m.1.1 - 3 * t / 2) / (1 - t / 2) -
        2 * t * (m.1.2 + t * bend ((m.1.1 - 3 * t / 2) / (1 - t / 2))),
      m.1.2 + t * bend ((m.1.1 - 3 * t / 2) / (1 - t / 2))), m.2 / (1 - t / 2))) ?_ ?_ ?_ ?_ ?_ ?_
  · fun_prop
  · have h : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      (p.2.1.1 - 3 * p.1 / 2) / (1 - (p.1 : ℝ) / 2) := by
      fun_prop (disch := exact fun p => hc p.1)
    fun_prop (disch := exact fun p => hc p.1)
  · intro t m
    simp [hc]
  · intro t m
    simp [hc, mul_div_cancel₀]
  · intro m
    simp
  · intro m
    have h : (((1 - 1 / 2) * (m.1.1 + 2 * 1 * m.1.2) + 3 * 1 / 2,
        m.1.2 - 1 * bend (m.1.1 + 2 * 1 * m.1.2)), (1 - 1 / 2) * m.2) =
        (((row m.1).re, (row m.1).im), m.2 / 2) := by
      simp only [row_apply, Prod.mk.injEq]
      refine ⟨⟨by ring, by simp⟩, by ring⟩
    have h' : (((row.symm.trans f).trans row).symm (row m.1), -(m.2 / 2)) =
        (row (f.symm m.1), -m.2 / 2) :=
      Prod.ext (congrArg (row ∘ f.symm) (row.symm_apply_apply m.1)) (neg_div _ _).symm
    rw [mem_roundPlat, h, levels_apply, mem_platClosure, exists_mem_cap, h', exists_mem_cap]
    simp [cup]

end Published3.Links.PlatClosure
