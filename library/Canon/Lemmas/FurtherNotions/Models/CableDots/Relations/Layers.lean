/-
Layers in which one pair is born between parallels, as plane pictures.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Orientation
import Canon.Lemmas.FoamCategories.Kirby.PairPictures

/-!
# Layers of a birth

A layer of depth `1` consists of a path for each old parallel, which leaves its place near the
level `0` and reaches its new one near the level `1`, and of an arc, a function of `w` in
`[-1, 1]`, whose level is `|w|` near the ends.  It is a plane picture, and turned upside down it is
the layer of a death.

## Main definitions and results

* `FoamCat.KirbyColour.newParallel i j hj a`: the parallel after a birth.
* `FoamCat.KirbyColour.IsLayer m i j p l y`: the paths and the arc of a layer.
* `FoamCat.KirbyColour.layerCurve`, `FoamCat.KirbyColour.IsLayer.isPlanar`: the picture.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ}

/-- The number of an old parallel after a pair is born. -/
def newNumber (i : Fin n) (j : ℕ) (a : Parallel m) : ℕ :=
  if a.1 = i then skipPair j a.2 else a.2

/-- An old parallel after a pair is born. -/
def newParallel (i : Fin n) (j : ℕ) (a : Parallel m) : Parallel (addPair m i) :=
  ⟨a.1, ⟨newNumber i j a, skipPair_lt_addPair i j a⟩⟩

theorem parallelSign_newNumber (i : Fin n) (j : ℕ) (a : Parallel m) :
    parallelSign (newNumber i j a) = parallelSign a.2 := by
  unfold newNumber
  split_ifs <;> simp [parallelSign_skipPair]

/-- Old parallels of one component keep their order. -/
theorem newNumber_lt {i : Fin n} (j : ℕ) {a b : Parallel m} (hc : a.1 = b.1)
    (h : (a.2 : ℕ) < b.2) : newNumber i j a < newNumber i j b := by
  by_cases hk : b.1 = i
  · rw [newNumber, newNumber, if_pos (hc.trans hk), if_pos hk, skipPair, skipPair]
    split_ifs <;> omega
  · rwa [newNumber, newNumber, if_neg (fun e => hk (hc.symm.trans e)), if_neg hk]

/-- The new numbers are not those of the pair. -/
theorem newNumber_ne {i : Fin n} (j : ℕ) {a : Parallel m} (ha : a.1 = i) :
    newNumber i j a < j ∨ j + 1 < newNumber i j a := by
  rw [newNumber, if_pos ha, skipPair]
  split_ifs <;> omega

/-- Parallels with one component and one number are equal. -/
theorem parallel_ext {a b : Parallel m} (hc : a.1 = b.1) (h : (a.2 : ℕ) = b.2) : a = b :=
  Sigma.ext hc ((Fin.heq_ext_iff (congrArg m hc)).2 h)

/-- **The layer of a birth** at the places `j`, `j + 1` of the `i`-th component: the place `p a v`
of the parallel `a` at the level `v`, and the level `l w` and the place `y w` of the arc. -/
structure IsLayer (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (p : Parallel m → ℝ → ℝ)
    (l y : ℝ → ℝ) : Prop where
  le : j ≤ m i
  contDiff_path : ∀ a, ContDiff ℝ ∞ (p a)
  contDiff_level : ContDiff ℝ ∞ l
  contDiff_place : ContDiff ℝ ∞ y
  path_early : ∀ a, ∀ v ≤ (1 / 16 : ℝ), p a v = copyRadius a.2
  path_late : ∀ a, ∀ v ≥ (15 / 16 : ℝ), p a v = copyRadius (newNumber i j a)
  path_lt : ∀ a b : Parallel m, a.1 = b.1 → (a.2 : ℕ) < b.2 → ∀ v, p a v < p b v
  level_pos : ∀ w, 0 < l w
  level_lt : ∀ w, |w| < 1 → l w < 1
  level_eq : ∀ w, 15 / 16 ≤ |w| → l w = |w|
  place_left : ∀ w ≤ -(15 / 16 : ℝ), y w = copyRadius j
  place_right : ∀ w ≥ (15 / 16 : ℝ), y w = copyRadius (j + 1)
  place_mem : ∀ w, y w ∈ Icc (copyRadius j) (copyRadius (j + 1))
  deriv_level_nonneg : ∀ w, 0 ≤ w → 0 ≤ deriv l w
  deriv_level_nonpos : ∀ w ≤ (0 : ℝ), deriv l w ≤ 0
  deriv_place_nonneg : ∀ w, 0 ≤ deriv y w
  immersed : ∀ w, deriv l w ≠ 0 ∨ deriv y w ≠ 0
  injective : Injective fun w => (l w, y w)
  apart : ∀ a : Parallel m, a.1 = i → ∀ w, y w ≠ p a (l w)

/-- The component of a curve of a layer. -/
def layerComp (i : Fin n) : Option (Parallel m) → Fin n := fun α => α.elim i Sigma.fst

/-- The parameter of the arc between the parallels `j` and `j + 1`, in `[-1, 1]`. -/
def arcParam (j : ℕ) (u : ℝ) : ℝ := 2 * orient (j + 1) u - 1

/-- The curves of a layer: the paths, run with the directions of their parallels, and the arc. -/
def layerCurve (j : ℕ) (p : Parallel m → ℝ → ℝ) (l y : ℝ → ℝ) :
    Option (Parallel m) → ℝ → ℝ × ℝ
  | some a, u => (orient a.2 u, p a (orient a.2 u))
  | none, u => (l (arcParam j u), y (arcParam j u))

theorem hasDerivAt_arcParam (j : ℕ) (u : ℝ) :
    HasDerivAt (arcParam j) (2 * parallelSign (j + 1)) u :=
  ((hasDerivAt_orient (j + 1) u).const_mul 2).sub_const 1

theorem contDiff_arcParam (j : ℕ) : ContDiff ℝ ∞ (arcParam j) :=
  (contDiff_const.mul (contDiff_orient (j + 1))).sub contDiff_const

theorem abs_arcParam_le (j : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |arcParam j u| ≤ 1 := by
  obtain ⟨h, h'⟩ := orient_mem (j + 1) hu
  exact abs_le.2 ⟨by unfold arcParam; linarith, by unfold arcParam; linarith⟩

theorem abs_arcParam_lt (j : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : |arcParam j u| < 1 := by
  obtain ⟨h, h'⟩ := orient_mem_Ioo (j + 1) hu
  exact abs_lt.2 ⟨by unfold arcParam; linarith, by unfold arcParam; linarith⟩

theorem injective_arcParam (j : ℕ) : Injective (arcParam j) := fun u v h => by
  have h' : orient (j + 1) u = orient (j + 1) v := by unfold arcParam at h; linarith
  rw [← orient_orient (j + 1) u, h', orient_orient]

theorem arcParam_end (j : ℕ) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    arcParam j u = -1 ∨ arcParam j u = 1 :=
  (orient_end (j + 1) hu).imp (fun h => by norm_num [arcParam, h])
    (fun h => by norm_num [arcParam, h])

namespace IsLayer

variable {i : Fin n} {j : ℕ} {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ}
  (h : IsLayer m i j p l y)

include h

theorem level_le {w : ℝ} (hw : |w| ≤ 1) : l w ≤ 1 := by
  rcases hw.lt_or_eq with h' | h'
  · exact (h.level_lt w h').le
  · exact ((h.level_eq w (by rw [h']; norm_num)).trans h').le

theorem deriv_level_one : deriv l 1 = 1 := by
  have e : l =ᶠ[𝓝 1] id := by
    filter_upwards [Ioi_mem_nhds (show (15 / 16 : ℝ) < 1 by norm_num)] with w hw
    rw [h.level_eq w (le_of_lt hw |>.trans (le_abs_self w)), abs_of_nonneg]
    · rfl
    · linarith [mem_Ioi.1 hw]
  rw [e.deriv_eq]; simp

theorem deriv_level_neg_one : deriv l (-1) = -1 := by
  have e : l =ᶠ[𝓝 (-1)] fun w => -w := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < -(15 / 16) by norm_num)] with w hw
    rw [h.level_eq w (by rw [abs_of_nonpos] <;> linarith [mem_Iio.1 hw]), abs_of_nonpos]
    linarith [mem_Iio.1 hw]
  rw [e.deriv_eq]; simp

/-- The velocity of a path. -/
theorem deriv_some (a : Parallel m) (u : ℝ) : deriv (layerCurve j p l y (some a)) u =
    (parallelSign a.2, parallelSign a.2 * deriv (p a) (orient a.2 u)) :=
  ((hasDerivAt_orient a.2 u).prodMk
    ((((h.contDiff_path a).differentiable (by simp) _).hasDerivAt.comp u
      (hasDerivAt_orient a.2 u)).congr_deriv (mul_comm _ _))).deriv

/-- The velocity of the arc. -/
theorem deriv_none (u : ℝ) : deriv (layerCurve j p l y none) u =
    (2 * parallelSign (j + 1)) • (deriv l (arcParam j u), deriv y (arcParam j u)) :=
  (((h.contDiff_level.differentiable (by simp) _).hasDerivAt.prodMk
    (h.contDiff_place.differentiable (by simp) _).hasDerivAt).scomp u
      (hasDerivAt_arcParam j u)).deriv

/-- **The picture of a layer.** -/
theorem isPlanar : IsPlanar 1 m (addPair m i) (layerComp i) (layerCurve j p l y) := by
  have hsign : ∀ q : ℕ, 0 < parallelSign q * parallelSign q := fun q => by
    rw [parallelSign_mul_self]; exact one_pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun a => ?_, fun b => ?_⟩, ?_⟩
  · rintro (_ | a)
    · exact (h.contDiff_level.comp (contDiff_arcParam j)).prodMk
        (h.contDiff_place.comp (contDiff_arcParam j))
    · exact (contDiff_orient a.2).prodMk ((h.contDiff_path a).comp (contDiff_orient a.2))
  · rintro (_ | a) u hu
    · exact ⟨(h.level_pos _).le, h.level_le (abs_arcParam_le j hu)⟩
    · exact orient_mem a.2 hu
  · rintro (_ | a) u hu
    · exact ⟨h.level_pos _, h.level_lt _ (abs_arcParam_lt j hu)⟩
    · exact orient_mem_Ioo a.2 hu
  · rintro (_ | a) u hu e
    · rw [h.deriv_none, smul_eq_zero] at e
      rcases e with e | e
      · rcases parallelSign_eq_one_or (j + 1) with s | s <;> norm_num [s] at e
      · exact (h.immersed (arcParam j u)).elim (absurd (Prod.ext_iff.1 e).1)
          (absurd (Prod.ext_iff.1 e).2)
    · rw [h.deriv_some] at e
      rcases parallelSign_eq_one_or a.2 with s | s <;> norm_num [s, Prod.ext_iff] at e
  · rintro (_ | a) u hu
    · right
      have hi : addPair m i i = m i + 2 := by simp [addPair]
      have hle := h.le
      rcases arcParam_end j hu with e | e
      · refine ⟨⟨i, ⟨j, by omega⟩⟩, rfl, ?_, ?_⟩
        · simp only [layerCurve, e, h.level_eq (-1) (by norm_num), abs_neg, abs_one,
            h.place_left (-1) (by norm_num)]
        · rw [h.deriv_none, e, Prod.smul_fst, smul_eq_mul, h.deriv_level_neg_one,
            parallelSign_succ]
          linarith [hsign j, show parallelSign j * (2 * -parallelSign j * -1) =
            2 * (parallelSign j * parallelSign j) by ring]
      · refine ⟨⟨i, ⟨j + 1, by omega⟩⟩, rfl, ?_, ?_⟩
        · simp only [layerCurve, e, h.level_eq 1 (by norm_num), abs_one,
            h.place_right 1 (by norm_num)]
        · rw [h.deriv_none, e, Prod.smul_fst, smul_eq_mul, h.deriv_level_one]
          linarith [hsign (j + 1), show parallelSign (j + 1) * (2 * parallelSign (j + 1) * 1) =
            2 * (parallelSign (j + 1) * parallelSign (j + 1)) by ring]
    · rw [h.deriv_some]
      rcases orient_end a.2 hu with e | e
      · exact .inl ⟨a, rfl, by simp only [layerCurve, e, h.path_early a 0 (by norm_num)],
          hsign _⟩
      · refine .inr ⟨newParallel i j a, rfl,
          by simp only [layerCurve, newParallel, e, h.path_late a 1 (by norm_num)], ?_⟩
        simp only [newParallel, parallelSign_newNumber]
        exact hsign _
  · refine ⟨some a, orient a.2 0, orient_end _ (.inl rfl), rfl, ?_⟩
    simp only [layerCurve, orient_orient, h.path_early a 0 (by norm_num)]
  · rcases parallel_addPair_cases h.le b with ⟨hb, hl | hl⟩ | ⟨a, ha, hl⟩
    · refine ⟨none, orient (j + 1) 0, orient_end _ (.inl rfl), hb.symm, ?_⟩
      have e : arcParam j (orient (j + 1) 0) = -1 := by
        rw [arcParam, orient_orient]; norm_num
      simp only [layerCurve, e, h.level_eq (-1) (by norm_num), abs_neg, abs_one,
        h.place_left (-1) (by norm_num), hl]
    · refine ⟨none, orient (j + 1) 1, orient_end _ (.inr rfl), hb.symm, ?_⟩
      have e : arcParam j (orient (j + 1) 1) = 1 := by
        rw [arcParam, orient_orient]; norm_num
      simp only [layerCurve, e, h.level_eq 1 (by norm_num), abs_one,
        h.place_right 1 (by norm_num), hl]
    · refine ⟨some a, orient a.2 1, orient_end _ (.inr rfl), ha, ?_⟩
      simp only [layerCurve, orient_orient, h.path_late a 1 (by norm_num), ← hl, newNumber]
  · rintro (_ | a) (_ | b) u hu v hv hc e <;>
      simp only [layerCurve, Prod.mk.injEq] at e <;> simp only [layerComp, Option.elim] at hc
    · exact ⟨rfl, injective_arcParam j (h.injective (Prod.ext e.1 e.2))⟩
    · exact absurd (e.2.trans (by rw [e.1])) (h.apart b hc.symm (arcParam j u))
    · exact absurd (e.2.symm.trans (by rw [← e.1])) (h.apart a hc (arcParam j v))
    · have hab : a = b := by
        rcases lt_trichotomy (a.2 : ℕ) b.2 with h' | h' | h'
        · exact absurd (e.2.trans (by rw [e.1])) (h.path_lt a b hc h' (orient a.2 u)).ne
        · exact parallel_ext hc h'
        · exact absurd (e.2.symm.trans (by rw [e.1])) (h.path_lt b a hc.symm h' (orient b.2 v)).ne
      subst hab
      exact ⟨rfl, by rw [← orient_orient a.2 u, e.1, orient_orient]⟩

/-- The picture of a death: the layer upside down. -/
theorem isPlanar_flip : IsPlanar 1 (addPair m i) m (layerComp i)
    fun α => flipCurve 1 (layerCurve j p l y α) :=
  h.isPlanar.flip

end IsLayer

end FoamCat.KirbyColour

end
