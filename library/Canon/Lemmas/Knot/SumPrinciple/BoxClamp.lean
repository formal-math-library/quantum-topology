/-
Smooth embeddings of three-space into a box, coordinate by coordinate.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Analysis.CoordinateUpdate

/-!
# Embeddings of three-space into a box

A chart of `ℝ³` that is only defined on a box becomes a chart defined on all of `ℝ³` after
composition with a map of `ℝ³` into the box that is the identity on a smaller box and increasing
in each coordinate.  This file constructs such maps from smooth clamps of the line
(`SmoothReparam.exists_clamp`).

## Main results

* `Knot.exists_coordwise_embedding`: three smooth functions `s 0`, `s 1`, `s 2` of one variable
  with positive derivative and a smooth function `w` give a smooth injective map
  `(x, y, z) ↦ (s 0 x, s 1 y, s 2 z + w x)` of `ℝ³` with positive Jacobian determinant.
* `Knot.exists_boxClamp`: a smooth injective map of `ℝ³` into the open box `|xᵢ| < bᵢ` with
  positive Jacobian determinant that does not move the points of the box `|xᵢ| ≤ aᵢ` and
  preserves the sign of every coordinate.
-/

open scoped ContDiff

namespace Knot

/-- Three smooth functions `s 0`, `s 1`, `s 2` of one real variable with positive derivative and
a smooth function `w` give the map `(x, y, z) ↦ (s 0 x, s 1 y, s 2 z + w x)` of `ℝ³`, which is
smooth and injective with positive Jacobian determinant. -/
theorem exists_coordwise_embedding (s : Fin 3 → ℝ → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (s i))
    (hd : ∀ i u, 0 < deriv (s i) u) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Φ ∧
      Function.Injective Φ ∧ (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
      ∀ x, Φ x = !₂[s 0 (x 0), s 1 (x 1), s 2 (x 2) + w (x 0)] := by
  have hmono : ∀ i, Function.Injective (s i) := fun i =>
    (strictMono_of_deriv_pos (hd i)).injective
  have hsd : ∀ i u, DifferentiableAt ℝ (s i) u := fun i u =>
    (hs i).differentiable (by simp) u
  -- the three steps: each changes one coordinate
  set c₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => w (q 0) with hc₂
  set c₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ => 0 with hc₀
  have hc₂i : ∀ (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      c₂ (q + t • EuclideanSpace.single 2 (1 : ℝ)) = c₂ q := by
    intro q t
    simp [hc₂]
  have hc₀i : ∀ (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      c₀ (q + t • EuclideanSpace.single i (1 : ℝ)) = c₀ q := fun _ _ _ => rfl
  have hc₂s : ContDiff ℝ ∞ c₂ := by
    rw [hc₂]
    exact hw.comp (by fun_prop)
  have hc₀s : ContDiff ℝ ∞ c₀ := contDiff_const
  set U₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map 2 fun q => s 2 (q 2) + c₂ q with hU₂
  set U₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map 1 fun q => s 1 (q 1) + c₀ q with hU₁
  set U₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map 0 fun q => s 0 (q 0) + c₀ q with hU₀
  have hU₂s : ContDiff ℝ ∞ U₂ :=
    CoordinateUpdate.contDiff_map 2 (((hs 2).comp (by fun_prop)).add hc₂s)
  have hU₁s : ContDiff ℝ ∞ U₁ :=
    CoordinateUpdate.contDiff_map 1 (((hs 1).comp (by fun_prop)).add hc₀s)
  have hU₀s : ContDiff ℝ ∞ U₀ :=
    CoordinateUpdate.contDiff_map 0 (((hs 0).comp (by fun_prop)).add hc₀s)
  have hU₂i : Function.Injective U₂ := CoordinateUpdate.map_add_injective 2 (hmono 2) hc₂i
  have hU₁i : Function.Injective U₁ := CoordinateUpdate.map_add_injective 1 (hmono 1) (hc₀i 1)
  have hU₀i : Function.Injective U₀ := CoordinateUpdate.map_add_injective 0 (hmono 0) (hc₀i 0)
  have hU₂d : ∀ x, (fderiv ℝ U₂ x).det = deriv (s 2) (x 2) := fun x =>
    CoordinateUpdate.det_fderiv_map_add 2 (hsd 2 _) (hc₂s.differentiable (by simp) x) hc₂i
  have hU₁d : ∀ x, (fderiv ℝ U₁ x).det = deriv (s 1) (x 1) := fun x =>
    CoordinateUpdate.det_fderiv_map_add 1 (hsd 1 _) (hc₀s.differentiable (by simp) x) (hc₀i 1)
  have hU₀d : ∀ x, (fderiv ℝ U₀ x).det = deriv (s 0) (x 0) := fun x =>
    CoordinateUpdate.det_fderiv_map_add 0 (hsd 0 _) (hc₀s.differentiable (by simp) x) (hc₀i 0)
  have hdiff : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun hf x =>
    hf.differentiable (by simp) x
  refine ⟨U₀ ∘ U₁ ∘ U₂, hU₀s.comp (hU₁s.comp hU₂s), hU₀i.comp (hU₁i.comp hU₂i), fun x => ?_,
    fun x => ?_⟩
  · rw [CoordinateUpdate.det_fderiv_comp (hdiff hU₀s _) (hdiff (hU₁s.comp hU₂s) x),
      CoordinateUpdate.det_fderiv_comp (hdiff hU₁s _) (hdiff hU₂s x), hU₀d, hU₁d, hU₂d]
    exact mul_pos (hd 0 _) (mul_pos (hd 1 _) (hd 2 _))
  · ext i
    fin_cases i
    · simp [hU₀, hU₁, hU₂, hc₀, CoordinateUpdate.map_apply_of_ne]
    · simp [hU₀, hU₁, hU₂, hc₀, CoordinateUpdate.map_apply_of_ne]
    · simp [hU₀, hU₁, hU₂, hc₀, hc₂, CoordinateUpdate.map_apply_of_ne]

/-- **Box clamp.** For `0 < a i < b i` there is a smooth injective map of `ℝ³` into the open box
`|x i| < b i`, with positive Jacobian determinant, which acts on each coordinate separately,
keeps every coordinate `x i` with `|x i| ≤ a i` (so it does not move the points of the smaller
box) and preserves the sign of every coordinate. -/
theorem exists_boxClamp {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Φ ∧
      Function.Injective Φ ∧ (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ (∀ x i, |Φ x i| < b i) ∧
      (∀ x i, |x i| ≤ a i → Φ x i = x i) ∧ (∀ x i, Φ x i = 0 ↔ x i = 0) ∧
      ∀ x i, 0 < Φ x i ↔ 0 < x i := by
  choose s hs hd hid hb using fun i => SmoothReparam.exists_clamp (ha i) (hab i)
  obtain ⟨Φ, hΦs, hΦi, hΦd, hΦ⟩ :=
    exists_coordwise_embedding s hs hd (w := fun _ => 0) contDiff_const
  have hcoord : ∀ x i, Φ x i = s i (x i) := by
    intro x i
    rw [hΦ]
    fin_cases i <;> simp
  have hmono : ∀ i, StrictMono (s i) := fun i => strictMono_of_deriv_pos (hd i)
  have h0 : ∀ i, s i 0 = 0 := fun i => hid i 0 (by simpa using (ha i).le)
  refine ⟨Φ, hΦs, hΦi, hΦd, fun x i => ?_, fun x i hx => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [hcoord]
    exact hb i _
  · rw [hcoord]
    exact hid i _ hx
  · rw [hcoord]
    constructor
    · intro h
      exact (hmono i).injective (h.trans (h0 i).symm)
    · intro h
      rw [h, h0]
  · rw [hcoord]
    have h := (hmono i).lt_iff_lt (a := 0) (b := x i)
    rwa [h0 i] at h

end Knot
