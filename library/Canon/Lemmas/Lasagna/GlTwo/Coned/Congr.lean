/-
Coned surfaces with the same points and co-orientation at two parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Surface
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Congr

/-!
# Coned surfaces that are one surface

Two coned surfaces with the same cone points, the same points and one co-orientation over a
parameter of each may differ in the radius of their balls, in their slopes and in their equations.
Below both caps a point of the surface is in the ball of one at a cone point exactly when it is in
that of the other, so their capped systems agree there, and they have one value.

## Main results

* `ConedSurface.away_lt_of_away_lt`: the balls cut out the same points below the caps.
* `ConedSurface.agreeAt_toCapped`: the capped systems agree at the two parameters.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.ConedSurface

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} {X : ConedSurface P ι} {Y : ConedSurface P' ι} {p : P} {p' : P'}

/-- A point of the surface below a cap that is in the ball of one coned surface is in that of
another with the same points over its parameter. -/
theorem away_lt_of_away_lt (hc : ∀ i, X.centre i p = Y.centre i p')
    (hS : ∀ z, timePoint p z ∈ X.carrier ↔ timePoint p' z ∈ Y.carrier) {z : R3 × ℝ}
    (hz : timePoint p z ∈ X.carrier) {i : ι} (ht : z.2 < (Y.centre i p').2 + Y.capOf p')
    (hd : dist z (X.centre i p) < X.eta p) : dist z (Y.centre i p') < Y.eta p' := by
  rw [← hc]
  by_contra! hle
  have he' := Y.eta_pos' p'
  set d := dist z (X.centre i p)
  have hd0 : 0 < d := he'.trans_le hle
  set s := Y.eta p' / (2 * d)
  have hs : 0 < s := div_pos he' (by linarith)
  have hsd : s * d = Y.eta p' / 2 := by
    simp only [s]
    field_simp
  have hw := X.scale' p i z hz hd s hs (by linarith)
  have hw' : dist (X.centre i p + s • (z - X.centre i p)) (X.centre i p) = s * d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
  have hab := Y.above' p' i (X.centre i p + s • (z - X.centre i p)) ((hS _).1 hw)
    (by rw [← hc, hw']; linarith)
  rw [← hc, hw'] at hab
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, add_sub_cancel_left] at hab
  have h1 : Y.tilt p' * d ≤ z.2 - (X.centre i p).2 := le_of_mul_le_mul_left (by linarith) hs
  have h2 : z.2 - (X.centre i p).2 < Y.capOf p' := by rw [hc]; exact sub_lt_iff_lt_add'.2 ht
  nlinarith [(Y.capOf_le p').2, Y.tilt_pos' p', Y.capOf_pos p']

variable [Finite ι] [DecidableEq ι]

/-- **Coned surfaces with the same points and co-orientation over two parameters have capped
systems that agree there.** -/
theorem agreeAt_toCapped (hc : ∀ i, X.centre i p = Y.centre i p')
    (hS : ∀ z, timePoint p z ∈ X.carrier ↔ timePoint p' z ∈ Y.carrier)
    (hcomp : ∀ U g U' g', X.IsEquation U g → Y.IsEquation U' g' → ∀ z, timePoint p z ∈ X.carrier →
      timePoint p z ∈ U → timePoint p' z ∈ U' → ∀ v w : R3 × ℝ,
        fderiv ℝ g (timePoint p z) ((0, v.2), v.1) = (1, 0) →
        fderiv ℝ g (timePoint p z) ((0, w.2), w.1) = (0, 1) →
          0 < pairDet (fderiv ℝ g' (timePoint p' z) ((0, v.2), v.1))
            (fderiv ℝ g' (timePoint p' z) ((0, w.2), w.1))) :
    X.toCapped.AgreeAt Y.toCapped p p' := by
  have hd : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ t, deriv (fun t => (p, g t)) t = (0, deriv g t) :=
    fun hg t => ((hasDerivAt_const t p).prodMk (hg.differentiable (by simp) t).hasDerivAt).deriv
  have hd' : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ t, deriv (fun t => (p', g t)) t = (0, deriv g t) :=
    fun hg t => ((hasDerivAt_const t p').prodMk (hg.differentiable (by simp) t).hasDerivAt).deriv
  have back : ∀ {z : R3 × ℝ}, timePoint p z ∈ X.carrier → ∀ {i : ι},
      z.2 < (X.centre i p).2 + X.capOf p → dist z (Y.centre i p') < Y.eta p' →
        dist z (X.centre i p) < X.eta p := fun hz _ ht h =>
    away_lt_of_away_lt (fun j => (hc j).symm) (fun w => (hS w).symm) ((hS _).1 hz) ht h
  refine ⟨fun i => congrArg Prod.snd (hc i), fun i => congrArg Prod.fst (hc i),
    fun J f hf hX hY => ⟨fun z => ⟨fun h => ⟨(hS (z.1, f z.2)).2 h.1, fun i hi => ?_⟩,
      fun h => ⟨(hS (z.1, f z.2)).1 h.1, fun i hi => ?_⟩⟩, ?_⟩,
    fun i f hf hX hY => ⟨fun z => ⟨fun h => ⟨(hS (z.1, f z.2)).2 h.1, ?_⟩,
      fun h => ⟨(hS (z.1, f z.2)).1 h.1, ?_⟩⟩, ?_⟩⟩
  · exact not_lt.1 fun hlt => not_le.2
      (away_lt_of_away_lt hc hS (z := (z.1, f z.2)) ((hS _).2 h.1) ((hY z.2).1 i hi) hlt) (h.2 i hi)
  · exact not_lt.1 fun hlt => not_le.2 (back (z := (z.1, f z.2)) h.1 ((hX z.2).1 i hi) hlt) (h.2 i hi)
  · intro z hz V k V' k' hk hk' hU hU' a b ha hb
    rw [LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk hU] at ha hb
    rw [LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk' hU',
      LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk' hU']
    obtain ⟨U, hg, rfl⟩ := hk
    obtain ⟨U', hg', rfl⟩ := hk'
    simp only [hd hf, hd' hf, Prod.smul_mk, smul_zero, smul_eq_mul] at ha hb ⊢
    exact hcomp U k U' k' hg hg' (z.1, f z.2) hz.1 hU.1.1 hU'.1.1
      (a.1, a.2 * deriv f z.2) (b.1, b.2 * deriv f z.2) ha hb
  · exact back (z := (z.1, f z.2)) ((hS _).2 h.1) (hX z.2).2 h.2
  · exact away_lt_of_away_lt hc hS (z := (z.1, f z.2)) h.1 (hY z.2).2 h.2
  · intro z hz V k V' k' hk hk' hU hU' a b ha hb
    rw [LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk hU] at ha hb
    rw [LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk' hU',
      LevelFamily.fderiv_comp_pathPoint (contDiff_const.prodMk hf) hk' hU']
    obtain ⟨U, hg, rfl⟩ := hk
    obtain ⟨U', hg', rfl⟩ := hk'
    simp only [hd hf, hd' hf, Prod.smul_mk, smul_zero, smul_eq_mul] at ha hb ⊢
    exact hcomp U k U' k' hg hg' (z.1, f z.2) hz.1 hU.1.1 hU'.1.1
      (a.1, a.2 * deriv f z.2) (b.1, b.2 * deriv f z.2) ha hb

end Lasagna.GlTwo.ConedSurface

end
