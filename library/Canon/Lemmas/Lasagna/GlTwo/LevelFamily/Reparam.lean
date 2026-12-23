/-
Changes of time of paths, and changes of parametrisation of their end links.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap

/-!
# Changes of time

A path run in another monotone time, at rest with it near the ends, is homotopic to it through
transversal paths.  In particular a rest before or after a path can be removed, so changes of
parametrisation of the end links are absorbed by the map of the path.

## Main results

* `LevelFamily.exists_timeHomotopy`: changes of time are homotopies.
* `Lasagna.GlTwo.SpaceTheory.pathMap_comp_time`: changes of time keep the map.
* `Lasagna.GlTwo.SpaceTheory.pathMap_comp_relabel`, `.relabel_comp_pathMap`: the absorption.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The time that rests during the first half and is `2 t - 1` after `1/2 + e`. -/
def lateTime (e t : ℝ) : ℝ := (2 * t - 1) * Knot.smoothStep (1 / 2 + e / 2) (1 / 2 + e) t

theorem contDiff_lateTime (e : ℝ) : ContDiff ℝ ∞ (lateTime e) :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).mul (Knot.contDiff_smoothStep _ _)

theorem lateTime_of_le {e t : ℝ} (he : 0 < e) (ht : t ≤ 1 / 2 + e / 2) : lateTime e t = 0 := by
  rw [lateTime, Knot.smoothStep_of_le (by linarith) ht, mul_zero]

theorem lateTime_of_ge {e t : ℝ} (he : 0 < e) (ht : 1 / 2 + e ≤ t) :
    lateTime e t = 2 * t - 1 := by
  rw [lateTime, Knot.smoothStep_of_ge (by linarith) ht, mul_one]

theorem lateTime_lt {e t : ℝ} (he : 0 < e) (ht : t < 1 / 2 + e) : lateTime e t < 2 * e := by
  rcases le_or_gt t (1 / 2 + e / 2) with h | h
  · rw [lateTime_of_le he h]; positivity
  · calc lateTime e t ≤ (2 * t - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Knot.smoothStep_le_one _ _ _) (by linarith)
      _ < 2 * e := by linarith

theorem deriv_lateTime_nonneg {e : ℝ} (he : 0 < e) (t : ℝ) : 0 ≤ deriv (lateTime e) t := by
  rcases lt_or_ge t (1 / 2 + e / 2) with h | h
  · have hev : lateTime e =ᶠ[nhds t] fun _ => (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds h) fun s hs => lateTime_of_le he (le_of_lt hs)
    simp [hev.deriv_eq]
  · have hl : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
    have hs := ((Knot.contDiff_smoothStep (1 / 2 + e / 2) (1 / 2 + e)).differentiable
      (by simp) t).hasDerivAt
    have h2 : HasDerivAt (lateTime e) _ t := hl.fun_mul hs
    rw [h2.deriv]
    exact add_nonneg (mul_nonneg two_pos.le (Knot.smoothStep_nonneg _ _ _))
      (mul_nonneg (by linarith) (Knot.monotone_smoothStep (by linarith)).deriv_nonneg)

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}

/-- A transversal path run at non-zero speed is transversal there. -/
theorem surjective_comp_time (hγ : W.IsTransversal γ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {z : R3 × ℝ}
    (hz : pathPoint (γ ∘ τ) z ∈ U ∩ W.carrier) (hd : deriv τ z.2 ≠ 0) :
    Function.Surjective (fderiv ℝ (g ∘ pathPoint (γ ∘ τ)) z) := by
  intro y
  obtain ⟨v, hv⟩ := hγ.2.2.2 U g hg (z.1, τ z.2) hz y
  refine ⟨(v.1, v.2 / deriv τ z.2), ?_⟩
  rw [fderiv_comp_pathPoint (hγ.1.comp hτ) hg hz.1,
    ((hγ.1.differentiable (by simp) (τ z.2)).hasDerivAt.scomp z.2
      (hτ.differentiable (by simp) z.2).hasDerivAt).deriv, smul_smul, div_mul_cancel₀ _ hd]
  rw [fderiv_comp_pathPoint hγ.1 hg (z := (z.1, τ z.2)) hz.1] at hv
  exact hv

/-- **A change of time is a homotopy through transversal paths.** -/
theorem exists_timeHomotopy (hγ : W.IsTransversal γ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτd : ∀ t, 0 ≤ deriv τ t) (hγτ : W.IsTransversal (γ ∘ τ))
    (hrest : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧
        (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1)) :
    ∃ H : ℝ → ℝ → Q, ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u)) ∧
      (∃ δ > 0, ∀ u t, (t < δ → H u t = H 0 0) ∧ (1 - δ < t → H u t = H 0 1)) ∧
      H 0 = γ ∧ H 1 = γ ∘ τ := by
  obtain ⟨δ, hδ, hr⟩ := hrest
  set w : ℝ → ℝ := fun u => Real.smoothTransition u
  have hw : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set H : ℝ → ℝ → Q := fun u t => γ ((1 - w u) * t + w u * τ t)
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 :=
    hγ.1.comp (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hτ.comp contDiff_snd)))
  have hH0 : H 0 = γ := by funext t; simp [H, w, Real.smoothTransition.zero]
  have hH1 : H 1 = γ ∘ τ := by funext t; simp [H, w, Real.smoothTransition.one]
  have hends : ∀ u t, (t < δ → H u t = H 0 0) ∧ (1 - δ < t → H u t = H 0 1) := fun u t => by
    rw [hH0]; exact hr _ (hw u) t
  refine ⟨H, hH, fun u _ => ?_, ⟨δ, hδ, hends⟩, hH0, hH1⟩
  rcases (hw u).2.eq_or_lt with h1 | h1
  · rw [show H u = γ ∘ τ by funext t; simp [H, h1]]
    exact hγτ
  set σ : ℝ → ℝ := fun t => (1 - w u) * t + w u * τ t
  have hσ : ContDiff ℝ ∞ σ :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hτ)
  refine ⟨hγ.1.comp hσ, ⟨δ, hδ, fun t ht => ((hends u t).1 ht).trans ((hends u 0).1 hδ).symm,
    fun t ht => ((hends u t).2 ht).trans ((hends u 1).2 (by linarith)).symm⟩,
    fun t => hγ.2.2.1 _, fun U g hg z hz => surjective_comp_time hγ hσ hg hz ?_⟩
  have hd : HasDerivAt σ ((1 - w u) * 1 + w u * deriv τ z.2) z.2 :=
    ((hasDerivAt_id' z.2).const_mul (1 - w u)).fun_add
      ((hτ.differentiable (by simp) z.2).hasDerivAt.const_mul (w u))
  rw [hd.deriv]
  have := hw u
  exact (by nlinarith [hτd z.2, this.1] : (0 : ℝ) < _).ne'

/-- A rest before a path is a change of time. -/
theorem exists_time_pathJoin_left (hγ : W.IsTransversal γ) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 ≤ deriv τ t) ∧
      (∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧
          (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1)) ∧
      pathJoin (fun _ => γ 0) γ = γ ∘ τ := by
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  set e := min (ε / 4) (1 / 4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ 1 / 4 := min_le_right _ _
  have heq : pathJoin (fun _ => γ 0) γ = γ ∘ lateTime e := by
    funext t
    unfold pathJoin
    show _ = γ (lateTime e t)
    split_ifs with h
    · rw [lateTime_of_le he (by linarith)]
    rcases lt_or_ge t (1 / 2 + e) with h' | h'
    · rw [hb (lateTime e t) (by linarith [lateTime_lt he h']), hb (2 * t - 1) (by linarith)]
    · rw [lateTime_of_ge he h']
  refine ⟨lateTime e, contDiff_lateTime e, deriv_lateTime_nonneg he,
    ⟨e, he, fun u hu t => ⟨fun ht' => ?_, fun ht' => ?_⟩⟩, heq⟩
  · refine hb _ ?_
    rw [lateTime_of_le he (by linarith)]
    rcases le_or_gt 0 t with h0 | h0 <;> nlinarith [hu.1, hu.2]
  · refine ht _ ?_
    rw [lateTime_of_ge he (by linarith)]
    rcases le_or_gt 1 t with h0 | h0 <;> nlinarith [hu.1, hu.2]

/-- A rest after a path is a change of time. -/
theorem exists_time_pathJoin_right (hγ : W.IsTransversal γ) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 ≤ deriv τ t) ∧
      (∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧
          (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1)) ∧
      pathJoin γ (fun _ => γ 1) = γ ∘ τ := by
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  set e := min (ε / 4) (1 / 4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ 1 / 4 := min_le_right _ _
  set τ : ℝ → ℝ := fun t => 1 - lateTime e (1 - t)
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.sub ((contDiff_lateTime e).comp (contDiff_const.sub contDiff_id))
  have hτd : ∀ t, 0 ≤ deriv τ t := fun t => by
    have h : HasDerivAt τ (deriv (lateTime e) (1 - t)) t :=
      ((((contDiff_lateTime e).differentiable (by simp) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_sub 1)).const_sub 1).congr_deriv (by ring)
    rw [h.deriv]
    exact deriv_lateTime_nonneg he _
  have heq : pathJoin γ (fun _ => γ 1) = γ ∘ τ := by
    funext t
    unfold pathJoin
    show _ = γ (1 - lateTime e (1 - t))
    split_ifs with h
    · rcases lt_or_ge (1 - t) (1 / 2 + e) with h' | h'
      · rw [ht (1 - lateTime e (1 - t)) (by linarith [lateTime_lt he h']),
          ht (2 * t - 0) (by linarith)]
      · rw [lateTime_of_ge he h']
        ring_nf
    · rw [lateTime_of_le he (by linarith), sub_zero]
  refine ⟨τ, hτs, hτd, ⟨e, he, fun u hu t => ⟨fun ht' => ?_, fun ht' => ?_⟩⟩, heq⟩
  · refine hb _ ?_
    simp only [τ, lateTime_of_ge he (show 1 / 2 + e ≤ 1 - t by linarith)]
    rcases le_or_gt 0 t with h0 | h0 <;> nlinarith [hu.1, hu.2]
  · refine ht _ ?_
    simp only [τ, lateTime_of_le he (show 1 - t ≤ 1 / 2 + e / 2 by linarith), sub_zero]
    rcases le_or_gt 1 t with h0 | h0 <;> nlinarith [hu.1, hu.2]

end LevelFamily

namespace SpaceTheory

variable {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q} {L M N : SpaceLink}

/-- **A change of time keeps the map.** -/
theorem pathMap_comp_time (hγ : W.IsTransversal γ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτd : ∀ t, 0 ≤ deriv τ t) (hγτ : W.IsTransversal (γ ∘ τ))
    (hrest : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧ (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    (hL' : W.IsLevelLink ((γ ∘ τ) 0) L) (hM' : W.IsLevelLink ((γ ∘ τ) 1) M) (n : ℤ) :
    A.pathMap hγτ hL' hM' n = A.pathMap hγ hL hM n := by
  obtain ⟨H, hH, hW, hends, hH0, hH1⟩ :=
    LevelFamily.exists_timeHomotopy hγ hτ hτd hγτ hrest
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hγτ hL' hM'
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW hends S S'
    (hH0.symm ▸ hS) (hH1.symm ▸ hS'))).symm n

/-- A change of parametrisation at the beginning is absorbed. -/
theorem pathMap_comp_relabel (hγ : W.IsTransversal γ) (hq : W.IsRegular (γ 0))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 0) M) (hN : W.IsLevelLink (γ 1) N)
    (n : ℤ) : A.pathMap hγ hM hN n ∘ₗ A.relabel hq hL hM n = A.pathMap hγ hL hN n := by
  obtain ⟨τ, hτs, hτd, hrest, heq⟩ := LevelFamily.exists_time_pathJoin_left hγ
  have hC := hq.isTransversal_const
  have hj := hC.join hγ rfl
  have hj0 : pathJoin (fun _ : ℝ => γ 0) γ 0 = γ 0 := by simp [pathJoin]
  have hj1 : pathJoin (fun _ : ℝ => γ 0) γ 1 = γ 1 := by norm_num [pathJoin]
  rw [relabel, ← A.pathMap_join hC hγ rfl hL hM hN (by rw [hj0]; exact hL) (by rw [hj1]; exact hN)]
  have hγe : W.IsTransversal (γ ∘ τ) := heq ▸ hj
  have hcongr : ∀ {γ' : ℝ → Q} (_ : pathJoin (fun _ => γ 0) γ = γ') (h : W.IsTransversal γ')
      (h0 : W.IsLevelLink (γ' 0) L) (h1 : W.IsLevelLink (γ' 1) N),
      A.pathMap hj (by rw [hj0]; exact hL) (by rw [hj1]; exact hN) n = A.pathMap h h0 h1 n := by
    rintro γ' rfl h h0 h1
    rfl
  rw [hcongr heq hγe (by rw [← heq, hj0]; exact hL) (by rw [← heq, hj1]; exact hN)]
  exact A.pathMap_comp_time hγ hτs hτd hγe hrest hL hN _ _ n

/-- A change of parametrisation at the end is absorbed. -/
theorem relabel_comp_pathMap (hγ : W.IsTransversal γ) (hq : W.IsRegular (γ 1))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (hN : W.IsLevelLink (γ 1) N)
    (n : ℤ) : A.relabel hq hM hN n ∘ₗ A.pathMap hγ hL hM n = A.pathMap hγ hL hN n := by
  obtain ⟨τ, hτs, hτd, hrest, heq⟩ := LevelFamily.exists_time_pathJoin_right hγ
  have hC := hq.isTransversal_const
  have hj := hγ.join hC rfl
  have hj0 : pathJoin γ (fun _ : ℝ => γ 1) 0 = γ 0 := by simp [pathJoin]
  have hj1 : pathJoin γ (fun _ : ℝ => γ 1) 1 = γ 1 := by norm_num [pathJoin]
  rw [relabel, ← A.pathMap_join hγ hC rfl hL hM hN (by rw [hj0]; exact hL) (by rw [hj1]; exact hN)]
  have hγe : W.IsTransversal (γ ∘ τ) := heq ▸ hj
  have hcongr : ∀ {γ' : ℝ → Q} (_ : pathJoin γ (fun _ => γ 1) = γ') (h : W.IsTransversal γ')
      (h0 : W.IsLevelLink (γ' 0) L) (h1 : W.IsLevelLink (γ' 1) N),
      A.pathMap hj (by rw [hj0]; exact hL) (by rw [hj1]; exact hN) n = A.pathMap h h0 h1 n := by
    rintro γ' rfl h h0 h1
    rfl
  rw [hcongr heq hγe (by rw [← heq, hj0]; exact hL) (by rw [← heq, hj1]; exact hN)]
  exact A.pathMap_comp_time hγ hτs hτd hγe hrest hL hN _ _ n

end SpaceTheory

end Lasagna.GlTwo

end
