/-
Degenerate chords of generic families are simple folds of the distance.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FoldChords
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.RegularFolds

/-!
# Degenerate chords are simple folds of the distance

## Main results

* `KnotContact.HasSimpleFolds.isFoldPoint_chord`: chords of the knot.
* `KnotContact.HasSimpleFolds.isFoldPoint_foot`: chords between the knot and the point.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The derivative of the length of a vector. -/
private theorem hasFDerivAt_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → Space} {D' : E →L[ℝ] Space} {x : E} (hD : HasFDerivAt D D' x) (h0 : D x ≠ 0) :
    HasFDerivAt (fun x => ‖D x‖) (‖D x‖⁻¹ • (innerSL ℝ (D x)).comp D') x := by
  have h1 := hD.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have h2 : ‖D x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  simp
  field_simp

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ : ℝ}

/-- A degenerate chord to the point is a simple fold of the distance. -/
theorem HasSimpleFolds.isFoldPoint_foot (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀) {s : ℝ}
    (h0 : footMap (jet (F t₀ 0) s, P t₀) = 0) :
    IsFoldPoint (fun t s => ‖F t 0 s - P t‖) t₀ s := by
  have hc : ContDiff ℝ ∞ fun y : ℝ × ℝ => footMap (jet (F y.1 0) y.2, P y.1) :=
    contDiff_footMap.comp ((contDiff_jet hF).prodMk (hP.comp contDiff_fst))
  have hD : ContDiff ℝ ∞ fun y : ℝ × ℝ => F y.1 0 y.2 - P y.1 := hF.sub (hP.comp contDiff_fst)
  have hγ : ∀ t, ContDiff ℝ ∞ (F t 0) := fun t => hF.comp (contDiff_prodMk_right t)
  have hne := sub_ne_zero.2 (h.notMem s)
  refine isFoldPoint_of_injective (m := fun y => ‖F y.1 0 y.2 - P y.1‖⁻¹)
    (hD.contDiffAt.norm ℝ hne |>.inv (norm_ne_zero_iff.2 hne))
    (inv_ne_zero (norm_ne_zero_iff.2 hne)) hc.fst hc.snd ?_ (fun y => ?_) (congrArg Prod.fst h0)
    (congrArg Prod.snd h0) fun V h1 h2 => ?_
  · filter_upwards [hD.continuous.continuousAt.eventually_ne hne] with y hy
    refine (hasFDerivAt_norm (((hγ y.1).differentiable (by simp) y.2).hasDerivAt.sub_const
      (P y.1)).hasFDerivAt hy).hasDerivAt.congr_deriv ?_
    simp [footMap, jet, inner_sub_left]
  · have h1 := (hc.fst.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))
    have h2 := (((hγ y.1).differentiable (by simp) y.2).hasDerivAt.sub_const (P y.1)).inner ℝ
      (((hγ y.1).iterate_deriv 1).differentiable (by simp) y.2).hasDerivAt
    exact (HasDerivAt.unique h1 h2).trans (add_comm _ _)
  · refine h.injective_foot s h0 (Eq.trans ?_ (map_zero _).symm)
    have h3 := (hc.differentiable (by simp) (t₀, s)).hasFDerivAt
    refine Prod.ext ?_ ?_
    · exact (DFunLike.congr_fun h3.fst.fderiv V).symm.trans h1
    · exact (DFunLike.congr_fun h3.snd.fderiv V).symm.trans h2

/-- A degenerate chord of the knot is a simple fold of the distance. -/
theorem HasSimpleFolds.isFoldPoint_chord (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (h : HasSimpleFolds F P t₀) {s s' : ℝ} (hne : F t₀ 0 s ≠ F t₀ 0 s')
    (h0 : chordMap (jet (F t₀ 0) s, jet (F t₀ 0) s') = 0) :
    IsFoldPoint (fun t (x : ℝ × ℝ) => ‖F t 0 x.2 - F t 0 x.1‖) t₀ (s, s') := by
  have hj₁ : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => jet (F y.1 0) y.2.1 :=
    (contDiff_jet hF).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hj₂ : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => jet (F y.1 0) y.2.2 :=
    (contDiff_jet hF).comp (contDiff_fst.prodMk contDiff_snd.snd)
  have hc := contDiff_chordMap.comp (hj₁.prodMk hj₂)
  have j₁ := contDiff_pi.1 hj₁
  have j₂ := contDiff_pi.1 hj₂
  have hγ : ∀ t, ContDiff ℝ ∞ (F t 0) := fun t => hF.comp (contDiff_prodMk_right t)
  have hD : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => F y.1 0 y.2.2 - F y.1 0 y.2.1 := (j₂ 0).sub (j₁ 0)
  have hne := sub_ne_zero.2 hne.symm
  refine isFoldPoint_of_injective_prod (m := fun y => ‖F y.1 0 y.2.2 - F y.1 0 y.2.1‖⁻¹)
    (hD.contDiffAt.norm ℝ hne |>.inv (norm_ne_zero_iff.2 hne))
    (inv_ne_zero (norm_ne_zero_iff.2 hne)) hc.fst hc.snd.fst.neg
    (((j₁ 1).inner ℝ (j₁ 1)).add (((j₁ 0).sub (j₂ 0)).inner ℝ (j₁ 2)))
    ((j₁ 1).inner ℝ (j₂ 1)).neg
    (((j₂ 1).inner ℝ (j₂ 1)).sub (((j₁ 0).sub (j₂ 0)).inner ℝ (j₂ 2))) ?_ (fun y w => ?_)
    (fun y w => ?_) (congrArg Prod.fst h0) ?_ ?_ fun V h1 h2 h3 => ?_
  · filter_upwards [hD.continuous.continuousAt.eventually_ne hne] with y hy
    have hd : ∀ s, HasDerivAt (F y.1 0) (deriv (F y.1 0) s) s := fun s =>
      ((hγ y.1).differentiable (by simp) s).hasDerivAt
    refine (hasFDerivAt_norm (((hd _).hasFDerivAt.comp y.2 hasFDerivAt_snd).sub
      ((hd _).hasFDerivAt.comp y.2 hasFDerivAt_fst)) hy).congr_fderiv
        (ContinuousLinearMap.ext fun w => ?_)
    simp [chordMap, jet, inner_sub_left]
    ring
  · obtain ⟨L, hL, hLv⟩ := hasFDerivAt_chordEquations (contDiff_infty.1 (hγ y.1) 2) y.2
    refine (fderiv_zero_prod (hc.fst.differentiable (by simp) _) w).trans
      ((DFunLike.congr_fun hL.fst.fderiv w).trans ((congrArg Prod.fst (hLv w)).trans ?_))
    simp [jet]
    ring
  · obtain ⟨L, hL, hLv⟩ := hasFDerivAt_chordEquations (contDiff_infty.1 (hγ y.1) 2) y.2
    exact (fderiv_zero_prod (hc.snd.fst.neg.differentiable (by simp) _) w).trans
      ((DFunLike.congr_fun hL.snd.fderiv w).trans (congrArg Prod.snd (hLv w)))
  · exact neg_eq_zero.2 (congrArg (fun x => x.2.1) h0)
  · rw [neg_sq]
    exact congrArg (fun x => x.2.2) h0
  · refine h.injective_chord s s' (sub_ne_zero.1 hne).symm h0 (Eq.trans ?_ (map_zero _).symm)
    have h4 := (hc.differentiable (by simp) (t₀, s, s')).hasFDerivAt
    refine Prod.ext ((DFunLike.congr_fun h4.fst.fderiv V).symm.trans h1) (Prod.ext ?_ ?_)
    · have h5 := (DFunLike.congr_fun h4.snd.fst.neg.fderiv V).symm.trans h2
      exact neg_eq_zero.1 h5
    · simp only [neg_sq] at h3
      exact (DFunLike.congr_fun h4.snd.snd.fderiv V).symm.trans h3

end KnotContact

end
