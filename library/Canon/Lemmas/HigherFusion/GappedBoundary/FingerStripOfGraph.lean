import Canon.Lemmas.HigherFusion.GappedBoundary.FingerBump
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerCell
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerCurve
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerStrip

/-!
# The middle face of a finger in a surface

Let a framed surface in `ℝ^r × ℝ^2` be pushed along a small bump over a local graph, with `t₁`
as the new direction.  Over a band of `t₁` below the top of the bump and a short interval of
`t₂` the pushed product at positive height is a strip around an arc with two free ends: its
parameter is an affine function of the coordinate `0` of the graph, increasing or decreasing
according to the orientation of the frame.

## Main results

* `HigherFusion.Push.π₀_mk_cell_strip`: this face is joined to the standard arc.
-/

open CategoryTheory Simplicial Opposite Bundle Filter Topology Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Push

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold BdryChart

variable {r : ℕ} {K : Fin 2 → ℕ} (P : Push 2 r)
  (σ : StrSimplex (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) r 2 2 K 0)

/-- The coordinates of the graph at the parameters `w` of a strip. -/
def stripCoord (z : Fin 2 → ℝ) (s : ℝ) (w : ℝ × ℝ) : Fin 2 → ℝ :=
  ![z 0 + s * (w.1 - 1), w.2]

/-- The square of the distance in the coordinate `0`. -/
theorem sideSq_one (z u : Fin 2 → ℝ) : sideSq 1 z u = (u 0 - z 0) ^ 2 := by
  simp [sideSq, Finset.sum_filter]

/-- Over `3/10 ≤ w₁ ≤ 17/10` they stay in the domain of the graph. -/
theorem sq_stripCoord_lt {κ s : ℝ} (hκ : 0 < κ) (hs : s ^ 2 = 3 / 2 * κ) (z : Fin 2 → ℝ)
    {w : ℝ × ℝ}
    (hw : w.1 ∈ Icc (3 / 10 : ℝ) (17 / 10)) : (stripCoord z s w 0 - z 0) ^ 2 < κ := by
  have h : (w.1 - 1) ^ 2 ≤ 49 / 100 := by nlinarith [hw.1, hw.2]
  simp only [stripCoord, Matrix.cons_val_zero, add_sub_cancel_left, mul_pow, hs]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 3 / 2 * κ by linarith)]

/-- The coordinates are affine. -/
theorem hasFDerivAt_stripCoord (z : Fin 2 → ℝ) (s : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (stripCoord z s)
      (ContinuousLinearMap.pi ![s • ContinuousLinearMap.fst ℝ ℝ ℝ,
        ContinuousLinearMap.snd ℝ ℝ ℝ]) w := by
  refine hasFDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [stripCoord, smul_eq_mul] using
      (((hasFDerivAt_fst (p := w) (𝕜 := ℝ)).sub_const 1).const_mul s).const_add (z 0)
  · simpa [stripCoord] using hasFDerivAt_snd (p := w) (𝕜 := ℝ)

variable {P σ} {c κ δ : ℝ} {z : Fin 2 → ℝ} {γ : (Fin 2 → ℝ) → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- Over the parameters of a strip the frame gives negatively oriented bases, for one of the two
signs of the parameter. -/
theorem exists_strip_field (hκ : 0 < κ) (hγ : ContDiff ℝ ∞ γ)
    (hfwd : ∀ u, (u 0 - z 0) ^ 2 < κ → |u 1 - z 1| < δ → atVertex (γ u) ∈ σ.M ∧
      ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
        fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v)
    {J₂ : IntSimplex 0 0}
    (hJ₂ : ∀ v ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
      |v - z 1| < δ) :
    ∃ (s : ℝ) (f : ℝ × ℝ → Fin 2 → ℝ × ℝ), s ^ 2 = 3 / 2 * κ ∧ Continuous f ∧
      (∀ w, (f w 0).1 * (f w 1).2 - (f w 0).2 * (f w 1).1 < 0) ∧
      ∀ w : ℝ × ℝ, (w.1 - 1) ^ 2 ≤ 9 / 25 →
        w.2 ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)) →
        ∀ (hM : atVertex (γ (stripCoord z s w)) ∈ σ.M) (i : Fin 2),
          let v := Fold.frame σ ⟨_, hM⟩ i
          f w i = ((v.2 + fderiv ℝ P.shift (γ (stripCoord z s w)) v) 0 / s,
            (v.2 + fderiv ℝ P.shift (γ (stripCoord z s w)) v) 1) := by
  set a₂ := J₂.a 0 (ExtSimplex.vertex 0)
  set b₂ := J₂.b 0 (ExtSimplex.vertex 0)
  have h₂ : a₂ ≤ b₂ := (J₂.lt 0 _).le
  have h₁ : (3 / 10 : ℝ) ≤ 17 / 10 := by norm_num
  -- the coordinates of the frame, over a square around the center
  let U : Set (Fin 2 → ℝ) := {u | (u 0 - z 0) ^ 2 < κ ∧ |u 1 - z 1| < δ}
  let pt : U → σ.M := fun u => ⟨atVertex (γ u.1), (hfwd u.1 u.2.1 u.2.2).1⟩
  let e : U → Fin 2 → Fin 2 → ℝ := fun u i =>
    (Fold.frame σ (pt u) i).2 + fderiv ℝ P.shift (γ u.1) (Fold.frame σ (pt u) i)
  have hγ' : Continuous fun u : U => γ u.1 := hγ.continuous.comp continuous_subtype_val
  have hpt : Continuous pt :=
    ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).comp hγ').subtype_mk _
  have he : ∀ i, Continuous fun u => e u i := fun i => by
    have hv : Continuous fun u => Fold.frame σ (pt u) i :=
      (continuous_apply i).comp ((Fold.continuous_frame σ).comp hpt)
    exact hv.snd.add (((P.contDiff_shift.continuous_fderiv (by simp)).comp hγ').clm_apply hv)
  have he0 : ∀ u, e u 0 0 * e u 1 1 - e u 0 1 * e u 1 0 ≠ 0 := by
    intro u h0
    have hli : LinearIndependent ℝ (e u) := by
      refine LinearIndependent.of_comp (fderiv ℝ γ u.1).toLinearMap ?_
      have : (fderiv ℝ γ u.1).toLinearMap ∘ e u = Fold.frame σ (pt u) :=
        funext fun i => (hfwd u.1 u.2.1 u.2.2).2 _ (Fold.frame_mem σ (pt u) i)
      rw [this]
      exact Fold.linearIndependent_frame σ (pt u)
    have hdet : Matrix.det (Matrix.of (e u)) ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero
    exact hdet (by rw [Matrix.det_fin_two]; exact h0)
  have hsq : ∀ s : ℝ, s ^ 2 = 3 / 2 * κ → ∀ w : ℝ × ℝ,
      stripCoord z s (projIcc (3 / 10) (17 / 10) h₁ w.1, projIcc a₂ b₂ h₂ w.2) ∈ U := by
    intro s hs w
    exact ⟨sq_stripCoord_lt hκ hs z (projIcc (3 / 10) (17 / 10) h₁ w.1).2,
      by simpa [stripCoord] using hJ₂ _ (projIcc a₂ b₂ h₂ w.2).2⟩
  have hz : ![z 0, a₂] ∈ U := ⟨by simpa using hκ, by simpa using hJ₂ a₂ ⟨le_rfl, h₂⟩⟩
  set d := fun u : U => e u 0 0 * e u 1 1 - e u 0 1 * e u 1 0
  have hd : Continuous d :=
    (((continuous_apply 0).comp (he 0)).mul ((continuous_apply 1).comp (he 1))).sub
      (((continuous_apply 1).comp (he 0)).mul ((continuous_apply 0).comp (he 1)))
  -- the sign of the parameter
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s ^ 2 = 3 / 2 * κ ∧ d ⟨_, hz⟩ / s < 0 := by
    have hpos : 0 < Real.sqrt (3 / 2 * κ) := Real.sqrt_pos.2 (by linarith)
    have hsqrt : Real.sqrt (3 / 2 * κ) ^ 2 = 3 / 2 * κ := Real.sq_sqrt (by linarith)
    rcases (he0 ⟨_, hz⟩).lt_or_gt with h | h
    · exact ⟨_, hsqrt, div_neg_of_neg_of_pos h hpos⟩
    · exact ⟨-Real.sqrt (3 / 2 * κ), by rw [neg_sq, hsqrt],
        div_neg_of_pos_of_neg h (neg_lt_zero.2 hpos)⟩
  let q : ℝ × ℝ → U := fun w => ⟨_, hsq s hs w⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    unfold stripCoord
    exact continuous_pi fun i => by fin_cases i <;> (simp; fun_prop)
  have hdq : ∀ w, d (q w) / s < 0 := by
    by_contra hne
    simp only [not_forall, not_lt] at hne
    obtain ⟨w, hw⟩ := hne
    have hbase : d (q (1, a₂)) / s < 0 := by
      have : q (1, a₂) = ⟨_, hz⟩ := Subtype.ext (by
        show stripCoord z s _ = _
        rw [projIcc_of_mem h₁ (by norm_num), projIcc_of_mem h₂ ⟨le_rfl, h₂⟩]
        simp [stripCoord])
      rwa [this]
    obtain ⟨w', hw'⟩ := intermediate_value_univ (1, a₂) w
      (((hd.comp hq).div_const s)) ⟨hbase.le, hw⟩
    have hs' : s ≠ 0 := fun e₀ => by rw [e₀] at hs; linarith
    exact he0 (q w') ((div_eq_zero_iff.1 hw').resolve_right hs')
  refine ⟨s, fun w i => (e (q w) i 0 / s, e (q w) i 1), hs, ?_, fun w => ?_,
    fun w hw₁ hw₂ hM i => ?_⟩
  · exact continuous_pi fun i => (((continuous_apply 0).comp ((he i).comp hq)).div_const s).prodMk
      ((continuous_apply 1).comp ((he i).comp hq))
  · refine lt_of_eq_of_lt ?_ (hdq w)
    simp only [d]
    ring
  · have hw : ((projIcc (3 / 10) (17 / 10) h₁ w.1 : ℝ), (projIcc a₂ b₂ h₂ w.2 : ℝ)) = w := by
      rw [projIcc_of_mem h₁ ⟨by nlinarith, by nlinarith⟩, projIcc_of_mem h₂ hw₂]
    have hqw : (q w).1 = stripCoord z s w := congrArg (stripCoord z s) hw
    have hptw : pt (q w) = ⟨_, hM⟩ := Subtype.ext (congrArg (fun u => atVertex (γ u)) hqw)
    simp only [e, hptw, hqw]

/-- **Over a band below the top of the bump and a short interval of `t₂` the pushed product is
joined to the standard arc.** -/
theorem π₀_mk_cell_strip (hκ : 0 < κ) (hγ : ContDiff ℝ ∞ γ)
    (hback : ∀ y, atVertex y ∈ σ.M →
      (∀ i : Fin 2, 1 ≤ (i : ℕ) → |(y.2 + P.shift y) i - z i| < δ) → 0 < P.height y →
        γ (y.2 + P.shift y) = y ∧ sideSq 1 z (y.2 + P.shift y) < κ)
    (hfwd : ∀ u, sideSq 1 z u < κ → (∀ i : Fin 2, 1 ≤ (i : ℕ) → |u i - z i| < δ) →
      atVertex (γ u) ∈ σ.M ∧ (γ u).2 + P.shift (γ u) = u ∧
        (P.height =ᶠ[𝓝 (γ u)] fun y => κ - sideSq 1 z (y.2 + P.shift y)) ∧
        (∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) ∧
          (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e) ∧
        ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
          fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v)
    {outer : IntSimplex 1 0} {J₁ J₂ : IntSimplex 0 0}
    (hJ₁ : ∀ a ∈ Icc (J₁.a 0 (ExtSimplex.vertex 0)) (J₁.b 0 (ExtSimplex.vertex 0)),
      |a - (c - 5 / 8 * κ)| ≤ κ / 16)
    (hJ₂ : ∀ v ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
      |v - z 1| < δ)
    (hbetween : ∀ y, atVertex y ∈ σ.M → outer.b 0 (ExtSimplex.vertex 0) < (y.2 + P.shift y) 0 ∧
      (y.2 + P.shift y) 0 < outer.a 1 (ExtSimplex.vertex 0))
    {T : Set ℝ} (h : P.IsCell 1 c σ T (Snake.ints (K := arrowIndex 2) outer J₁ J₂)
      (Snake.ints (K := arrowIndex 2) outer J₁ J₂))
    (hw : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) s ∈ T) :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (arrowIndex 2)))
        (cell h (fun _ : Fin 1 => (1 : ℝ)) hw) =
      SSet.π₀.mk (BdryChart.cell (FingerArc.isCell_pair (κ := 3 / 2 * κ) (by linarith)
        (fun a ha => (hJ₁ a ha).trans (by linarith)) (J₂ := J₂)) fun _ : Fin 1 => 0) := by
  have hi : ∀ {u : Fin 2 → ℝ}, |u 1 - z 1| < δ → ∀ i : Fin 2, 1 ≤ (i : ℕ) → |u i - z i| < δ :=
    fun {u} hu i hi => by fin_cases i; exacts [absurd hi (by simp), hu]
  obtain ⟨s, f, hs, hf, hdet, hfeq⟩ := exists_strip_field hκ hγ (fun u hu hu' =>
    have hg := hfwd u (by rwa [sideSq_one]) (hi hu')
    ⟨hg.1, hg.2.2.2.2⟩) hJ₂
  have hs0 : s ≠ 0 := fun e₀ => by rw [e₀] at hs; linarith
  let S : FingerStrip.Strip r :=
    { κ := 3 / 2 * κ
      m := c - 5 / 8 * κ
      outer := outer
      J₁ := J₁
      J₂ := J₂
      curve := fun w => (γ (stripCoord z s w)).1
      time := fun w => z 0 + s * (w.1 - 1)
      param := fun q => 1 + (q.2.1 - z 0) / s
      field := f
      κ_pos := by linarith
      abs_sub_le := fun a ha => (hJ₁ a ha).trans (by linarith)
      contDiff_curve := by
        refine contDiff_fst.comp (hγ.comp (contDiff_pi.2 fun i => ?_))
        fin_cases i <;> (simp [stripCoord]; fun_prop)
      contDiff_time := by fun_prop
      contDiff_param := by fun_prop
      param_curve := fun w => by
        show 1 + (z 0 + s * (w.1 - 1) - z 0) / s = w.1
        field_simp
        ring
      continuous_field := hf
      field_det := hdet
      time_mem := fun u hu v hv => by
        have hsq : sideSq 1 z (stripCoord z s (u, v)) < κ := by
          rw [sideSq_one]
          exact sq_stripCoord_lt hκ hs z (w := (u, v)) hu
        obtain ⟨hM, hS, -⟩ := hfwd _ hsq (hi (by simpa [stripCoord] using hJ₂ v hv))
        have hb := hbetween _ hM
        rw [hS] at hb
        simpa [stripCoord] using hb }
  refine Eq.trans (congrArg SSet.π₀.mk ?_) S.π₀_mk_start
  -- the pushed product and the strip at a parameter
  have key : ∀ p : Fin 3 → ℝ, (p 0 - 1) ^ 2 < 9 / 25 →
      p 2 ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)) →
      ∃ hM : atVertex (γ (stripCoord z s (p 0, p 2))) ∈ σ.M,
        extendZeroProd (r + 1) 3 (P.pos 1 c (1, γ (stripCoord z s (p 0, p 2)), p 1)) =
            extendZeroProd (r + 2 + 1) 3 (S.startChart.pos (0, p)) ∧
          ∀ i, extendZeroProd (r + 1) 3 (P.frame 1 c (1, γ (stripCoord z s (p 0, p 2)), p 1)
              (Fold.frame σ ⟨_, hM⟩) i) =
            extendZeroProd (r + 2 + 1) 3 (S.startChart.frame (0, p) i) := by
    intro p hp hp₂
    have hfeq' := hfeq (p 0, p 2) hp.le hp₂
    set u := stripCoord z s (p 0, p 2) with hu_def
    have hu₀ : u 0 - z 0 = s * (p 0 - 1) := by simp [hu_def, stripCoord]
    have hsq : sideSq 1 z u < κ := by
      rw [sideSq_one, hu₀, mul_pow, hs]
      nlinarith
    obtain ⟨hM, hS, hR, -, hinv⟩ :=
      hfwd u hsq (hi (by simpa [hu_def, stripCoord] using hJ₂ _ hp₂))
    have hR₀ : P.height (γ u) = κ - (u 0 - z 0) ^ 2 := by
      rw [hR.eq_of_nhds]
      simp only [hS, sideSq_one]
    have hdR : ∀ v, fderiv ℝ P.height (γ u) v =
        -(2 * (u 0 - z 0) * (v.2 + fderiv ℝ P.shift (γ u) v) 0) := by
      intro v
      have hl : HasDerivAt (fun ε : ℝ => γ u + ε • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (γ u)
      have hS' := ((hasFDerivAt_snd (p := γ u) (𝕜 := ℝ)).add
        (P.contDiff_shift.differentiable (by simp) (γ u)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl
          (by simp)
      have hc : Tendsto (fun ε : ℝ => γ u + ε • v) (𝓝 0) (𝓝 (γ u)) := by
        simpa using hl.continuousAt.tendsto
      have hlhs := (P.contDiff_height.differentiable (by simp) (γ u)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hl (by simp)
      have hrhs : HasDerivAt (P.height ∘ fun ε : ℝ => γ u + ε • v)
          (-(2 * (u 0 - z 0) * (v.2 + fderiv ℝ P.shift (γ u) v) 0)) 0 := by
        refine ((((hasDerivAt_pi.1 hS' 0).sub_const (z 0)).pow 2).const_sub κ
          |>.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [hc.eventually hR] with ε hε
          simpa [sideSq_one] using hε
        · have he := congrFun hS 0
          simp only [Pi.add_apply] at he
          simp [he]
      exact hlhs.unique hrhs
    refine ⟨hM, ?_, fun i => ?_⟩
    · rw [S.pos_start hp.le]
      refine Prod.ext ?_ ?_
      · show extendZero (r + 1) (Fin.cons _ _) = extendZero (r + 1) (Fin.cons _ _)
        congr 2
        · show p 1 - c + 1 * P.height (γ u) =
            3 / 2 * κ * FingerArc.profile (p 0) + (p 1 - (c - 5 / 8 * κ))
          rw [hR₀, hu₀, mul_pow, hs, FingerArc.profile]
          ring
      · show (1 : Fin 3).insertNth (α := fun _ => ℝ) (p 1)
          ((γ u).2 + (1 : ℝ) • P.shift (γ u)) = _
        rw [one_smul, hS, insertNth_one_eq]
        simp [hu_def, stripCoord, S]
    · rw [S.frame_start hp]
      induction i using Fin.lastCases with
      | last =>
        simp only [Push.frame, Fin.lastCases_last]
        refine Prod.ext ?_ ?_
        · show extendZero (r + 1) (P.deriv 1 c _ _).1 = _
          simp [Push.deriv_apply, FingerStrip.adapted, S, Prod.mk_zero_zero]
        · show (P.deriv 1 c _ _).2 = _
          simp [Push.deriv_apply, FingerStrip.adapted, S, Prod.mk_zero_zero]
          funext j
          fin_cases j <;> simp
      | cast i =>
        set v := Fold.frame σ ⟨_, hM⟩ i with hv
        have hfv : f (p 0, p 2) i = ((v.2 + fderiv ℝ P.shift (γ u) v) 0 / s,
            (v.2 + fderiv ℝ P.shift (γ u) v) 1) := hfeq' hM i
        have hcurve : fderiv ℝ S.curve (p 0, p 2) (f (p 0, p 2) i) = v.1 := by
          have hd : HasFDerivAt S.curve _ (p 0, p 2) :=
            ((hasFDerivAt_fst (𝕜 := ℝ) (E := Fin r → ℝ) (F := Fin 2 → ℝ)).comp _
            ((hγ.differentiable (by simp) u).hasFDerivAt.comp _
              (hasFDerivAt_stripCoord z s (p 0, p 2))))
          rw [hd.fderiv]
          show (fderiv ℝ γ u _).1 = v.1
          conv_rhs => rw [← hinv v (Fold.frame_mem σ ⟨_, hM⟩ i)]
          congr 2
          funext j
          fin_cases j <;> simp [hfv, mul_div_cancel₀ _ hs0]
        have htime : ∀ a b : ℝ, fderiv ℝ S.time (p 0, p 2) (a, b) = s * a := fun a b => by
          have hd : HasFDerivAt S.time _ (p 0, p 2) :=
            (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
            (p := (p 0, p 2))).sub_const 1).const_mul s).const_add (z 0)
          rw [hd.fderiv]
          simp
        have hmid : -(fderiv ℝ P.height (γ u) v) =
            -(3 / 2 * κ * FingerArc.profileDeriv (p 0) * (f (p 0, p 2) i).1) := by
          rw [hdR, hfv, hu₀, ← hs, FingerArc.profileDeriv]
          field_simp
        have hrow : FingerStrip.adapted S.κ (p 0) (S.field (p 0, p 2)) i.castSucc =
            ![(f (p 0, p 2) i).1, -(3 / 2 * κ * FingerArc.profileDeriv (p 0) * (f (p 0, p 2) i).1),
              (f (p 0, p 2) i).2] := by
          fin_cases i <;> rfl
        rw [hrow]
        simp only [Push.frame, Fin.lastCases_castSucc, one_mul, Push.deriv_apply, one_smul,
          insertNth_one_eq]
        refine Prod.ext ?_ ?_
        · show extendZero (r + 1) (Fin.cons _ _) = extendZero (r + 1) (Fin.cons _ _)
          congr 2
          · show -(fderiv ℝ P.height (γ u) v) + fderiv ℝ P.height (γ u) v = _
            simp [S]
          · exact hcurve.symm
        · show ![_, _, _] = ![_, _, _]
          rw [htime]
          simp [hfv, hmid, mul_div_cancel₀ _ hs0, ← hv]
  -- the two cells
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun _ => Set.ext fun q => ?_)))
  · show moving _ _ (fun _ : Fin 1 => (1 : ℝ)) = moving _ _ fun _ : Fin 1 => (0 : ℝ)
    rw [moving_one, moving_zero]
    rfl
  have hbox : q.1.1.2.1 ∈ box (Snake.ints (K := arrowIndex 2) outer J₁ J₂)
        (Snake.ints (K := arrowIndex 2) outer J₁ J₂) 1 →
      q.1.1.2.1 1 ∈ Icc (J₁.a 0 (ExtSimplex.vertex 0)) (J₁.b 0 (ExtSimplex.vertex 0)) ∧
        q.1.1.2.1 2 ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)) := by
    intro hb
    have h₁ : (1 - 1) * J₁.a 0 (ExtSimplex.vertex 0) + 1 * J₁.a 0 (ExtSimplex.vertex 0) <
        q.1.1.2.1 1 ∧ q.1.1.2.1 1 < (1 - 1) * J₁.b 0 (ExtSimplex.vertex 0) +
          1 * J₁.b 0 (ExtSimplex.vertex 0) := hb 1
    have h₂ : (1 - 1) * J₂.a 0 (ExtSimplex.vertex 0) + 1 * J₂.a 0 (ExtSimplex.vertex 0) <
        q.1.1.2.1 2 ∧ q.1.1.2.1 2 < (1 - 1) * J₂.b 0 (ExtSimplex.vertex 0) +
          1 * J₂.b 0 (ExtSimplex.vertex 0) := hb 2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hbox01 : q.1.1.2.1 ∈ box (Snake.ints (K := arrowIndex 2) outer J₁ J₂)
        (Snake.ints (K := arrowIndex 2) outer J₁ J₂) 1 ↔
      q.1.1.2.1 ∈ box (S.ints S.outer) (S.ints S.outer) 0 := by
    simp only [box, Set.mem_ofPred_eq, intA_self, intB_self]
    rfl
  constructor
  · rintro ⟨⟨hb, y, a, hp, hv⟩, hhalf⟩
    simp only [ExtSimplex.stepTime_one] at hb hp hv
    obtain ⟨hb₁, hb₂⟩ := hbox hb
    have ht : q.1.1.2.1 = ![(y.1.2.1 + P.shift (y.1.1, y.1.2.1)) 0, a,
        (y.1.2.1 + P.shift (y.1.1, y.1.2.1)) 1] := by
      refine (congrArg Prod.snd hp :).trans ?_
      simp [extendZeroProd, pos, insertNth_one_eq]
    set uy := y.1.2.1 + P.shift (y.1.1, y.1.2.1) with huy
    rw [show q.1.1.2.1 1 = a by rw [ht]; simp] at hb₁
    rw [show q.1.1.2.1 2 = uy 1 by rw [ht]; simp] at hb₂
    have hhalf' : 0 ≤ a - c + P.height (y.1.1, y.1.2.1) := by
      have hh : 0 ≤ q.1.1.1 0 := hhalf
      rw [congrArg Prod.fst hp] at hh
      simpa [extendZeroProd, extendZero, pos] using hh
    have ha := abs_le.1 (hJ₁ a hb₁)
    have hyM : atVertex (y.1.1, y.1.2.1) ∈ σ.M := (atVertex_fst y.1).symm ▸ y.2
    obtain ⟨hgy, hsq⟩ := hback _ hyM (hi (hJ₂ _ hb₂)) (by linarith)
    replace hgy : γ uy = (y.1.1, y.1.2.1) := hgy
    obtain ⟨-, hS, hR, -, -⟩ := hfwd uy hsq (hi (hJ₂ _ hb₂))
    have hR₀ : P.height (y.1.1, y.1.2.1) = κ - (uy 0 - z 0) ^ 2 := by
      rw [← hgy, hR.eq_of_nhds]
      simp only [hS, sideSq_one]
    let p : Fin 3 → ℝ := ![1 + (uy 0 - z 0) / s, a, uy 1]
    have hpu : stripCoord z s (p 0, p 2) = uy := by
      funext j
      fin_cases j <;> simp [stripCoord, p, mul_div_cancel₀ _ hs0]
    have hp₀ : (p 0 - 1) ^ 2 < 9 / 25 := by
      simp only [p, Matrix.cons_val_zero, add_sub_cancel_left, div_pow, hs]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    obtain ⟨hM, hpos, hfr⟩ := key p hp₀ hb₂
    simp only [hpu, hgy, show p 1 = a from rfl] at hpos hfr
    refine ⟨⟨by simp only [ExtSimplex.stepTime_zero]; exact hbox01.1 hb, p, ?_, ?_⟩, hhalf⟩
    · rw [ExtSimplex.stepTime_zero]
      exact hp.trans hpos
    · rw [ExtSimplex.stepTime_zero, hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, ← hfr i,
        show (⟨_, hyM⟩ : σ.M) = y from Subtype.ext (atVertex_fst y.1)]
  · rintro ⟨⟨hb, p, hp, hv⟩, hhalf⟩
    simp only [ExtSimplex.stepTime_zero] at hb hp hv
    have hb' := hbox01.2 hb
    obtain ⟨hb₁, hb₂⟩ := hbox hb'
    have ht₁ : q.1.1.2.1 1 = p 1 := congrFun (congrArg Prod.snd hp) 1
    have ht₂ : q.1.1.2.1 2 = p 2 := congrFun (congrArg Prod.snd hp) 2
    rw [ht₁] at hb₁
    rw [ht₂] at hb₂
    have hhalf' : 0 ≤ S.κ * FingerArc.profile (p 0) + (p 1 - S.m) := by
      have hh : 0 ≤ q.1.1.1 0 := hhalf
      rw [congrArg Prod.fst hp] at hh
      simpa [extendZeroProd, extendZero, FingerStrip.Strip.startChart, FingerStrip.Strip.chart,
        FingerStrip.Strip.pos] using hh
    have hp₀ : (p 0 - 1) ^ 2 < 9 / 25 :=
      (S.sq_le_of_nonneg hb₁ hhalf').trans_lt (by norm_num)
    obtain ⟨hM, hpos, hfr⟩ := key p hp₀ hb₂
    refine ⟨⟨by simp only [ExtSimplex.stepTime_one]; exact hb', ⟨_, hM⟩, p 1, ?_, ?_⟩, hhalf⟩
    · rw [ExtSimplex.stepTime_one]
      exact hp.trans hpos.symm
    · rw [ExtSimplex.stepTime_one, hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, ← hfr i]
      rfl

end HigherFusion.Push

end
