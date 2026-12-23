/-
The operators of the strip of one height read on the strip of another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MoveSections
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations

/-!
# Operators moved by a change of the height

Conjugation by a move `g` from the height `h` to the height `H` carries `∂_s + A ∂_t + B` to
`g' ∂_s + (A ∘ g) ∂_t + g' (B ∘ g)`, and `g' (B ∘ g)` is a potential at the height `h` with the ends
of the potential `B` at the height `H`.  As moves and potentials form convex sets, so do the
conjugates of the operators of all potentials at all heights.

## Main definitions

* `FloerTheory.RectangleSigns.moveTerm`: the moved term of order zero.
* `FloerTheory.RectangleSigns.moveOperator`: the conjugation.

## Main results

* `FloerTheory.RectangleSigns.coeFn_moveOperator_fieldMap`: the formula.
* `FloerTheory.RectangleSigns.isRectanglePotential_moveTerm`: moved potentials are potentials.
* `FloerTheory.RectangleSigns.exists_moveOperator_combination`: convexity.
* `FloerTheory.RectangleSigns.norm_moveOperator_fieldMap_sub_le`: close fields, close conjugates.
-/

open Complex Set Filter MeasureTheory Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Gauge (mulI mulI_apply)
open FloerAnalysis.TR (Jet)
open ContinuousLinearMap (IsFredholm)
open scoped Real ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H H' L : ℝ} {f g g' : ℝ → ℝ} {φ : Fin 4 → Fin d → ℝ}
  {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The term of order zero moved by `g`. -/
def moveTerm (g : ℝ → ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  deriv g x.2 • B (movePoint g x)

/-- Moved terms compose. -/
theorem moveTerm_comp (hg : IsHeightMove h H g) (hf : IsHeightMove H L f) :
    moveTerm g (moveTerm f B) = moveTerm (fun t => f (g t)) B := by
  funext x
  rw [moveTerm, moveTerm, moveTerm, smul_smul,
    show deriv (fun t => f (g t)) x.2 = deriv f (g x.2) * deriv g x.2 from
      ((hf.hasDerivAt (g x.2)).comp x.2 (hg.hasDerivAt x.2)).deriv, mul_comm]
  rfl

/-- A term moved back and forth is unchanged. -/
theorem moveTerm_invFun (hg : IsHeightMove h H g) :
    moveTerm g (moveTerm (Function.invFun g) B) = B := by
  rw [moveTerm_comp hg hg.inverse,
    show (fun t => Function.invFun g (g t)) = id from funext hg.invFun_apply]
  funext x
  simp [moveTerm, movePoint]

/-- **A moved potential is a potential with the same ends.** -/
theorem isRectanglePotential_moveTerm (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h)
    (hH : 1 / 5 ≤ H) (hB : IsRectanglePotential H φ B) :
    IsRectanglePotential h φ (moveTerm g B) := by
  have hcont : ContinuousOn (moveTerm g B) (puncturedStrip ({0, h} : Finset ℝ)) :=
    (((hg.contDiff.continuous_deriv (by simp)).comp continuous_snd).continuousOn).smul
      (hB.continuousOn_term.comp hg.continuous_movePoint.continuousOn hg.mapsTo_puncturedStrip)
  refine ⟨fun τ hτ x _ v => by simp [mulI_apply, smul_smul], fun _ => rfl, fun τ hτ x hx => ?_,
    contDiffOn_const, hcont, ?_, ?_, fun c => ?_⟩
  · by_cases hxs : x.1 = 0 ∨ x.1 = 1
    · obtain ⟨b, hb, hb'⟩ := hB.tamed τ hτ (movePoint g x) (hg.mapsTo_puncturedStrip hx)
      exact ⟨b, hb, fun _ => hb' hxs⟩
    · obtain ⟨b, hb, -⟩ := hB.tamed τ hτ (movePoint g x) (hg.mapsTo_puncturedStrip hx)
      exact ⟨b, hb, fun h' => absurd h' hxs⟩
  · obtain ⟨Jl, hJ⟩ := hB.top
    obtain ⟨T, c, hc⟩ := hg.far
    refine ⟨Jl, { hJ with tendsto_term := fun s hs => ?_ }⟩
    refine ((hJ.tendsto_term s hs).comp (tendsto_fst.prodMk
      ((tendsto_atTop_add_const_right atTop c tendsto_id).comp tendsto_snd))).congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_gt_atTop T)] with w hw
    have hd : deriv g w.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := fun t => t + c)
        ((eventually_gt_nhds hw).mono fun t ht => hc t ht.le), deriv_add_const, deriv_id'']
    simp [moveTerm, movePoint, hd, hc _ hw.le]
  · obtain ⟨Jl, hJ⟩ := hB.bot
    refine ⟨Jl, { hJ with tendsto_term := fun s hs => ?_ }⟩
    refine (hJ.tendsto_term s hs).congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_lt_atBot (1 / 20))] with w hw
    have hd : deriv g w.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds hw).mono fun t ht => hg.low t ht.le),
        deriv_id]
    simp [moveTerm, movePoint, hd, hg.low _ hw.le]
  obtain ⟨e, he, hce, hψ⟩ : ∃ e : ({0, H} : Finset ℝ),
      (e : ℝ) = g c ∧ (∀ s : ℝ, |s - (c : ℝ)| ≤ 1 / 40 → g s = s + (g c - c)) ∧
        cornerEnds H φ e = cornerEnds h φ c := by
    rcases Finset.mem_insert.1 c.2 with hc | hc
    · have h0 : g 0 = 0 := hg.low 0 (by norm_num)
      refine ⟨⟨0, by simp⟩, by simp [hc, h0], fun s hs => ?_, by simp [cornerEnds, hc]⟩
      rw [hc] at hs ⊢
      rw [hg.low s (by linarith [(abs_le.1 hs).2]), h0]
      ring
    · rw [Finset.mem_singleton] at hc
      have hH' : g h = H := by rw [hg.high h (by simp)]; ring
      refine ⟨⟨H, by simp⟩, by simp [hc, hH'], fun s hs => ?_, ?_⟩
      · rw [hc] at hs ⊢
        rw [hH']
        exact hg.high s hs
      · simp [cornerEnds, hc, (show H ≠ 0 by linarith), (show h ≠ 0 by linarith)]
  obtain ⟨Jl, hJ⟩ := hB.corner e
  rw [hψ, he] at hJ
  obtain ⟨D, hD⟩ := exists_depth (ε := (1 / 30 : ℝ) ^ 2) (by norm_num)
  refine ⟨Jl, { hJ with tendsto_term := fun s hs => ?_ }⟩
  refine (hJ.tendsto_term s hs).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (Iio_mem_atBot (min D 0))] with w hw
  have hexp : Real.exp (2 * π * w.2) < (1 / 20 : ℝ) ^ 2 :=
    (hD _ (lt_of_lt_of_le hw.2 (min_le_left _ _))).trans_lt (by norm_num)
  have hy := IsHeightMove.movePoint_cornerInv (g := g) hce hw.1 hexp
  obtain ⟨-, -, hsz, -⟩ := cornerInv_below (c : ℝ) hw.1 (lt_of_lt_of_le hw.2 (min_le_right _ _))
  have hlt : |(holoMap (cornerInv (c : ℝ)) w).2 - c| < 1 / 40 :=
    not_le.1 fun h' => (cornerSize_lower h').not_gt (hsz ▸ hexp)
  have hd : deriv g (holoMap (cornerInv (c : ℝ)) w).2 = 1 := by
    rw [EventuallyEq.deriv_eq (f := fun t => t + (g c - c))
      (((continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const hlt).mono fun t ht => hce t (le_of_lt ht)), deriv_add_const, deriv_id'']
  have hk := cornerDeriv_translate (c : ℝ) (g c - c) (holoMap (cornerInv (c : ℝ)) w)
  rw [add_sub_cancel] at hk
  have hpt : (holoMap (cornerInv (g c)) w) =
      ((holoMap (cornerInv (c : ℝ)) w).1, (holoMap (cornerInv (c : ℝ)) w).2 + (g c - c)) := by
    rw [← hy, movePoint, hce _ hlt.le]
  simp only [cornerPullTerm, moveTerm, hd, one_smul, hy]
  rw [hpt, hk]

variable (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)

/-- An operator at the height `H` read at the height `h`. -/
def moveOperator (D : RectangleW d hH →L[ℝ] RectangleE d H) :
    RectangleW d hh →L[ℝ] RectangleE d h :=
  (moveFields hg hh hH).toContinuousLinearMap ∘L D ∘L
    (moveSections hg hh hH).symm.toContinuousLinearMap

/-- The conjugated operator. -/
theorem moveOperator_apply (D : RectangleW d hH →L[ℝ] RectangleE d H) (ξ : RectangleW d hh) :
    moveOperator hg hh hH D ξ = moveFields hg hh hH (D ((moveSections hg hh hH).symm ξ)) :=
  rfl

/-- A conjugate of a Fredholm operator is Fredholm. -/
theorem isFredholm_moveOperator {D : RectangleW d hH →L[ℝ] RectangleE d H} (hD : IsFredholm D) :
    IsFredholm (moveOperator hg hh hH D) :=
  (isFredholm_equiv_comp hD (moveSections hg hh hH).symm (moveFields hg hh hH)).1

/-- **The formula of the conjugation.** -/
theorem coeFn_moveOperator_fieldMap (hA : IsPuncturedTerm fun x => A x - mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, H} : Finset ℝ) x • B x) (ξ : RectangleW d hh) :
    moveOperator hg hh hH (rectangleFieldMap hH A B) ξ =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)]
      fun x =>
        deriv g x.2 • ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 +
          A (movePoint g x) ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 +
          scale ({0, h} : Finset ℝ) x •
            moveTerm g B x ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).1 := by
  set η := (moveSections hg hh hH).symm ξ with hη
  have e : ξ = moveSections hg hh hH η := by rw [hη, ContinuousLinearEquiv.apply_symm_apply]
  rw [moveOperator_apply, ← hη, coe_moveFields, e, coe_moveSections]
  filter_upwards [coeFn_moveTarget hg hh hH (rectangleFieldMap hH A B η),
    ae_movePoint hg hh hH (coeFn_rectangleFieldMap hA hB η),
    coeFn_moveJets hg hh hH (η : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))]
    with x h₁ h₂ h₃
  have hs : unscale ({0, H} : Finset ℝ) (movePoint g x) * scale ({0, H} : Finset ℝ)
      (movePoint g x) = 1 := by
    rw [mul_comm]
    exact (scale_spec _ _).2.2
  rw [h₁, h₂, h₃]
  simp only [moveRatio, moveTerm, map_smul, smul_apply, smul_add, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_ <;> refine congrArg (· • _) ?_
  · ring
  · linear_combination scale ({0, h} : Finset ℝ) x * deriv g x.2 * hs

/-- The conjugate of the operator of a potential. -/
theorem coeFn_moveOperator_modelMap (hB : IsRectanglePotential H φ B) (ξ : RectangleW d hh) :
    moveOperator hg hh hH (rectangleModelMap hH B) ξ =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)]
      fun x =>
        deriv g x.2 • ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 +
          Complex.I • ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 +
          scale ({0, h} : Finset ℝ) x •
            moveTerm g B x ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).1 := by
  have hA : IsPuncturedTerm (d := d) fun _ : ℝ × ℝ => mulI d - mulI d :=
    ⟨continuousOn_const, ‖mulI d - mulI d‖, fun _ _ => le_rfl⟩
  have e : rectangleFieldMap hH (fun _ => mulI d) B = rectangleModelMap hH B := by
    refine ContinuousLinearMap.ext fun η => Lp.ext ?_
    rw [rectangleModelMap, dif_pos (hB.isPuncturedTerm hH)]
    filter_upwards [coeFn_rectangleFieldMap hA (hB.isPuncturedTerm hH) η,
      coeFn_puncturedOperator (hB.isPuncturedTerm hH) (isSpaced_pair hH) η] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  filter_upwards [coeFn_moveOperator_fieldMap hg hh hH hA (hB.isPuncturedTerm hH) ξ] with x hx
  rw [← e]
  exact hx

/-- Conjugations compose. -/
theorem moveOperator_comp (hf : IsHeightMove H L f) (hL : 1 / 5 ≤ L)
    (D : RectangleW d hL →L[ℝ] RectangleE d L) :
    moveOperator hg hh hH (moveOperator hf hH hL D) = moveOperator (hg.comp hf) hh hL D := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [moveOperator_apply, moveOperator_apply, moveOperator_apply, coe_moveFields, coe_moveFields,
    coe_moveFields, moveTarget_comp (hg := hg) (hh := hh) (hH := hH) hf hL]
  refine congrArg (fun η => moveTarget (hg.comp hf) hh hL (D η)) ?_
  refine (moveSections (hg.comp hf) hh hL).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [coe_moveSections, ← moveJets_comp (hg := hg) (hh := hh) (hH := hH) hf hL, ← coe_moveSections hf hH hL,
    ContinuousLinearEquiv.apply_symm_apply, ← coe_moveSections hg hh hH,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Two moves to one height have their segment among the moves to it. -/
theorem IsHeightMove.segment (hg₁ : IsHeightMove h H g) (hg₂ : IsHeightMove h H g') {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : IsHeightMove h H fun t => (1 - σ) * g t + σ * g' t := by
  have := hg₁.combination hg₂ (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  rwa [show (1 - σ) * H + σ * H = H by ring] at this

/-- The values of a combination of right-hand sides. -/
theorem coeFn_smul_add (u v : RectangleE d h) (a b : ℝ) :
    (a • u + b • v : RectangleE d h) =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      a • u x + b • v x := by
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
    with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply]

/-- **The conjugates of potentials at all heights form a convex set.** -/
theorem exists_moveOperator_combination (hg' : IsHeightMove h H' g') (hH' : 1 / 5 ≤ H')
    (hB : IsRectanglePotential H φ B) (hB' : IsRectanglePotential H' φ B') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ (hK : 1 / 5 ≤ a * H + b * H') (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      IsRectanglePotential (a * H + b * H') φ C ∧
      moveOperator (hg.combination hg' ha hb hab) hh hK (rectangleModelMap hK C) =
        a • moveOperator hg hh hH (rectangleModelMap hH B) +
          b • moveOperator hg' hh hH' (rectangleModelMap hH' B') := by
  have hK : 1 / 5 ≤ a * H + b * H' := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  have hk := hg.combination hg' ha hb hab
  set k := fun t => a * g t + b * g' t
  set Q := a • moveTerm g B + b • moveTerm g' B'
  have hQ : IsRectanglePotential h φ Q := convex_isRectanglePotential h φ
    (isRectanglePotential_moveTerm hg hh hH hB) (isRectanglePotential_moveTerm hg' hh hH' hB')
    ha hb hab
  have hC := isRectanglePotential_moveTerm hk.inverse hK hh hQ
  refine ⟨hK, _, hC, ContinuousLinearMap.ext fun ξ => Lp.ext ?_⟩
  rw [add_apply, smul_apply, smul_apply]
  filter_upwards [coeFn_moveOperator_modelMap hk hh hK hC ξ,
    coeFn_moveOperator_modelMap hg hh hH hB ξ, coeFn_moveOperator_modelMap hg' hh hH' hB' ξ,
    coeFn_smul_add (moveOperator hg hh hH (rectangleModelMap hH B) ξ)
      (moveOperator hg' hh hH' (rectangleModelMap hH' B') ξ) a b]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃, moveTerm_invFun hk,
    show deriv k x.2 = a * deriv g x.2 + b * deriv g' x.2 from
      (((hg.hasDerivAt x.2).const_mul a).fun_add ((hg'.hasDerivAt x.2).const_mul b)).deriv]
  simp only [Q, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  obtain rfl : b = 1 - a := by linarith
  module

/-- **Close fields have close conjugates.** -/
theorem norm_moveOperator_fieldMap_sub_le (hg' : IsHeightMove h H' g') (hH' : 1 / 5 ≤ H')
    (hA : IsPuncturedTerm fun x => A x - mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, H} : Finset ℝ) x • B x)
    (hB' : IsPuncturedTerm fun x => scale ({0, H'} : Finset ℝ) x • B' x) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ interior strip, |deriv g x.2 - deriv g' x.2| ≤ ε ∧
      ‖A (movePoint g x) - A' (movePoint g' x)‖ ≤ ε ∧
      scale ({0, h} : Finset ℝ) x * ‖moveTerm g B x - moveTerm g' B' x‖ ≤ ε) :
    ‖moveOperator hg hh hH (rectangleFieldMap hH A B) -
      moveOperator hg' hh hH' (rectangleFieldMap hH' A' B')‖ ≤ 3 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (ξ :
    Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (moveOperator hg hh hH (rectangleFieldMap hH A B) ξ)
      (moveOperator hg' hh hH' (rectangleFieldMap hH' A' B') ξ),
    coeFn_moveOperator_fieldMap hg hh hH hA hB ξ,
    coeFn_moveOperator_fieldMap hg' hh hH' hA' hB' ξ, ae_mem_interior ({0, h} : Finset ℝ)]
    with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← sub_smul,
    ← sub_apply, ← sub_apply]
  set j := ((ξ : Lp (Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x)
  obtain ⟨hd, ha, hb⟩ := hclose x hx
  have hj₀ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj₁ : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  refine (norm_add₃_le).trans ((add_le_add (b := ε * ‖j‖ + ε * ‖j‖) (d := ε * ‖j‖)
    (add_le_add ?_ ?_) ?_).trans_eq (by ring))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hd hj₁ (norm_nonneg _) hε
  · exact ((A (movePoint g x) - A' (movePoint g' x)).le_opNorm _).trans
      (mul_le_mul ha hj₂ (norm_nonneg _) hε)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_spec _ x).1]
    refine (mul_le_mul_of_nonneg_left ((moveTerm g B x - moveTerm g' B' x).le_opNorm _)
      (scale_spec _ x).1.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hb hj₀ (norm_nonneg _) hε

end FloerTheory.RectangleSigns

end
