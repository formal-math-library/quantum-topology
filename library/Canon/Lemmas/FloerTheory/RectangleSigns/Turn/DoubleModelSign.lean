/-
One sign for the double turn at all heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleFamily
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.PulledBorder
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndMove

/-!
# Orientations of doubly turned normal forms

A border read at the least height and turned twice varies norm continuously with the height.  So
the sign between the
orientations of the ends and of the ends turned twice, one at each height at least a fifth by
`FloerTheory.RectangleSigns.IsRectangleModelSign.doubleTurned`, is locally constant, hence one for
all heights.

## Main results

* `FloerTheory.RectangleSigns.exists_doubleTurn_sign_eq_mul`: **one sign for all heights**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.Gauge (mulI)
open FloerAnalysis.TR (openStrip_subset_strip)
open FarTopology.InstantonClosed (BorderEquiv)
open ContinuousLinearMap (IsFredholm)
open Complex (equivRealProdCLM)
open HeegaardFloer (strip)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {φ : Fin 4 → Fin d → ℝ}
  {sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

variable {H : ℝ}

/-- The scaled values of doubly turned right-hand sides. -/
theorem coeFn_doubleTarget_scaled (hH : 0 < H) {v : RectangleE d H} {G : ℝ × ℝ → Fin d → ℂ}
    (hv : v =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      scale ({0, H} : Finset ℝ) x • G x) :
    doubleTarget hH v =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      scale ({0, H} : Finset ℝ) x •
        conj (doubleDeriv H (equivRealProdCLM.symm x)) • G (holoMap (doubleTurn H) x) := by
  rw [doubleTarget, doubleFields, ContinuousLinearEquiv.equivOfInverse_apply]
  exact coeFn_changeFields_mulI_scaled (isWeightChange_doubleTurn hH) hv

/-- **Doubly pulled inner vectors and test forms vary continuously** on a compact set of
heights. -/
private theorem exists_doublePulled_paths {U : Set ℝ} (hUc : IsCompact U) (hU : ∀ H ∈ U, 1 / 5 ≤ H)
    {b : RectangleBorder d (le_refl (1 / 5 : ℝ))}
    (hψ : ∀ j, IsInnerVector (1 / 5) (b.ψ j))
    (hQ : ∀ i, ∃ ℓ, IsTestForm (le_refl (1 / 5 : ℝ)) ℓ ∧ ∀ u, b.Q u i = ℓ u) :
    ∃ (e : ℝ → Fin b.m → RectangleE d (1 / 5))
      (m : ℝ → Fin b.n → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] ℝ),
      ContinuousOn e U ∧ ContinuousOn m U ∧
      ∀ H (hH : H ∈ U),
        moveBorder (isHeightMove_stretch_unstretch (hU H hH)).1 le_rfl (hU H hH)
          ((operatorEquiv (doubleSections (hU H hH))
            (doubleTarget (pos_of_fifth_le (hU H hH)))).push
            (moveBorder (isHeightMove_stretch_unstretch (hU H hH)).2 (hU H hH) le_rfl b)) =
          ⟨b.m, b.n, e H, fun u i => m H i u, b.M⟩ := by
  classical
  choose ℓ hℓ hℓQ using hQ
  have hsub : U ×ˢ openStrip ⊆ Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ) :=
    prod_mono hU openStrip_subset_puncturedStrip
  have hmaps : MapsTo doublePoint (U ×ˢ openStrip) openStrip := fun p hp =>
    (doublePoint_openStrip (hU p.1 hp.1) hp.2).1
  obtain ⟨⟨hp, -⟩, hr⟩ := continuousOn_doublePoint
  let e : ℝ → Fin b.m → RectangleE d (1 / 5) := fun H j =>
    if hH : H ∈ U then moveFields (isHeightMove_stretch_unstretch (hU H hH)).1 le_rfl (hU H hH)
      (doubleTarget (pos_of_fifth_le (hU H hH))
        (moveFields (isHeightMove_stretch_unstretch (hU H hH)).2 (hU H hH) le_rfl (b.ψ j))) else 0
  let m : ℝ → Fin b.n → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] ℝ := fun H i =>
    if hH : H ∈ U then (ℓ i).comp
      ((moveSections (isHeightMove_stretch_unstretch (hU H hH)).2 (hU H hH)
          le_rfl).symm.toContinuousLinearMap.comp
        ((doubleSections (hU H hH)).symm.toContinuousLinearMap.comp
          (moveSections (isHeightMove_stretch_unstretch (hU H hH)).1 le_rfl
            (hU H hH)).symm.toContinuousLinearMap)) else 0
  refine ⟨e, m, continuousOn_pi.2 fun j => ?_, continuousOn_pi.2 fun i => ?_, fun H hH => ?_⟩
  · obtain ⟨G, hG, hGc, hGs, hv⟩ := hψ j
    refine continuousOn_pulledVector (Φ := doublePoint) (Θ := doublePoint) (ρ := doubleRate₀)
      hUc (hp.mono hsub) (hp.mono hsub) hmaps
      (fun H hH x hx => (doublePoint_openStrip (hU H hH) hx).2) (hr.mono hsub) hG hGc hGs
      fun H hH => ?_
    rw [show e H j = _ from dif_pos hH]
    obtain ⟨hs, hu⟩ := isHeightMove_stretch_unstretch (hU H hH)
    have h₁ := coeFn_moveFields_scaled (hh := hU H hH) (hH := le_rfl) hu hv
    have h₂ := coeFn_doubleTarget_scaled (pos_of_fifth_le (hU H hH)) h₁
    have h₃ := coeFn_moveFields_scaled (hh := le_rfl) (hH := hU H hH) hs h₂
    refine h₃.trans (Eventually.of_forall fun x => ?_)
    ext l
    simp [doubleRate₀, doublePoint]
    exact Or.inl (by ring)
  · obtain ⟨κ, hκ, hκc, hκe⟩ := hℓ i
    refine continuousOn_pulledForm (Θ := doublePoint) hκ hκc (hp.mono hsub) hmaps
      fun H hH ξ => ?_
    rw [show m H i = _ from dif_pos hH, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hκe]
    refine integral_congr_ae ?_
    rw [← restrict_openStrip]
    filter_upwards [ae_restrict_mem isOpen_openStrip.measurableSet] with y hy
    refine congrArg (κ y) ?_
    obtain ⟨hs, hu⟩ := isHeightMove_stretch_unstretch (hU H hH)
    have hinv : Function.invFun (unstretch H) = stretch H :=
      funext fun t => hu.strictMono.injective ((hu.apply_invFun t).trans (hs.invFun_apply t).symm)
    have hy' : movePoint (stretch H) y ∈ puncturedStrip ({0, H} : Finset ℝ) :=
      openStrip_subset_puncturedStrip ⟨hy.1, trivial⟩
    set η := (moveSections hs le_rfl (hU H hH)).symm ξ
    have hd : rep ((doubleSections (hU H hH)).symm η) (movePoint (stretch H) y) =
        rep η (holoMap (doubleTurn H) (movePoint (stretch H) y)) :=
      (congrArg (fun T : RectangleW d (hU H hH) ≃L[ℝ] RectangleW d (hU H hH) =>
        rep (T η) (movePoint (stretch H) y)) (doubleSections_symm (hU H hH))).trans
          (rep_doubleSections η hy')
    show rep ((moveSections hu (hU H hH) le_rfl).symm ((doubleSections (hU H hH)).symm η)) y = _
    rw [rep_moveSections_symm, hinv]
    refine hd.trans ?_
    simp only [η]
    rw [rep_moveSections_symm]
    rfl
  · have h₁ : e H = fun j => moveFields (isHeightMove_stretch_unstretch
        (hU H hH)).1 le_rfl (hU H hH)
        (doubleTarget (pos_of_fifth_le (hU H hH))
          (moveFields (isHeightMove_stretch_unstretch (hU H hH)).2 (hU H hH) le_rfl (b.ψ j))) :=
      funext fun j => dif_pos hH
    have h₂ : (fun u i => m H i u) = fun u =>
        b.Q ((moveSections (isHeightMove_stretch_unstretch (hU H hH)).2 (hU H hH) le_rfl).symm
          ((doubleSections (hU H hH)).symm
            ((moveSections (isHeightMove_stretch_unstretch (hU H hH)).1 le_rfl
              (hU H hH)).symm u))) :=
      funext fun u => funext fun i => by
        rw [show m H i = _ from dif_pos hH, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hℓQ]
        rfl
    refine Eq.trans ?_ (congrArg₂ (fun E Q =>
      (⟨b.m, b.n, E, Q, b.M⟩ : RectangleBorder d (le_refl (1 / 5 : ℝ)))) h₁ h₂).symm
    rw [moveBorder, moveBorder, push_push_push]
    rfl

/-- **One sign for the double turn at all heights.**  Orientations at all heights of the normal
forms of the ends and of the ends turned twice differ along the double turn by one sign. -/
theorem exists_doubleTurn_sign_eq_mul (hφ : IsGenericEnds φ)
    (hsys : IsRectangleSignSystem φ sgn)
    {sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
    (hsys' : IsRectangleSignSystem (turnedEnds (turnedEnds φ)) sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (H : ℝ) (hh : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : RectangleBorder d hh),
      IsRectanglePotential H φ B → IsRectangleFraming f (rectangleModelMap hh B) →
      sgn' H hh (doublePotential H B)
          ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push f) =
        η * sgn H hh B f := by
  classical
  by_cases hne : ∃ C, IsRectanglePotential (d := d) (1 / 5) φ C
  swap
  · exact ⟨1, Or.inl rfl, fun H hh B f hB _ => absurd ⟨moveTerm (stretch H) B,
      isRectanglePotential_moveTerm (isHeightMove_stretch_unstretch hh).1 le_rfl hh hB⟩ hne⟩
  obtain ⟨C, hC⟩ := hne
  have hφ' : IsGenericEnds (turnedEnds (turnedEnds φ)) :=
    isGenericEnds_turnedEnds (isGenericEnds_turnedEnds hφ)
  have hex : ∀ H (hh : 1 / 5 ≤ H), ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ B f,
      IsRectanglePotential H φ B → IsRectangleFraming f (rectangleModelMap hh B) →
      sgn' H hh (doublePotential H B)
          ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push f) =
        η * sgn H hh B f := fun H hh =>
    IsRectangleModelSign.exists_eq_mul hφ (hsys.model H hh)
      (IsRectangleModelSign.doubleTurned (hsys'.model H hh))
  choose η₀ hη₀ heq using hex
  let η : ℝ → ℤ := fun H => if hh : 1 / 5 ≤ H then η₀ H hh else 1
  have hη : ∀ H (hh : 1 / 5 ≤ H), η H = η₀ H hh := fun H hh => dif_pos hh
  set U : Set ℝ := Ici (1 / 5)
  set P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun H => moveTerm (unstretch H) C with hPdef
  have hP : ∀ H ∈ U, IsRectanglePotential H φ (P H) := fun H hH =>
    isRectanglePotential_moveTerm (isHeightMove_stretch_unstretch (K := H) hH).2 hH le_rfl hC
  have hP' : ∀ H ∈ U,
      IsRectanglePotential H (turnedEnds (turnedEnds φ)) (doublePotential H (P H)) :=
    fun H hH => isRectanglePotential_doublePotential (pos_of_fifth_le hH) (hP H hH)
  let D : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5) := fun H =>
    if hH : H ∈ U then moveOperator (isHeightMove_stretch_unstretch hH).1 le_rfl hH
      (rectangleModelMap hH (P H)) else 0
  let D' : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5) := fun H =>
    if hH : H ∈ U then moveOperator (isHeightMove_stretch_unstretch hH).1 le_rfl hH
      (rectangleModelMap hH (doublePotential H (P H))) else 0
  have hD : ∀ H (hH : H ∈ U), D H = moveOperator (isHeightMove_stretch_unstretch hH).1 le_rfl hH
      (rectangleModelMap hH (P H)) := fun H hH => dif_pos hH
  have hD' : ∀ H (hH : H ∈ U), D' H = moveOperator (isHeightMove_stretch_unstretch hH).1 le_rfl hH
      (rectangleModelMap hH (doublePotential H (P H))) := fun H hH => dif_pos hH
  have hDc : ContinuousOn D U := by
    refine continuousOn_moveOperator_stretch (H := fun H => H) (B := P) (fun H hH => hH)
      continuousOn_id hP (fun H₀ hH₀ ε hε => ?_) hD
    filter_upwards [self_mem_nhdsWithin] with H hH x _
    rw [show moveTerm (stretch H) (P H) = C from
        moveTerm_invFun (isHeightMove_stretch_unstretch (K := H) hH).1,
      show moveTerm (stretch H₀) (P H₀) = C from
        moveTerm_invFun (isHeightMove_stretch_unstretch (K := H₀) hH₀).1,
      sub_self, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact hε.le
  have hD'c : ContinuousOn D' U :=
    continuousOn_moveOperator_stretch (H := fun H => H) (B := fun H => doublePotential H (P H))
      (fun H hH => hH) continuousOn_id hP'
      (fun H₀ hH₀ ε hε => eventually_doubleMember_close hC hH₀ hε) hD'
  have hF : ∀ H ∈ U, IsFredholm (D H) := fun H hH => by
    rw [hD H hH]
    exact isFredholm_moveOperator _ _ _ ((hP H hH).isFredholm_index hφ _).1
  have hloc : ∀ H₀ ∈ U, ∀ᶠ H in 𝓝[U] H₀, η H = η H₀ := by
    intro H₀ hH₀
    obtain ⟨b, hb, hψ, hQ⟩ := exists_innerFraming (hF H₀ hH₀)
    have hev : ∀ᶠ H in 𝓝[U] H₀, IsRectangleFraming b (D H) :=
      (banachRealisation _ _).eventually_isFraming (Dp := fun H => ⇑(D H)) (Lp := D)
        (fun _ _ => banachRealisation_realises _) hF hDc hH₀ hb
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set V : Set ℝ := Icc (1 / 5) (H₀ + 1)
    have hV : V ⊆ U := fun H hH => hH.1
    refine Metric.mem_nhdsWithin_iff.2 ⟨min δ 1, lt_min hδ one_pos, fun H₁ hH₁ => ?_⟩
    have hH₁V : H₁ ∈ V := by
      have h := (Real.dist_eq H₁ H₀).symm.trans_lt (Metric.mem_ball.1 hH₁.1)
      exact ⟨hH₁.2, by linarith [(abs_lt.1 (h.trans_le (min_le_right δ 1))).2]⟩
    set K : ℝ → ℝ := fun τ => (1 - τ) * H₀ + τ * H₁ with hKdef
    have hKV : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ Metric.ball H₀ (min δ 1) ∩ V := fun τ hτ =>
      ((convex_ball H₀ _).inter (convex_Icc _ _))
        ⟨Metric.mem_ball_self (lt_min hδ one_pos), ⟨hH₀, by linarith⟩⟩ ⟨hH₁.1, hH₁V⟩
        (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    have hK0 : K 0 = H₀ := by simp [hKdef]
    have hK1 : K 1 = H₁ := by simp [hKdef]
    have hKc : ContinuousOn K (Icc 0 1) := by
      rw [hKdef]
      fun_prop
    have hKm : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ V := fun τ hτ => (hKV τ hτ).2
    have h0 := hKm 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hKm 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨e, m, he, hm, hem⟩ := exists_doublePulled_paths isCompact_Icc (fun H hH => hH.1) hψ hQ
    have hQ' := hQ
    choose ℓ _ hℓQ using hQ'
    let f : ∀ H (hH : H ∈ V), RectangleBorder d (hV hH) := fun H hH =>
      moveBorder (isHeightMove_stretch_unstretch (hV hH)).2 (hV hH) le_rfl b
    have hback : ∀ H (hH : H ∈ V),
        moveBorder (isHeightMove_stretch_unstretch (hV hH)).1 le_rfl (hV hH) (f H hH) = b :=
      fun H hH => (moveBorder_inverse (hh := le_rfl) (hH := hV hH)
        (isHeightMove_stretch_unstretch (hV hH)).1).1 b
    have hfr : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), IsRectangleFraming (f (K τ) (hKm τ hτ))
        (rectangleModelMap (hV (hKm τ hτ)) (P (K τ))) := fun τ hτ => by
      have hτb : IsRectangleFraming b (D (K τ)) :=
        hball ⟨Metric.ball_subset_ball (min_le_left _ _) (hKV τ hτ).1, hV (hKm τ hτ)⟩
      rw [hD _ (hV (hKm τ hτ)), ← hback _ (hKm τ hτ)] at hτb
      exact (isRectangleFraming_moveBorder _ _ _).1 hτb
    have a := hsys.sign_varying_path hφ (fun H hH => hV hH) (fun H hH => hP H (hV hH))
      (hDc.mono hV) (fun H hH => hD H (hV hH)) hKc hKm (f := f) (M := b.M)
      (e := fun _ => b.ψ) (ℓ := fun _ => ℓ) continuousOn_const continuousOn_const
      (fun H hH => by
        rw [hback H hH, show (fun u i => ℓ i u) = b.Q from
          funext fun u => funext fun i => (hℓQ i u).symm]
        rfl)
      hfr h0 h1
    have a' := hsys'.sign_varying_path hφ' (fun H hH => hV hH) (fun H hH => hP' H (hV hH))
      (hD'c.mono hV) (fun H hH => hD' H (hV hH)) hKc hKm
      (f := fun H hH => (operatorEquiv (doubleSections (hV hH))
        (doubleTarget (pos_of_fifth_le (hV hH)))).push (f H hH))
      he hm hem (fun τ hτ => (isRectangleFraming_doubleTurned (hP _ (hV (hKm τ hτ)))).2 (hfr τ hτ))
      h0 h1
    have p₀ := hP _ (hV h0)
    have f₀ := hfr 0 (left_mem_Icc.2 zero_le_one)
    have f₁ := hfr 1 (right_mem_Icc.2 zero_le_one)
    rw [heq _ (hV h1) _ _ (hP _ (hV h1)) f₁, heq _ (hV h0) _ _ p₀ f₀, a] at a'
    have e' : η (K 1) = η (K 0) := by
      rw [hη _ (hV h1), hη _ (hV h0)]
      rcases (hsys.model _ _).eq_one_or _ _ p₀ f₀ with hv | hv <;> rw [hv] at a' <;> omega
    rw [hK0, hK1] at e'
    exact e'
  have hc : ContinuousOn η U := fun H₀ hH₀ =>
    continuousWithinAt_const.congr_of_eventuallyEq (hloc H₀ hH₀) rfl
  refine ⟨η (1 / 5), by rw [hη _ le_rfl]; exact hη₀ _ le_rfl, fun H hh B f hB hf => ?_⟩
  rw [isPreconnected_Ici.constant hc (mem_Ici.2 le_rfl) (mem_Ici.2 hh), hη H hh]
  exact heq H hh B f hB hf

end FloerTheory.RectangleSigns

end
