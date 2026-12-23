/-
One sign for the turn at all heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.PulledBorder
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndMove

/-!
# Orientations of turned normal forms

The orientations of the normal forms of the turned ends, read through the turn, are orientations of
the normal forms of the ends, so they differ from given ones by one sign at each pair of dual
heights.  This sign is one for all heights: on families moved to the least height a framing by
inner vectors and test forms stays a framing, and so do its pulled borders, which vary norm
continuously.

## Main results

* `FloerTheory.RectangleSigns.isRectangleModelSign_turned`: the pulled orientation is one.
* `FloerTheory.RectangleSigns.exists_turn_sign_eq_mul`: **one sign for all heights**.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open HeegaardFloer (strip)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ} {φ : Fin 4 → Fin d → ℝ}

/-- **The orientations of the turned normal forms, read through the turn.** -/
theorem isRectangleModelSign_turned {hh : 1 / 5 ≤ k} {hh' : 1 / 5 ≤ dualHeight k}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hs : IsRectangleModelSign hh (turnedEnds φ) s) :
    IsRectangleModelSign hh' φ fun B f => s (turnedPotential k B) (turnBorder hh hh' f) := by
  set P := turnSections (d := d) hh hh'
  set Q := turnTarget (d := d) (pos_of_fifth_le hh)
  have hp : ∀ B, IsRectanglePotential (dualHeight k) φ B →
      IsRectanglePotential k (turnedEnds φ) (turnedPotential k B) :=
    fun B hB => isRectanglePotential_turned (pos_of_fifth_le hh) hB
  refine ⟨fun B f hB hf => hs.eq_one_or _ _ (hp B hB) ((isRectangleFraming_turnBorder hB).2 hf),
    fun B f g hB hf hg => ?_, fun B f g σ hB hc hf hg hσ => ?_⟩
  · have key := hs.mul_relSign _ (turnBorder hh hh' f) (turnBorder hh hh' g) (hp B hB)
      ((isRectangleFraming_turnBorder hB).2 hf) ((isRectangleFraming_turnBorder hB).2 hg)
    refine key.trans (congrArg (_ * ·) ?_)
    exact (operatorEquiv P Q).relSign_push (fun u => rectangleModelMap_turned hB u)
      (fun _ _ _ _ => trivial) trivial f g
  · let D' : ℝ → RectangleW d hh →L[ℝ] RectangleE d k := fun τ =>
      (Q.toContinuousLinearMap ∘L rectangleModelMap hh' (B τ)) ∘L P.symm.toContinuousLinearMap
    have hD : ∀ τ ∈ Icc (0 : ℝ) 1,
        rectangleModelMap hh (turnedPotential k (B τ)) = D' τ := fun τ hτ =>
      ContinuousLinearMap.ext fun u => by
        have e := rectangleModelMap_turned (hh := hh) (hB τ hτ) (P.symm u)
        rw [ContinuousLinearEquiv.apply_symm_apply] at e
        exact e
    have hD'c : ContinuousOn D' (Icc 0 1) :=
      (continuousOn_const.clm_comp hc).clm_comp continuousOn_const
    refine hs.transport (fun τ => turnedPotential k (B τ)) _ _ σ (fun τ hτ => hp _ (hB τ hτ))
      (hD'c.congr hD) ((isRectangleFraming_turnBorder (hB 0 (left_mem_Icc.2 zero_le_one))).2 hf)
      ((isRectangleFraming_turnBorder (hB 1 (right_mem_Icc.2 zero_le_one))).2 hg) ?_
    refine transportSign_congr (D := fun τ => ⇑(D' τ))
      (fun τ hτ u _ => by rw [hD τ hτ]) ?_
    refine (operatorEquiv P Q).transportSign_push (fun _ _ _ _ => trivial) trivial
      (fun τ u => ?_) hσ
    show Q (rectangleModelMap hh' (B τ) (P.symm (P u))) = Q (rectangleModelMap hh' (B τ) u)
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The potential `C` of the least height at the dual of the height `k`. -/
private def dualPotential (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℝ) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  moveTerm (unstretch (dualHeight k)) C

/-- The member of the family is a potential, with the turned one. -/
private theorem isRectanglePotential_dualPotential {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hC : IsRectanglePotential (1 / 5) φ C) (hk : k ∈ turnRange) :
    IsRectanglePotential (dualHeight k) φ (dualPotential C k) ∧
      IsRectanglePotential k (turnedEnds φ) (turnedPotential k (dualPotential C k)) := by
  obtain ⟨hk', hH⟩ := mem_turnRange_iff.1 hk
  have h := isRectanglePotential_moveTerm (isHeightMove_stretch_unstretch hH).2 hH le_rfl hC
  exact ⟨h, isRectanglePotential_turned (pos_of_fifth_le hk') h⟩

variable {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operators of the two families, moved to the least height, vary norm continuously. -/
private theorem exists_movedFamilies (hC : IsRectanglePotential (1 / 5) φ C) :
    ∃ (D D' : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5)),
      ContinuousOn D turnRange ∧ ContinuousOn D' turnRange ∧
      ∀ k (hk : k ∈ turnRange),
        D k = moveOperator (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1 le_rfl
          (mem_turnRange_iff.1 hk).2
          (rectangleModelMap (mem_turnRange_iff.1 hk).2 (dualPotential C k)) ∧
        D' k = moveOperator (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
          (rectangleModelMap hk.1 (turnedPotential k (dualPotential C k))) := by
  classical
  let D : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5) := fun k =>
    if hk : k ∈ turnRange then
      moveOperator (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1 le_rfl
        (mem_turnRange_iff.1 hk).2
        (rectangleModelMap (mem_turnRange_iff.1 hk).2 (dualPotential C k)) else 0
  let D' : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5) := fun k =>
    if hk : k ∈ turnRange then moveOperator (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
      (rectangleModelMap hk.1 (turnedPotential k (dualPotential C k))) else 0
  have hD : ∀ k (hk : k ∈ turnRange),
      D k = moveOperator (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1 le_rfl
        (mem_turnRange_iff.1 hk).2
        (rectangleModelMap (mem_turnRange_iff.1 hk).2 (dualPotential C k)) := fun k hk => dif_pos hk
  have hD' : ∀ k (hk : k ∈ turnRange),
      D' k = moveOperator (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
        (rectangleModelMap hk.1 (turnedPotential k (dualPotential C k))) := fun k hk => dif_pos hk
  refine ⟨D, D', ?_, ?_, fun k hk => ⟨hD k hk, hD' k hk⟩⟩
  · refine continuousOn_moveOperator_stretch (H := dualHeight) (B := dualPotential C)
      (fun k hk => (mem_turnRange_iff.1 hk).2) continuousOn_dualHeight_turnRange
      (fun k hk => (isRectanglePotential_dualPotential hC hk).1) (fun k₀ hk₀ ε hε => ?_) hD
    filter_upwards [self_mem_nhdsWithin] with k hk x _
    have e : ∀ k ∈ turnRange, moveTerm (stretch (dualHeight k)) (dualPotential C k) = C :=
      fun k hk => moveTerm_invFun
        (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1
    rw [e k hk, e k₀ hk₀, sub_self, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact hε.le
  · exact continuousOn_moveOperator_stretch (H := fun k => k)
      (B := fun k => turnedPotential k (dualPotential C k))
      (fun k hk => hk.1) continuousOn_id
      (fun k hk => (isRectanglePotential_dualPotential hC hk).2)
      (fun k₀ hk₀ ε hε => eventually_turnedMember_close hC hk₀ hε) hD'

variable {sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- A framing of the least height, read at the dual height. -/
private def dualFraming (hk : k ∈ turnRange) (b : RectangleBorder d (le_refl (1 / 5 : ℝ))) :
    RectangleBorder d (mem_turnRange_iff.1 hk).2 :=
  moveBorder (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
    (mem_turnRange_iff.1 hk).2 le_rfl b

/-- It moves back to the framing. -/
private theorem moveBorder_dualFraming (hk : k ∈ turnRange)
    (b : RectangleBorder d (le_refl (1 / 5 : ℝ))) :
    moveBorder (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1 le_rfl
      (mem_turnRange_iff.1 hk).2 (dualFraming hk b) = b :=
  (moveBorder_inverse (hh := le_rfl) (hH := (mem_turnRange_iff.1 hk).2)
    (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1).1 b

variable (hC : IsRectanglePotential (1 / 5) φ C) (hφ : IsGenericEnds φ)
  {b : RectangleBorder d (le_refl (1 / 5 : ℝ))}
include hC

/-- A framing of the moved operator is one of the operator at the dual height and of the turned
one. -/
private theorem framings_of_moved (hk : k ∈ turnRange)
    (hb : IsRectangleFraming b
      (moveOperator (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).1 le_rfl
        (mem_turnRange_iff.1 hk).2
        (rectangleModelMap (mem_turnRange_iff.1 hk).2 (dualPotential C k)))) :
    IsRectangleFraming (dualFraming hk b)
        (rectangleModelMap (mem_turnRange_iff.1 hk).2 (dualPotential C k)) ∧
      IsRectangleFraming (turnBorder hk.1 (mem_turnRange_iff.1 hk).2 (dualFraming hk b))
        (rectangleModelMap hk.1 (turnedPotential k (dualPotential C k))) := by
  rw [← moveBorder_dualFraming hk b] at hb
  have h := (isRectangleFraming_moveBorder _ le_rfl (mem_turnRange_iff.1 hk).2).1 hb
  exact ⟨h, (isRectangleFraming_turnBorder (isRectanglePotential_dualPotential hC hk).1).2 h⟩

omit hC
include hφ

/-- **One sign for the turn at all heights.**  Orientations at all heights of the normal forms of
the ends and of the turned ends differ along the turn by one sign. -/
theorem exists_turn_sign_eq_mul (hsys : IsRectangleSignSystem φ sgn)
    {sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
    (hsys' : IsRectangleSignSystem (turnedEnds φ) sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (k : ℝ) (hh : 1 / 5 ≤ k) (hh' : 1 / 5 ≤ dualHeight k)
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : RectangleBorder d hh'),
      IsRectanglePotential (dualHeight k) φ B →
      IsRectangleFraming f (rectangleModelMap hh' B) →
      sgn' k hh (turnedPotential k B) (turnBorder hh hh' f) =
        η * sgn (dualHeight k) hh' B f := by
  classical
  by_cases hne : ∃ C, IsRectanglePotential (d := d) (1 / 5) φ C
  swap
  · exact ⟨1, Or.inl rfl, fun k _ hh' B f hB _ => absurd ⟨moveTerm (stretch (dualHeight k)) B,
      isRectanglePotential_moveTerm (isHeightMove_stretch_unstretch hh').1 le_rfl hh' hB⟩ hne⟩
  obtain ⟨C, hC⟩ := hne
  have hex : ∀ k (hk : k ∈ turnRange), ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ B f,
      IsRectanglePotential (dualHeight k) φ B →
      IsRectangleFraming f (rectangleModelMap (mem_turnRange_iff.1 hk).2 B) →
      sgn' k hk.1 (turnedPotential k B) (turnBorder hk.1 (mem_turnRange_iff.1 hk).2 f) =
        η * sgn (dualHeight k) (mem_turnRange_iff.1 hk).2 B f := fun k hk =>
    IsRectangleModelSign.exists_eq_mul hφ (hsys.model _ _)
      (isRectangleModelSign_turned (hsys'.model k hk.1))
  choose η₀ hη₀ heq using hex
  let η : ℝ → ℤ := fun k => if hk : k ∈ turnRange then η₀ k hk else 1
  have hη : ∀ k (hk : k ∈ turnRange), η k = η₀ k hk := fun k hk => dif_pos hk
  obtain ⟨D, D', hDc, hD'c, hDD⟩ := exists_movedFamilies hC
  have hF : ∀ k ∈ turnRange, IsFredholm (D k) := fun k hk => by
    rw [(hDD k hk).1]
    exact isFredholm_moveOperator _ _ _
      ((isRectanglePotential_dualPotential hC hk).1.isFredholm_index hφ _).1
  have hloc : ∀ k₀ ∈ turnRange, ∀ᶠ k in 𝓝[turnRange] k₀, η k = η k₀ := by
    intro k₀ hk₀
    obtain ⟨b, hb, hψ, hQ⟩ := exists_innerFraming (hF k₀ hk₀)
    have hev : ∀ᶠ k in 𝓝[turnRange] k₀, IsRectangleFraming b (D k) :=
      (banachRealisation _ _).eventually_isFraming (Dp := fun k => ⇑(D k)) (Lp := D)
        (fun _ _ => banachRealisation_realises _) hF hDc hk₀ hb
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun k₁ hk₁ => ?_⟩
    set K : ℝ → ℝ := fun τ => (1 - τ) * k₀ + τ * k₁ with hKdef
    have hKm : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ Metric.ball k₀ δ ∩ turnRange := fun τ hτ =>
      ((convex_ball k₀ δ).inter (convex_Icc _ _)) ⟨Metric.mem_ball_self hδ, hk₀⟩ hk₁
        (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    have hK0 : K 0 = k₀ := by simp [hKdef]
    have hK1 : K 1 = k₁ := by simp [hKdef]
    have hKc : ContinuousOn K (Icc 0 1) := by
      rw [hKdef]
      fun_prop
    have h0 := (hKm 0 (left_mem_Icc.2 zero_le_one)).2
    have h1 := (hKm 1 (right_mem_Icc.2 zero_le_one)).2
    have hbK : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming b (D (K τ)) :=
      fun τ hτ => hball (hKm τ hτ)
    have hfr := fun τ hτ => framings_of_moved hC (hKm τ hτ).2
      ((hDD _ (hKm τ hτ).2).1 ▸ hbK τ hτ)
    obtain ⟨e, m, he, hm, hp⟩ := exists_pulledBorder_paths hψ hQ
    choose ℓ _ hℓQ using hQ
    have a := hsys.sign_varying_path hφ (H := dualHeight) (fun k hk => (mem_turnRange_iff.1 hk).2)
      (fun k hk => (isRectanglePotential_dualPotential hC hk).1) hDc (fun k hk => (hDD k hk).1) hKc
      (fun τ hτ => (hKm τ hτ).2) (f := fun k hk => dualFraming hk b) (M := b.M)
      (e := fun _ => b.ψ) (ℓ := fun _ => ℓ) continuousOn_const continuousOn_const
      (fun k hk => by
        rw [moveBorder_dualFraming hk b, show (fun u i => ℓ i u) = b.Q from
          funext fun u => funext fun i => (hℓQ i u).symm]
        rfl)
      (fun τ hτ => (hfr τ hτ).1) h0 h1
    have a' := hsys'.sign_varying_path (isGenericEnds_turnedEnds hφ) (H := fun k => k)
      (fun k hk => hk.1) (fun k hk => (isRectanglePotential_dualPotential hC hk).2) hD'c
      (fun k hk => (hDD k hk).2) hKc (fun τ hτ => (hKm τ hτ).2)
      (f := fun k hk => turnBorder hk.1 (mem_turnRange_iff.1 hk).2 (dualFraming hk b)) (M := b.M)
      (e := e) (ℓ := m) he hm hp (fun τ hτ => (hfr τ hτ).2) h0 h1
    have f₀ := (hfr 0 (left_mem_Icc.2 zero_le_one)).1
    have f₁ := (hfr 1 (right_mem_Icc.2 zero_le_one)).1
    have p₀ := (isRectanglePotential_dualPotential hC h0).1
    rw [heq _ h1 _ _ (isRectanglePotential_dualPotential hC h1).1 f₁, heq _ h0 _ _ p₀ f₀, a] at a'
    have e : η (K 1) = η (K 0) := by
      rw [hη _ h1, hη _ h0]
      rcases (hsys.model _ _).eq_one_or _ _ p₀ f₀ with hv | hv <;> rw [hv] at a' <;> omega
    rw [hK0, hK1] at e
    exact e
  have hc : ContinuousOn η turnRange := fun k₀ hk₀ =>
    continuousWithinAt_const.congr_of_eventuallyEq (hloc k₀ hk₀) rfl
  have h15 : (1 / 5 : ℝ) ∈ turnRange := mem_turnRange_iff.2 ⟨le_rfl, by
    have e : Real.exp (-Real.log 2) ≤ Real.exp (-(π * (1 / 5))) :=
      Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9, Real.pi_lt_d2])
    rw [Real.exp_neg, Real.exp_log two_pos] at e
    have h : Real.exp (-(π * dualHeight (1 / 5))) ≤ Real.exp (-(π * (1 / 5))) := by
      rw [exp_neg_dualHeight (by norm_num)]
      linarith
    nlinarith [Real.exp_le_exp.1 h, Real.pi_pos]⟩
  refine ⟨η (1 / 5), by rw [hη _ h15]; exact hη₀ _ h15, fun k hh hh' B f hB hf => ?_⟩
  have hk : k ∈ turnRange := mem_turnRange_iff.2 ⟨hh, hh'⟩
  rw [isPreconnected_Icc.constant hc h15 hk, hη k hk]
  exact heq k hk B f hB hf

end FloerTheory.RectangleSigns

end
