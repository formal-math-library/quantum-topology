/-
The sign of gluing at a long neck does not depend on the length.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovingBlocks
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.StretchMove
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign
import Canon.Lemmas.FloerTheory.RectangleSigns.PushAppend

/-!
# The sign of gluing at all lengths

An orientation of the potentials at all heights that moves respect has one sign of gluing at all
long necks: stretching the middle of a neck joins the glued operators of nearby lengths by a path
of operators that stay patched from the same pieces, and the borders of the windows are carried to
themselves.  So the system of orientations can be chosen with the sign one.

## Main results

* `FloerTheory.RectangleSigns.exists_isNeckSign_const`: one sign for all lengths.
* `FloerTheory.RectangleSigns.exists_neckSignSystem_one`: systems with the sign one.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleModelSign
  IsTriangleStaticPotential IsTriangleFraming SignFunction triangleModelMap triangleSpaces
  triangleSectionSubmodule triangleTargetSubmodule exists_equiv_of_isFraming)
open HeegaardFloer (StripBorder)
open ContinuousLinearMap (IsFredholm)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Patched blocks, given by inserted vectors of bordered pieces with bounded inverses, frame the
whole. -/
theorem isFraming_insertedBlocks {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace W] [CompleteSpace E]
    {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η : ℝ}
    (hP : P.IsPatched L L₁ L₂ c η) (hL : IsFredholm L) {m n m' n' : ℕ} {e v : Fin m → Y}
    {e' v' : Fin m' → Y'} {ℓ : Fin n → X →L[ℝ] ℝ} {ℓ' : Fin n' → X' →L[ℝ] ℝ}
    (hb : P.IsBlock e ℓ (fun j => P.cutE (v j)) (fun i => (ℓ i).comp P.resW) η)
    (hb' : P.swap.IsBlock e' ℓ' (fun j => P.cutE' (v' j)) (fun i => (ℓ' i).comp P.resW') η)
    {M : Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n') (Fin m') ℝ}
    (q : (X × (Fin m → ℝ)) ≃L[ℝ] Y × (Fin n → ℝ))
    (q' : (X' × (Fin m' → ℝ)) ≃L[ℝ] Y' × (Fin n' → ℝ))
    (hq : ∀ x, q x = bordered L₁ e ℓ M x) (hq' : ∀ x, q' x = bordered L₂ e' ℓ' M' x) {M₀ : ℝ}
    (hn : ‖q.symm.toContinuousLinearMap‖ ≤ M₀) (hn' : ‖q'.symm.toContinuousLinearMap‖ ≤ M₀)
    (hη : 0 ≤ η) (hsmall : 2 * c * M₀ * (1 + (m : ℝ) + m') * η ≤ 1 / 2) :
    ((pushBorder P.cutE P.resW v ℓ M).append
      (pushBorder P.cutE' P.resW' v' ℓ' M')).IsFraming L ⊤ ⊤ (boundedForms W) :=
  Patching.isFraming_append (banachRealisation W E) (banachRealisation_realises L) hL hP
    (pushBorder P.cutE P.resW v ℓ M) (pushBorder P.cutE' P.resW' v' ℓ' M') (fun _ => trivial)
    (fun _ => trivial) (fun i => ⟨(ℓ i).comp P.resW, rfl⟩)
    (fun i => ⟨(ℓ' i).comp P.resW', rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) hb hb' q q' hq hq' hn
    hn' hη hη
    ((show 2 * c * M₀ * (η + ((m : ℝ) + m') * η) =
      2 * c * M₀ * (1 + (m : ℝ) + m') * η by ring).trans_le hsmall)

/-- Finitely many values on the triangle are nearly values of bounded height. -/
theorem exists_shortened {n : ℕ} (e : Fin n → TriangleE d) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ r : ℝ in atTop, ∃ v : Fin n → TriangleE d, ∀ j, ‖v j - e j‖ ≤ θ ∧
      ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → v j y = 0 := by
  choose u hu hue using fun j => GLUA.exists_tail four_ne_top (e j)
    (A := fun r => {t : ℝ | r < |t|}) (fun r => measurableSet_lt measurable_const measurable_abs)
    fun t => (eventually_gt_atTop |t|).mono fun r hr => by simpa using hr.le
  filter_upwards [eventually_all.2 fun j =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (hu j)).eventually_le_const hθ] with r hr
  refine ⟨fun j => e j - u j r, fun j => ⟨by simpa using hr j, ?_⟩⟩
  filter_upwards [Lp.coeFn_sub (e j) (u j r), hue j r] with y h₁ h₂ hy
  rw [h₁, Pi.sub_apply, h₂ hy, sub_self]

section Step

variable {a b m c e : Fin d → ℝ} {R : ℝ} {s₁ s₂ : SignFunction d}
  {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- Eventually the stretched operators are patched from the pieces up to every error, with one
bound that also bounds the maps of the neck. -/
theorem exists_isPatched_stretched (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (k₁ : IsTriangleStaticPotential a b m R S₁)
    (k₂ : IsTriangleStaticPotential m c e R S₂) :
    ∃ C, 1 ≤ C ∧
      (∀ T : NeckLength, ‖(trianglePatching d T).cutE‖ ≤ C ∧ ‖(trianglePatching d T).cutE'‖ ≤ C) ∧
      ∀ ε > 0, ∀ᶠ T : NeckLength in atTop, ∀ T' : NeckLength, ∀ hTT : T ≤ T', (T' : ℝ) ≤ T + 1 →
        (trianglePatching d T).IsPatched
          (moveOperator (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
            (rectangleModelMap (neckHeight_le T') (gluedPotential T' S₁ S₂)))
          (triangleModelMap d S₁) (triangleModelMap d S₂) C ε := by
  obtain ⟨-, C₀, hC₀⟩ := isGluedPotential_gluedPotential hS₁ hS₂ k₁ k₂
  obtain ⟨c₀, hc₀, hb⟩ := exists_norm_neck_le d 4 (C := fun _ => ({0} : Finset ℝ))
    fun _ => isSpaced_zero
  obtain ⟨K, hK₀, hK⟩ := exists_norm_moveOperator_glued_sub_le k₁ k₂ fun T hT =>
    isRectanglePotential_gluedPotential k₁ k₂ hT hS₁ hS₂
  have hcut : ∀ T : NeckLength,
      ‖(trianglePatching d T).cutE‖ ≤ max C₀ c₀ ∧ ‖(trianglePatching d T).cutE'‖ ≤ max C₀ c₀ :=
    fun T =>
      have h := hb T (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
        (gluePunctures_triangles (T : ℝ))
      ⟨(h false).2.2.1.trans (le_max_right _ _), (h true).2.2.1.trans (le_max_right _ _)⟩
  refine ⟨max C₀ c₀, hc₀.trans (le_max_right _ _), hcut, fun ε hε => ?_⟩
  have hC : 0 ≤ max C₀ c₀ := zero_le_one.trans (hc₀.trans (le_max_right _ _))
  filter_upwards [hC₀ (ε / 2) (half_pos hε),
    tendsto_neckLength.eventually_ge_atTop (2 * R + 2),
    tendsto_neckLength.eventually_ge_atTop (4 * max C₀ c₀ * K / ε)] with T hp hR hKT T' hTT hT'
  have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
  have hn := hK T T' T hTT le_rfl hR
  rw [moveOperator_eq_self _ (neckMove_self _)] at hn
  have hle : ‖moveOperator (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
      (rectangleModelMap (neckHeight_le T') (gluedPotential T' S₁ S₂)) -
      rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂)‖ ≤ K / T := by
    refine hn.trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [abs_le]
    exact ⟨by linarith [(show (T : ℝ) ≤ T' from hTT)], by linarith⟩
  refine ((isPatched_of_norm_sub_le (isPatched_of_le hp (le_max_left _ _)) (hcut T).1 (hcut T).2
    hle (by rw [sub_self, ContinuousLinearMap.opNorm_zero]; positivity)
    (by rw [sub_self, ContinuousLinearMap.opNorm_zero]; positivity)).mono ?_)
  rw [div_le_iff₀ hε] at hKT
  have : 2 * max C₀ c₀ * (K / T) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hT0]
    linarith
  linarith

/-- The border of two pieces at a neck, with vectors `u`, `u'` and forms `ℓ`, `ℓ'`. -/
def neckBorder (T : NeckLength) {mu nu mu' nu' : ℕ} (u : Fin mu → TriangleE d)
    (u' : Fin mu' → TriangleE d) (ℓ : Fin nu → TriangleW d →L[ℝ] ℝ)
    (ℓ' : Fin nu' → TriangleW d →L[ℝ] ℝ) (M : Matrix (Fin nu) (Fin mu) ℝ)
    (M' : Matrix (Fin nu') (Fin mu') ℝ) : RectangleBorder d (neckHeight_le T) :=
  (pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW u ℓ M).append
    (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW' u' ℓ' M')

/-- Stretches carry borders in the windows to each other. -/
theorem moveBorder_neckBorder {T T' : NeckLength} (hTT : T ≤ T') {r : ℝ} (hr : 4 * r ≤ T)
    {mu nu mu' nu' : ℕ} {u : Fin mu → TriangleE d} {u' : Fin mu' → TriangleE d}
    (hu : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → u j y = 0)
    (hu' : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → u' j y = 0)
    {ℓ : Fin nu → TriangleW d →L[ℝ] ℝ} {ℓ' : Fin nu' → TriangleW d →L[ℝ] ℝ}
    (hℓ : ∀ i, IsSeenWithin r (ℓ i)) (hℓ' : ∀ i, IsSeenWithin r (ℓ' i))
    (M : Matrix (Fin nu) (Fin mu) ℝ) (M' : Matrix (Fin nu') (Fin mu') ℝ) :
    moveBorder (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
        (neckBorder T' u u' ℓ ℓ' M M') = neckBorder T u u' ℓ ℓ' M M' := by
  refine (borderEquiv_push_append (moveBorderEquiv (isHeightMove_neckLength hTT) (neckHeight_le T)
    (neckHeight_le T')) _ _).trans ?_
  show (moveBorder _ _ _ _).append (moveBorder _ _ _ _) = _
  rw [(moveBorder_pushBorder hTT hr hu hℓ M).1, (moveBorder_pushBorder hTT hr hu' hℓ' M').2]
  rfl

/-- **Moved framings of the windows keep their sign.** -/
theorem sgn_neckBorder_stretch (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) (hs : IsRectangleSignSystem ![a, b, c, e] sgn)
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (k₂ : IsTriangleStaticPotential m c e R S₂)
    {T T' : NeckLength} (hTT : T ≤ T') (hR : 2 * R + 2 ≤ (T : ℝ)) {r : ℝ} (hr : 4 * r ≤ T)
    {mu nu mu' nu' : ℕ} {u : Fin mu → TriangleE d} {u' : Fin mu' → TriangleE d}
    (hu : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → u j y = 0)
    (hu' : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → u' j y = 0)
    {ℓ : Fin nu → TriangleW d →L[ℝ] ℝ} {ℓ' : Fin nu' → TriangleW d →L[ℝ] ℝ}
    (hℓ : ∀ i, IsSeenWithin r (ℓ i)) (hℓ' : ∀ i, IsSeenWithin r (ℓ' i))
    (M : Matrix (Fin nu) (Fin mu) ℝ) (M' : Matrix (Fin nu') (Fin mu') ℝ)
    (hfr : ∀ U : NeckLength, ∀ hU : T ≤ U, U ≤ T' →
      IsRectangleFraming (neckBorder T u u' ℓ ℓ' M M')
        (moveOperator (isHeightMove_neckLength hU) (neckHeight_le T) (neckHeight_le U)
          (rectangleModelMap (neckHeight_le U) (gluedPotential U S₁ S₂)))) :
    sgn (2 * (T' : ℝ)) (neckHeight_le T') (gluedPotential T' S₁ S₂)
        (neckBorder T' u u' ℓ ℓ' M M') =
      sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential T S₁ S₂)
        (neckBorder T u u' ℓ ℓ' M M') := by
  have hTT' : (T : ℝ) ≤ T' := hTT
  let P : ℝ → NeckLength := fun τ => ⟨max (T : ℝ) (T + τ * ((T' : ℝ) - T)),
    show (4 : ℝ) < _ from lt_of_lt_of_le T.2 (le_max_left _ _)⟩
  have hPT : ∀ τ, T ≤ P τ := fun τ => show (T : ℝ) ≤ max (T : ℝ) _ from le_max_left _ _
  have hP1 : ∀ τ ∈ Icc (0 : ℝ) 1, P τ ≤ T' := fun τ hτ =>
    show max (T : ℝ) _ ≤ T' from max_le hTT (by nlinarith [hτ.1, hτ.2])
  have e0 : P 0 = T := Subtype.ext (by simp [P])
  have e1 : P 1 = T' := Subtype.ext (by simp [P, hTT'])
  set D : ℝ → RectangleW d (neckHeight_le T) →L[ℝ] RectangleE d (2 * (T : ℝ)) := fun τ =>
    moveOperator (isHeightMove_neckLength (hPT τ)) (neckHeight_le T) (neckHeight_le (P τ))
      (rectangleModelMap (neckHeight_le (P τ)) (gluedPotential (P τ) S₁ S₂))
  have hpot : ∀ τ, IsRectanglePotential (2 * (P τ : ℝ)) ![a, b, c, e]
      (gluedPotential (P τ) S₁ S₂) := fun τ =>
    isRectanglePotential_gluedPotential k₁ k₂ (hR.trans (hPT τ)) hS₁ hS₂
  have hDF : ∀ τ, IsFredholm (D τ) := fun τ => isFredholm_moveOperator _ _ _
    ((hpot τ).isFredholm_index (isGenericEnds_vec ha hb hc he) _).1
  obtain ⟨K, hK₀, hK⟩ := exists_norm_moveOperator_glued_sub_le k₁ k₂ fun U hU =>
    isRectanglePotential_gluedPotential k₁ k₂ hU hS₁ hS₂
  have hDc : ContinuousOn D (Icc 0 1) := by
    have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
    refine (Metric.continuousOn_iff
      (β := RectangleW d (neckHeight_le T) →L[ℝ] RectangleE d (2 * (T : ℝ)))).2 fun τ hτ ε hε => ⟨ε / (K / T * ((T' : ℝ) - T) + 1),
      div_pos hε (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hK₀ hT0.le)
        (sub_nonneg.2 hTT')) one_pos), fun σ hσ hd => ?_⟩
    refine (dist_eq_norm (D σ) (D τ)).trans_lt
      ((hK T (P σ) (P τ) (hPT σ) (hPT τ) hR).trans_lt ?_)
    rw [Real.dist_eq, lt_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hK₀ hT0.le)
      (sub_nonneg.2 hTT')) one_pos)] at hd
    have hPd : |(P σ : ℝ) - P τ| ≤ |σ - τ| * ((T' : ℝ) - T) := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) (sub_nonneg.2 hTT')
      · rw [show (T : ℝ) + σ * ((T' : ℝ) - T) - (T + τ * ((T' : ℝ) - T)) =
          (σ - τ) * ((T' : ℝ) - T) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hTT')]
    nlinarith [mul_le_mul_of_nonneg_left hPd (div_nonneg hK₀ hT0.le), abs_nonneg (σ - τ)]
  have hborder : ∀ τ, moveBorder (isHeightMove_neckLength (hPT τ)) (neckHeight_le T)
      (neckHeight_le (P τ)) (neckBorder (P τ) u u' ℓ ℓ' M M') = neckBorder T u u' ℓ ℓ' M M' :=
    fun τ => moveBorder_neckBorder (hPT τ) hr hu hu' hℓ hℓ' M M'
  have hfr₀ : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming (neckBorder (P τ) u u' ℓ ℓ' M M')
      (rectangleModelMap (neckHeight_le (P τ)) (gluedPotential (P τ) S₁ S₂)) := fun τ hτ =>
    (isRectangleFraming_moveBorder _ _ _).1 (by
      rw [hborder τ]; exact hfr (P τ) (hPT τ) (hP1 τ hτ))
  have key := hs.moved (H := fun τ => 2 * (P τ : ℝ)) (g := fun τ => neckMove T (P τ))
    (B := fun τ => gluedPotential (P τ) S₁ S₂) (neckHeight_le T) (fun τ _ => neckHeight_le (P τ))
    (fun τ _ => isHeightMove_neckLength (hPT τ)) (fun τ _ => hpot τ) (D := D) (fun τ _ => rfl)
    hDc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (b := neckBorder (P 0) u u' ℓ ℓ' M M') (b' := neckBorder (P 1) u u' ℓ ℓ' M M') (σ := 1)
    (hfr₀ 0 (left_mem_Icc.2 zero_le_one)) (hfr₀ 1 (right_mem_Icc.2 zero_le_one))
    (by
      rw [hborder 0, hborder 1]
      exact transportSign_of_framing (banachRealisation _ _)
        (fun τ _ => banachRealisation_realises (D τ)) (fun τ _ => hDF τ) hDc
        fun τ hτ => hfr (P τ) (hPT τ) (hP1 τ hτ))
  rw [one_mul] at key
  have cast : ∀ U U' : NeckLength, U = U' →
      sgn (2 * (U : ℝ)) (neckHeight_le U) (gluedPotential U S₁ S₂)
          (neckBorder U u u' ℓ ℓ' M M') =
        sgn (2 * (U' : ℝ)) (neckHeight_le U') (gluedPotential U' S₁ S₂)
          (neckBorder U' u u' ℓ ℓ' M M') := by
    rintro _ _ rfl
    rfl
  exact ((cast _ _ e1).symm.trans key).trans (cast _ _ e0)

variable {f f' : StripBorder d} {ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ}
  {ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ} {w C : ℝ}

/-- Vectors `u`, `u'` are blocks of those of the framings up to `η`. -/
def IsNeckBlock (T : NeckLength) (η : ℝ) (ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ)
    (ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ) (e₁ u : Fin f.m → TriangleE d)
    (e₂ u' : Fin f'.m → TriangleE d) : Prop :=
  (trianglePatching d T).IsBlock e₁ ℓ (fun j => (trianglePatching d T).cutE (u j))
      (fun i => (ℓ i).comp (trianglePatching d T).resW) η ∧
    (trianglePatching d T).swap.IsBlock e₂ ℓ' (fun j => (trianglePatching d T).cutE' (u' j))
      (fun i => (ℓ' i).comp (trianglePatching d T).resW') η

/-- Fine blocks frame every finely patched operator. -/
theorem exists_isFraming_neckBorder (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (hf : IsTriangleFraming f S₁)
    (hf' : IsTriangleFraming f' S₂)
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hC : 1 ≤ C) :
    ∃ η₁ > 0, ∀ η, 0 < η → η ≤ η₁ → ∀ (T : NeckLength)
      (D : RectangleW d (neckHeight_le T) →L[ℝ] RectangleE d (2 * (T : ℝ))), IsFredholm D →
      (trianglePatching d T).IsPatched D (triangleModelMap d S₁) (triangleModelMap d S₂) C η →
      ∀ u u', IsNeckBlock T η ℓ ℓ' (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) u
          (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) u' →
        IsRectangleFraming (neckBorder T u u' ℓ ℓ' f.M f'.M) D := by
  obtain ⟨q₁, hq₁⟩ := exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm) hf hℓ
  obtain ⟨q₂, hq₂⟩ := exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap hm hc he hS₂)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₂ hm hc he) hf' hℓ'
  set M₀ := ‖(q₁.symm : TriangleE d × (Fin f.n → ℝ) →L[ℝ] TriangleW d × (Fin f.m → ℝ))‖ +
    ‖(q₂.symm : TriangleE d × (Fin f'.n → ℝ) →L[ℝ] TriangleW d × (Fin f'.m → ℝ))‖
  obtain ⟨η₁, hη₁, hsmall⟩ := FarFloer.Signs.exists_pos_forall_mul_lt
    (K := 2 * C * M₀ * (1 + (f.m : ℝ) + f'.m)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨η₁, hη₁, fun η hη hle T D hD hp u u' hu => ?_⟩
  exact isFraming_insertedBlocks (X := TriangleW d) (X' := TriangleW d)
    (W := RectangleW d (neckHeight_le T)) (Y := TriangleE d) (Y' := TriangleE d)
    (E := RectangleE d (2 * (T : ℝ))) (P := trianglePatching d T) (L := D) (M := f.M) (M' := f'.M)
    hp hD hu.1 hu.2 q₁ q₂ hq₁ hq₂ (M₀ := M₀)
    (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))
    (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _)) hη.le (hsmall η hle).le

/-- All fine blocks have one sign. -/
theorem exists_sgn_neckBorder_eq (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (hs : IsRectangleSignSystem ![a, b, c, e] sgn)
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (k₂ : IsTriangleStaticPotential m c e R S₂)
    (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hC : 1 ≤ C) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ T : NeckLength, 2 * R + 2 ≤ (T : ℝ) →
      (trianglePatching d T).IsPatched
          (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂))
          (triangleModelMap d S₁) (triangleModelMap d S₂) C η →
      ∀ u u' v v', IsNeckBlock T η ℓ ℓ' (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) u
          (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) u' →
        IsNeckBlock T η ℓ ℓ' (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) v
          (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) v' →
        sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential T S₁ S₂)
            (neckBorder T v v' ℓ ℓ' f.M f'.M) =
          sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential T S₁ S₂)
            (neckBorder T u u' ℓ ℓ' f.M f'.M) := by
  have hX : CompleteSpace (TriangleW d) :=
    completeSpace_puncturedSections two_lt_four four_ne_top
  have hR₁ := FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁
  have hR₂ := FarFloer.Signs.realises_triangleModelMap hm hc he hS₂
  obtain ⟨η₀, hη₀, hrel⟩ := exists_relSign_append_uniform zero_mem_triangleForms
    zero_mem_triangleForms hR₁ (FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm) hR₂
    (FarFloer.Signs.isFredholm_triangleModelMap hS₂ hm hc he) hf hf hf' hf' hℓ hℓ hℓ' hℓ' C
  obtain ⟨η₁, hη₁, hframe⟩ :=
    exists_isFraming_neckBorder ha hb hm hc he hS₁ hS₂ hf hf' hℓ hℓ' hC
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun η hη hle T hR hp u u' v v' hu hv => ?_⟩
  have hpot := isRectanglePotential_gluedPotential k₁ k₂ hR hS₁ hS₂
  set L := rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂)
  have hF : IsFredholm L :=
    (hpot.isFredholm_index (isGenericEnds_vec ha hb hc he) (neckHeight_le T)).1
  let RT := banachRealisation (RectangleW d (neckHeight_le T)) (RectangleE d (2 * (T : ℝ)))
  have blk : ∀ {u₀ u₀'}, IsNeckBlock T η ℓ ℓ' _ u₀ _ u₀' →
      (trianglePatching d T).IsBorderBlock (triangleSpaces d) RT f.ψ ℓ
          (fun j => (trianglePatching d T).cutE (u₀ j))
          (fun w i => ℓ i ((trianglePatching d T).resW w))
          (fun i => (ℓ i).comp (trianglePatching d T).resW) η ∧
        (trianglePatching d T).swap.IsBorderBlock (triangleSpaces d) RT f'.ψ ℓ'
          (fun j => (trianglePatching d T).cutE' (u₀' j))
          (fun w i => ℓ' i ((trianglePatching d T).resW' w))
          (fun i => (ℓ' i).comp (trianglePatching d T).resW') η := fun h =>
    ⟨⟨hf.1, fun _ => trivial, fun i => ⟨(ℓ i).comp (trianglePatching d T).resW, rfl⟩,
        fun _ _ => rfl, h.1⟩,
      ⟨hf'.1, fun _ => trivial, fun i => ⟨(ℓ' i).comp (trianglePatching d T).resW', rfl⟩,
        fun _ _ => rfl, h.2⟩⟩
  have hr := hrel _ _ _ _ ⊤ ⊤ _ RT ⟨0, rfl⟩ (trianglePatching d T) (⇑L) L η η
    (banachRealisation_realises _) hF hp hη.le (hle.trans (min_le_left _ _)) hη.le
    (hle.trans (min_le_left _ _)) _ _ _ _ _ _ _ _ _ _ _ _ (blk hu).1 (blk hv).1 (blk hu).2
    (blk hv).2
  erw [relSign_self hf (triangleSectionSubmodule d).zero_mem (triangleTargetSubmodule d).zero_mem hR₁.isLinearMap.map_zero,
    relSign_self hf' (triangleSectionSubmodule d).zero_mem
      (triangleTargetSubmodule d).zero_mem hR₂.isLinearMap.map_zero] at hr
  rw [show (-1 : ℤ) ^ ((f.m + f.m) * (f'.m + f'.n)) = 1 from
      Even.neg_one_pow ((show Even (f.m + f.m) from ⟨f.m, rfl⟩).mul_right _), one_mul, one_mul] at hr
  rw [(hs.model _ (neckHeight_le T)).mul_relSign _ (neckBorder T u u' ℓ ℓ' f.M f'.M)
    (neckBorder T v v' ℓ ℓ' f.M f'.M) hpot
    (hframe η hη (hle.trans (min_le_right _ _)) T L hF hp u u' hu)
    (hframe η hη (hle.trans (min_le_right _ _)) T L hF hp v v' hv)]
  exact (congrArg _ (show relSign _ _ _ _ (neckBorder T u u' ℓ ℓ' f.M f'.M)
    (neckBorder T v v' ℓ ℓ' f.M f'.M) = 1 from hr)).trans (mul_one _)

/-- **The value of gluing is the same at nearby lengths.** -/
theorem exists_neckValue_step (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (hs : IsRectangleSignSystem ![a, b, c, e] sgn)
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (k₂ : IsTriangleStaticPotential m c e R S₂)
    (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hw : ∀ i, IsSeenWithin w (ℓ i)) (hw' : ∀ i, IsSeenWithin w (ℓ' i))
    {v : NeckLength → ℤ} (hv : ∀ T : NeckLength, v T =
      neckValue (trianglePatching d T)
        (sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential T S₁ S₂)) (s₁ S₁) (s₂ S₂) f
        (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
        (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ') :
    ∃ N : ℝ, ∀ T T' : NeckLength, N ≤ T → T ≤ T' → (T' : ℝ) ≤ T + 1 → v T' = v T := by
  set e₁ := fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩
  set e₂ := fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩
  obtain ⟨C, hC, hcut, hP⟩ := exists_isPatched_stretched hS₁ hS₂ k₁ k₂
  obtain ⟨η₀, hη₀, hsign⟩ :=
    exists_sgn_neckBorder_eq ha hb hm hc he hs hS₁ hS₂ k₁ k₂ hf hf' hℓ hℓ' hC
  obtain ⟨η₁, hη₁, hframe⟩ :=
    exists_isFraming_neckBorder ha hb hm hc he hS₁ hS₂ hf hf' hℓ hℓ' hC
  set η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  set θ := η / (2 * (C * C)) with hθdef
  have hθ : 0 < θ := by positivity
  obtain ⟨L, hL⟩ := exists_isBlock_neckPatching (C := fun _ => ({0} : Finset ℝ))
    (fun _ => isSpaced_zero) four_ne_top e₁ e₂ hw hw' (half_pos hη)
  obtain ⟨r, ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩, hwr⟩ := (((exists_shortened e₁ hθ).and
    (exists_shortened e₂ hθ)).and (eventually_ge_atTop w)).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hP η hη)
  refine ⟨max (max (N₀ : ℝ) L) (max (4 * r) (2 * R + 2)), fun T T' hN hTT hT' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hT₀, hTL⟩, hTr, hTR⟩ := hN
  have hblk : ∀ U : NeckLength, T ≤ U →
      (trianglePatching d U).IsPatched
          (rectangleModelMap (neckHeight_le U) (gluedPotential U S₁ S₂))
          (triangleModelMap d S₁) (triangleModelMap d S₂) C η ∧
        IsNeckBlock U η ℓ ℓ' e₁ e₁ e₂ e₂ ∧ IsNeckBlock U η ℓ ℓ' e₁ v₁ e₂ v₂ := fun U hU => by
    have hp := hN₀ U ((show N₀ ≤ T from hT₀).trans hU) U le_rfl (by linarith)
    rw [moveOperator_eq_self _ (neckMove_self _)] at hp
    have h := hL U (hTL.trans hU) (isLongNeck_neckLength U) (isSpaced_pair (neckHeight_le U))
      (gluePunctures_triangles (U : ℝ))
    have hηe : η / 2 + C * (C * θ) = η := by rw [hθdef]; field_simp; ring
    exact ⟨hp, ⟨⟨fun j => (h.1.vec_cut j).trans (by linarith),
        fun j => (h.1.vec_res j).trans (by linarith),
        fun j => (h.1.vec_other j).trans (by linarith), h.1.form_cut, h.1.form_other,
        h.1.form_res⟩, ⟨fun j => (h.2.vec_cut j).trans (by linarith),
        fun j => (h.2.vec_res j).trans (by linarith),
        fun j => (h.2.vec_other j).trans (by linarith), h.2.form_cut, h.2.form_other,
        h.2.form_res⟩⟩,
      hηe ▸ isBlock_of_norm_sub_le hC hp.resE_le h.1 fun j => by
          rw [← map_sub]
          exact ((trianglePatching d U).cutE.le_of_opNorm_le (hcut U).1 _).trans
            (mul_le_mul_of_nonneg_left (hv₁ j).1 (zero_le_one.trans hC)),
      hηe ▸ isBlock_of_norm_sub_le hC hp.swap.resE_le h.2 fun j => by
          rw [← map_sub]
          exact ((trianglePatching d U).cutE'.le_of_opNorm_le (hcut U).2 _).trans
            (mul_le_mul_of_nonneg_left (hv₂ j).1 (zero_le_one.trans hC))⟩
  have hval : ∀ U : NeckLength, T ≤ U → v U =
      sgn (2 * (U : ℝ)) (neckHeight_le U) (gluedPotential U S₁ S₂)
          (neckBorder U v₁ v₂ ℓ ℓ' f.M f'.M) * pieceValue (s₁ S₁) (s₂ S₂) f f' := fun U hU => by
    obtain ⟨hp, he₀, hv₀⟩ := hblk U hU
    rw [hv, hsign η hη (min_le_left _ _) U (hTR.trans hU) hp e₁ e₂ v₁ v₂ he₀ hv₀]
    rfl
  rw [hval T le_rfl, hval T' hTT, sgn_neckBorder_stretch ha hb hc he hs hS₁ hS₂ k₁ k₂ hTT hTR
    hTr (fun j => (hv₁ j).2) (fun j => (hv₂ j).2) (fun i => (hw i).mono hwr)
    (fun i => (hw' i).mono hwr) f.M f'.M fun U hU hU' =>
      hframe η hη (min_le_right _ _) T _ (isFredholm_moveOperator _ _ _
        ((isRectanglePotential_gluedPotential k₁ k₂ (hTR.trans hU) hS₁ hS₂).isFredholm_index
          (isGenericEnds_vec ha hb hc he) _).1)
        (hN₀ T hT₀ U hU ((show (U : ℝ) ≤ T' from hU').trans hT')) v₁ v₂ (hblk T le_rfl).2.2]

/-- **One sign of gluing at all long necks** for orientations that moves respect. -/
theorem exists_isNeckSign_const (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂) (hs : IsRectangleSignSystem ![a, b, c, e] sgn) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      IsNeckSign a b m c e s₁ s₂ (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => k := by
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m c e
  replace k₁ := k₁.mono (le_max_left R₁ R₂)
  replace k₂ := k₂.mono (le_max_right R₁ R₂)
  have hB := isGluedPotential_gluedPotential hS₁ hS₂ k₁ k₂
  obtain ⟨κ, hκ, hsign⟩ := exists_isNeckSign ha hb hm hc he h₁ h₂
    (sgn := fun T => sgn (2 * (T : ℝ)) (neckHeight_le T))
    (fun T => hs.model _ (neckHeight_le T)) hS₁ hS₂ hB
  obtain ⟨f, hf⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨f', hf'⟩ := FarFloer.Signs.exists_isTriangleFraming hm hc he hS₂
  obtain ⟨w, ℓ, hw, hℓ⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf.2.1
  obtain ⟨w', ℓ', hw', hℓ'⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf'.2.1
  replace hw := fun i => (hw i).mono (le_max_left w w')
  replace hw' := fun i => (hw' i).mono (le_max_right w w')
  set v : NeckLength → ℤ := fun T => neckValue (trianglePatching d T)
    (sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential T S₁ S₂)) (s₁ S₁) (s₂ S₂) f
    (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
    (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ'
  have hvκ : ∀ᶠ T : NeckLength in atTop, v T = κ T :=
    hsign S₁ S₂ _ hS₁ hS₂ hB f f' hf hf' ℓ ℓ' _ hℓ hℓ' hw hw'
  obtain ⟨N, hN⟩ := exists_neckValue_step ha hb hm hc he hs hS₁ hS₂ k₁ k₂ hf hf' hℓ hℓ' hw hw'
    (v := v) fun T => rfl
  obtain ⟨T₀, hT₀, hNT⟩ := (hvκ.and (tendsto_neckLength.eventually_ge_atTop N)).exists
  have hall : ∀ (n : ℕ) (T : NeckLength), T₀ ≤ T → (T : ℝ) ≤ T₀ + n → v T = v T₀ := by
    intro n
    induction n with
    | zero =>
      intro T h h'
      rw [le_antisymm h (show (T : ℝ) ≤ T₀ by simpa using h')]
    | succ n ih =>
      intro T h h'
      set U : NeckLength := ⟨max (T₀ : ℝ) ((T : ℝ) - 1),
        show (4 : ℝ) < _ from lt_of_lt_of_le T₀.2 (le_max_left _ _)⟩
      push_cast at h'
      rw [hN U T (hNT.trans (le_max_left _ _)) (show U ≤ T from show max (T₀ : ℝ) _ ≤ T from max_le h (by linarith))
        (by linarith [le_max_right (T₀ : ℝ) ((T : ℝ) - 1)]),
        ih U (show (T₀ : ℝ) ≤ max (T₀ : ℝ) _ from le_max_left _ _) (max_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
          (by linarith))]
  refine ⟨v T₀, hT₀ ▸ hκ T₀, fun S₁' S₂' B' g₁ g₂ g₃ g g' hg hg' ℓg ℓg' u j₁ j₂ j₃ j₄ => ?_⟩
  filter_upwards [hsign S₁' S₂' B' g₁ g₂ g₃ g g' hg hg' ℓg ℓg' u j₁ j₂ j₃ j₄, hvκ,
    eventually_ge_atTop T₀] with T e₁ e₂ hT
  rw [e₁, ← e₂]
  exact hall ⌈(T : ℝ) - T₀⌉₊ T hT (by linarith [Nat.le_ceil ((T : ℝ) - T₀)])

/-- A system of orientations times a sign is one. -/
theorem IsRectangleSignSystem.const_mul {φ : Fin 4 → Fin d → ℝ}
    (hs : IsRectangleSignSystem φ sgn) {μ : ℤ} (hμ : μ = 1 ∨ μ = -1) :
    IsRectangleSignSystem φ fun H hH B f => μ * sgn H hH B f where
  model H hH := (hs.model H hH).const_mul hμ
  moved hh _ hH _ hg _ _ hB hD hc h0 h1 _ _ _ hb hb' hσ := by
    rw [hs.moved hh hH hg hB hD hc h0 h1 hb hb' hσ]
    ring

/-- **Systems of orientations with the sign of gluing one.** -/
theorem exists_neckSignSystem_one (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂) :
    ∃ sgn, IsRectangleSignSystem (d := d) ![a, b, c, e] sgn ∧
      IsNeckSign a b m c e s₁ s₂ (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1 := by
  obtain ⟨sgn, hs⟩ := exists_rectangleSignSystem (isGenericEnds_vec ha hb hc he)
  obtain ⟨k, hk, hsign⟩ := exists_isNeckSign_const ha hb hm hc he h₁ h₂ hs
  refine ⟨_, hs.const_mul hk, fun S₁ S₂ B g₁ g₂ g₃ g g' hg hg' ℓg ℓg' u j₁ j₂ j₃ j₄ => ?_⟩
  filter_upwards [hsign S₁ S₂ B g₁ g₂ g₃ g g' hg hg' ℓg ℓg' u j₁ j₂ j₃ j₄] with T e₁
  simp only [neckValue, mul_assoc] at e₁ ⊢
  rw [e₁]
  rcases hk with h | h <;> simp [h]

end Step

end FloerTheory.RectangleSigns

end
