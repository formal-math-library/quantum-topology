/-
Borders of the least height under the moved turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TestBorders
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFamily

/-!
# Pulled borders

A border of the least height, read at the dual of a height, turned and read back, is a border of
the least height again.  Its vectors and forms are those of the border at the moved turned points,
so for inner vectors and test forms they vary norm continuously with the height.  The operators of
potentials moved to the least height vary norm continuously when the scaled moved terms do.

## Main definitions

* `FloerTheory.RectangleSigns.turnBorder`: the turn on borders.
* `FloerTheory.RectangleSigns.pulledBorder`: the pulled border.

## Main results

* `FloerTheory.RectangleSigns.isRectangleFraming_turnBorder`: turned framings are framings.
* `FloerTheory.RectangleSigns.exists_pulledBorder_paths`: **pulled test borders vary continuously**.
* `FloerTheory.RectangleSigns.continuousOn_moveOperator_stretch`: moved operators.
* `FloerTheory.RectangleSigns.IsRectangleSignSystem.sign_varying_path`: **signs along a path of
  heights**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.Gauge (mulI)
open FloerAnalysis.TR (openStrip_subset_strip)
open ContinuousLinearMap (IsFredholm)
open Complex (equivRealProdCLM)
open FarTopology.InstantonClosed (BorderEquiv)
open HeegaardFloer (strip)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ} {φ : Fin 4 → Fin d → ℝ}

/-- The turn on borders, for the structure `i`. -/
def turnBorder (hh : 1 / 5 ≤ k) (hh' : 1 / 5 ≤ dualHeight k) (b : RectangleBorder d hh') :
    RectangleBorder d hh :=
  (operatorEquiv (turnSections hh hh') (turnTarget (pos_of_fifth_le hh))).push b

/-- Turned framings are framings of the turned potential. -/
theorem isRectangleFraming_turnBorder {hh : 1 / 5 ≤ k} {hh' : 1 / 5 ≤ dualHeight k}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential (dualHeight k) φ B) {b : RectangleBorder d hh'} :
    IsRectangleFraming (turnBorder hh hh' b) (rectangleModelMap hh (turnedPotential k B)) ↔
      IsRectangleFraming b (rectangleModelMap hh' B) :=
  (operatorEquiv (turnSections hh hh') (turnTarget (pos_of_fifth_le hh))).isFraming_push_iff
    (fun u => rectangleModelMap_turned hB u) b

/-- The scaled values of moved right-hand sides. -/
theorem coeFn_moveFields_scaled {h H : ℝ} {g : ℝ → ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}
    (hg : IsHeightMove h H g) {v : RectangleE d H} {G : ℝ × ℝ → Fin d → ℂ}
    (hv : v =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => scale ({0, H} : Finset ℝ) x • G x) :
    moveFields hg hh hH v =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      scale ({0, h} : Finset ℝ) x • deriv g x.2 • G (movePoint g x) := by
  rw [coe_moveFields]
  filter_upwards [coeFn_moveTarget hg hh hH v, ae_movePoint hg hh hH hv] with x h₁ h₂
  rw [h₁, h₂, moveRatio, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  linear_combination scale ({0, h} : Finset ℝ) x * deriv g x.2 *
    (scale_spec ({0, H} : Finset ℝ) (movePoint g x)).2.2

/-- The scaled values of right-hand sides read through a change of variable, for the structure
`i`. -/
theorem coeFn_changeFields_mulI_scaled {C C' : Finset ℝ} {T T' : ℂ → ℂ}
    (hT : IsWeightChange C C' T T') {v : Lp (Fin d → ℂ) 4 (puncturedMeasure C')}
    {G : ℝ × ℝ → Fin d → ℂ} (hv : v =ᵐ[puncturedMeasure C'] fun x => scale C' x • G x) :
    changeFields hT (A := fun _ => mulI d) (mulI_field_props d).1 v =ᵐ[puncturedMeasure C]
      fun x => scale C x • conj (T' (equivRealProdCLM.symm x)) • G (holoMap T x) := by
  filter_upwards [coeFn_changeFields hT (A := fun _ => mulI d) (mulI_field_props d).1 v,
    hT.ae_comp hv] with x h₁ h₂
  rw [h₁, h₂]
  have hσ := (scale_spec C' (holoMap T x)).2.2
  ext i
  simp only [conjAction_apply, changeFactor, Gauge.mulI_apply, Pi.sub_apply, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, mul_zero, zero_mul, sub_zero, zero_add,
    add_zero, zero_sub, one_mul]
  set a := (T' (equivRealProdCLM.symm x)).re
  set c := (T' (equivRealProdCLM.symm x)).im
  set z := G (holoMap T x) i
  set s := scale C x
  constructor
  · linear_combination (s * (a * z.re + c * z.im)) * hσ
  · linear_combination (s * (a * z.im - c * z.re)) * hσ

/-- The scaled values of turned right-hand sides. -/
theorem coeFn_turnTarget_scaled (hk : 0 < k) {v : RectangleE d (dualHeight k)}
    {G : ℝ × ℝ → Fin d → ℂ}
    (hv : v =ᵐ[puncturedMeasure ({0, dualHeight k} : Finset ℝ)] fun x =>
      scale ({0, dualHeight k} : Finset ℝ) x • G x) :
    turnTarget hk v =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
      scale ({0, k} : Finset ℝ) x •
        conj (turnDeriv k (equivRealProdCLM.symm x)) • G (holoMap (turnStrip k) x) := by
  rw [turnTarget, turnFields, ContinuousLinearEquiv.equivOfInverse_apply]
  exact coeFn_changeFields_mulI_scaled (isWeightChange_turnStrip hk) hv

/-- A border of the least height, read at the dual height, turned and read back. -/
def pulledBorder {k : ℝ} (hk : k ∈ turnRange) (b : RectangleBorder d (le_refl (1 / 5 : ℝ))) :
    RectangleBorder d (le_refl (1 / 5 : ℝ)) :=
  moveBorder (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
    (turnBorder hk.1 (mem_turnRange_iff.1 hk).2
      (moveBorder (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
        (mem_turnRange_iff.1 hk).2 le_rfl b))

/-- Borders carried along three times, componentwise. -/
theorem push_push_push {U₁ T₁ U₂ T₂ U₃ T₃ U₄ T₄ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup T₁] [Module ℝ T₁] [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂]
    [AddCommGroup U₃] [Module ℝ U₃] [AddCommGroup T₃] [Module ℝ T₃] [AddCommGroup U₄] [Module ℝ U₄]
    [AddCommGroup T₄] [Module ℝ T₄] {A₁ : Set U₁} {B₁ : Set T₁} {Q₁ : Set (U₁ → ℝ)} {A₂ : Set U₂}
    {B₂ : Set T₂} {Q₂ : Set (U₂ → ℝ)} {A₃ : Set U₃} {B₃ : Set T₃} {Q₃ : Set (U₃ → ℝ)}
    {A₄ : Set U₄} {B₄ : Set T₄} {Q₄ : Set (U₄ → ℝ)} (C₁ : BorderEquiv A₁ B₁ Q₁ A₂ B₂ Q₂)
    (C₂ : BorderEquiv A₂ B₂ Q₂ A₃ B₃ Q₃) (C₃ : BorderEquiv A₃ B₃ Q₃ A₄ B₄ Q₄)
    (b : Border U₁ T₁) :
    C₃.push (C₂.push (C₁.push b)) = ⟨b.m, b.n, fun j => C₃.rhs (C₂.rhs (C₁.rhs (b.ψ j))),
      fun u => b.Q (C₁.unknown.symm (C₂.unknown.symm (C₃.unknown.symm u))), b.M⟩ :=
  rfl

/-- The parts of a pulled border. -/
theorem pulledBorder_eq (hk : k ∈ turnRange) (b : RectangleBorder d (le_refl (1 / 5 : ℝ))) :
    pulledBorder hk b = ⟨b.m, b.n,
      fun j => moveFields (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
        (turnTarget (pos_of_fifth_le hk.1)
          (moveFields (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
            (mem_turnRange_iff.1 hk).2 le_rfl (b.ψ j))),
      fun u => b.Q ((moveSections (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
          (mem_turnRange_iff.1 hk).2 le_rfl).symm
        ((turnSections hk.1 (mem_turnRange_iff.1 hk).2).symm
          ((moveSections (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1).symm u))), b.M⟩ := by
  rw [pulledBorder, moveBorder, moveBorder, turnBorder, push_push_push]
  rfl

/-- The vectors of a pulled border. -/
theorem pulledBorder_vector (hk : k ∈ turnRange) {v : RectangleE d (1 / 5)}
    {G : ℝ × ℝ → Fin d → ℂ}
    (hG : v =ᵐ[puncturedMeasure ({0, 1 / 5} : Finset ℝ)] fun x =>
      scale ({0, 1 / 5} : Finset ℝ) x • G x) :
    moveFields (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
        (turnTarget (pos_of_fifth_le hk.1)
          (moveFields (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
            (mem_turnRange_iff.1 hk).2 le_rfl v))
      =ᵐ[puncturedMeasure ({0, 1 / 5} : Finset ℝ)] fun x =>
      scale ({0, 1 / 5} : Finset ℝ) x • turnRate₀ (k, x) • G (turnPoint (k, x)) := by
  obtain ⟨hk', hH⟩ := mem_turnRange_iff.1 hk
  have h₁ := coeFn_moveFields_scaled (hh := hH) (hH := le_rfl)
    (isHeightMove_stretch_unstretch hH).2 hG
  have h₂ := coeFn_turnTarget_scaled (pos_of_fifth_le hk') h₁
  have h₃ := coeFn_moveFields_scaled (hh := le_rfl) (hH := hk')
    (isHeightMove_stretch_unstretch hk').1 h₂
  refine h₃.trans (Eventually.of_forall fun x => ?_)
  ext i
  simp [turnRate₀, turnPoint]
  exact Or.inl (by ring)

/-- The sections of a pulled border are read at the inverse moved turn. -/
theorem pulledBorder_form (hk : k ∈ turnRange) (u : RectangleW d (le_refl (1 / 5 : ℝ)))
    {y : ℝ × ℝ} (hy : y ∈ openStrip) :
    rep ((moveSections (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
          (mem_turnRange_iff.1 hk).2 le_rfl).symm
        ((turnSections hk.1 (mem_turnRange_iff.1 hk).2).symm
          ((moveSections (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1).symm u))) y =
      rep u (turnInverse (k, y)) := by
  obtain ⟨hk', hH⟩ := mem_turnRange_iff.1 hk
  obtain ⟨hs, hu⟩ := isHeightMove_stretch_unstretch hH
  have hinv : Function.invFun (unstretch (dualHeight k)) = stretch (dualHeight k) :=
    funext fun t => hu.strictMono.injective ((hu.apply_invFun t).trans (hs.invFun_apply t).symm)
  rw [rep_moveSections_symm, hinv]
  set η := (moveSections (isHeightMove_stretch_unstretch hk').1 le_rfl hk').symm u
  set y' := movePoint (stretch (dualHeight k)) y
  have hy' : y' ∈ openStrip := ⟨hy.1, trivial⟩
  have hz : equivRealProdCLM.symm y' ∈ complexStrip :=
    mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hy')
  have hx : holoMap (turnBack k) y' ∈ openStrip := mapsTo_holoMap mapsTo_turnBack hy'
  have he : holoMap (turnStrip k) (holoMap (turnBack k) y') = y' := by
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, turnStrip_turnBack hz,
      ContinuousLinearEquiv.apply_symm_apply]
  have key := rep_turnSections (hh := hk') (hh' := hH) ((turnSections hk' hH).symm η)
    (openStrip_subset_puncturedStrip hx)
  rw [ContinuousLinearEquiv.apply_symm_apply, he] at key
  refine key.symm.trans ?_
  simp only [η]
  rw [rep_moveSections_symm]
  rfl

/-- **Pulled inner vectors and test forms vary continuously.** -/
theorem exists_pulledBorder_paths {b : RectangleBorder d (le_refl (1 / 5 : ℝ))}
    (hψ : ∀ j, IsInnerVector (1 / 5) (b.ψ j))
    (hQ : ∀ i, ∃ ℓ, IsTestForm (le_refl (1 / 5 : ℝ)) ℓ ∧ ∀ u, b.Q u i = ℓ u) :
    ∃ (e : ℝ → Fin b.m → RectangleE d (1 / 5))
      (m : ℝ → Fin b.n → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] ℝ),
      ContinuousOn e turnRange ∧ ContinuousOn m turnRange ∧
      ∀ k (hk : k ∈ turnRange),
        pulledBorder hk b = ⟨b.m, b.n, e k, fun u i => m k i u, b.M⟩ := by
  classical
  choose ℓ hℓ hℓQ using hQ
  have hsub : turnRange ×ˢ openStrip ⊆
      turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ) :=
    prod_mono le_rfl openStrip_subset_puncturedStrip
  have hinvm : MapsTo turnInverse (turnRange ×ˢ openStrip) openStrip := fun p hp =>
    (turnPoint_openStrip hp.1 hp.2).2.1
  let e : ℝ → Fin b.m → RectangleE d (1 / 5) := fun k j =>
    if hk : k ∈ turnRange then moveFields (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
      (turnTarget (pos_of_fifth_le hk.1)
        (moveFields (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
          (mem_turnRange_iff.1 hk).2 le_rfl (b.ψ j))) else 0
  let m : ℝ → Fin b.n → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] ℝ := fun k i =>
    if hk : k ∈ turnRange then (ℓ i).comp
      ((moveSections (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
          (mem_turnRange_iff.1 hk).2 le_rfl).symm.toContinuousLinearMap.comp
        ((turnSections hk.1 (mem_turnRange_iff.1 hk).2).symm.toContinuousLinearMap.comp
          (moveSections (isHeightMove_stretch_unstretch hk.1).1 le_rfl
            hk.1).symm.toContinuousLinearMap)) else 0
  refine ⟨e, m, continuousOn_pi.2 fun j => ?_, continuousOn_pi.2 fun i => ?_, fun k hk => ?_⟩
  · obtain ⟨G, hG, hGc, hGs, hv⟩ := hψ j
    obtain ⟨⟨hp, -⟩, hr⟩ := continuousOn_turnPoint
    refine continuousOn_pulledVector (Φ := turnPoint) (Θ := turnInverse) (ρ := turnRate₀)
      isCompact_Icc (hp.mono hsub) continuousOn_turnInverse hinvm
      (fun k hk x hx => (turnPoint_openStrip hk hx).2.2) (hr.mono hsub) hG hGc hGs fun k hk => ?_
    rw [show e k j = _ from dif_pos hk]
    exact pulledBorder_vector hk hv
  · obtain ⟨κ, hκ, hκc, hκe⟩ := hℓ i
    refine continuousOn_pulledForm (Θ := turnInverse) hκ hκc continuousOn_turnInverse hinvm
      fun k hk ξ => ?_
    rw [show m k i = _ from dif_pos hk, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hκe]
    refine integral_congr_ae ?_
    rw [← restrict_openStrip]
    filter_upwards [ae_restrict_mem isOpen_openStrip.measurableSet] with y hy
    exact congrArg (κ y) (pulledBorder_form hk ξ hy)
  · have h₁ : e k = fun j => moveFields (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1
        (turnTarget (pos_of_fifth_le hk.1)
          (moveFields (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
            (mem_turnRange_iff.1 hk).2 le_rfl (b.ψ j))) := funext fun j => dif_pos hk
    have h₂ : (fun u i => m k i u) = fun u =>
        b.Q ((moveSections (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hk).2).2
            (mem_turnRange_iff.1 hk).2 le_rfl).symm
          ((turnSections hk.1 (mem_turnRange_iff.1 hk).2).symm
            ((moveSections (isHeightMove_stretch_unstretch hk.1).1 le_rfl hk.1).symm u))) :=
      funext fun u => funext fun i => by
        rw [show m k i = _ from dif_pos hk, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hℓQ]
        rfl
    rw [pulledBorder_eq hk b, h₁, h₂]

/-- **Operators moved to the least height** are norm continuous when their scaled terms are. -/
theorem continuousOn_moveOperator_stretch {U : Set ℝ} {H : ℝ → ℝ}
    (hH : ∀ k ∈ U, 1 / 5 ≤ H k) (hHc : ContinuousOn H U)
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ k ∈ U, IsRectanglePotential (H k) φ (B k))
    (hclose : ∀ k₀ ∈ U, ∀ ε > 0, ∀ᶠ k in 𝓝[U] k₀, ∀ x ∈ interior strip,
      scale ({0, 1 / 5} : Finset ℝ) x *
        ‖moveTerm (stretch (H k)) (B k) x - moveTerm (stretch (H k₀)) (B k₀) x‖ ≤ ε)
    {L : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5)}
    (hL : ∀ k (hk : k ∈ U), L k = moveOperator (isHeightMove_stretch_unstretch (hH k hk)).1
      le_rfl (hH k hk) (rectangleModelMap (hH k hk) (B k))) : ContinuousOn L U := by
  have hA : IsPuncturedTerm (d := d) fun _ : ℝ × ℝ => mulI d - mulI d := (mulI_field_props d).1
  obtain ⟨P, hP⟩ := (isHeightMove_stretch_unstretch
    (show (1 / 5 : ℝ) ≤ 1 / 5 + 1 by norm_num)).1.exists_deriv_le
  obtain ⟨P', hP', hspeed⟩ : ∃ P', 0 ≤ P' ∧
      ∀ K K' t, |deriv (stretch K) t - deriv (stretch K') t| ≤ |K - K'| * P' := by
    refine ⟨|P| + 1, by positivity, fun K K' t => ?_⟩
    have h1 := hP t
    have h0 := (isHeightMove_stretch_unstretch
      (show (1 / 5 : ℝ) ≤ 1 / 5 + 1 by norm_num)).1.deriv_pos t
    rw [deriv_stretch] at h1 h0
    rw [deriv_stretch, deriv_stretch, show ∀ a b c : ℝ, 1 +
        (a - 1 / 5) * c - (1 + (b - 1 / 5) * c) =
      (a - b) * c from fun a b c => by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      linarith [le_abs_self P, abs_nonneg P]
  intro k₀ hk₀
  refine (Metric.tendsto_nhds
    (α := RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5))).2 fun ε hε => ?_
  have hd : ∀ᶠ k in 𝓝[U] k₀, |H k - H k₀| * P' ≤ ε / 4 := by
    have := (((hHc k₀ hk₀).tendsto.sub_const (H k₀)).abs.mul_const P')
    rw [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (eventually_le_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hd, hclose k₀ hk₀ (ε / 4) (by positivity)]
    with k hk hdk hBk
  refine lt_of_le_of_lt ((dist_eq_norm (L k) (L k₀)).trans_le ?_)
    (show 3 * (ε / 4) < ε by linarith)
  rw [hL k hk, hL k₀ hk₀, ← rectangleFieldMap_mulI (hH k hk) (B k)
      ((hB k hk).isPuncturedTerm (hH k hk)),
    ← rectangleFieldMap_mulI (hH k₀ hk₀) (B k₀) ((hB k₀ hk₀).isPuncturedTerm (hH k₀ hk₀))]
  exact norm_moveOperator_fieldMap_sub_le (isHeightMove_stretch_unstretch (hH k hk)).1 le_rfl
    (hH k hk) (isHeightMove_stretch_unstretch (hH k₀ hk₀)).1 (hH k₀ hk₀) hA hA
    ((hB k hk).isPuncturedTerm (hH k hk))
    ((hB k₀ hk₀).isPuncturedTerm (hH k₀ hk₀)) (by positivity) fun x hxi =>
      ⟨(hspeed _ _ _).trans hdk, by rw [sub_self, ContinuousLinearMap.opNorm_zero]; positivity,
        hBk x hxi⟩

variable {sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **Signs along a path of heights.**  Borders which, moved to the least height, vary norm
continuously and stay framings have one sign along the path. -/
theorem IsRectangleSignSystem.sign_varying_path (hsys : IsRectangleSignSystem φ sgn)
    (hφ : IsGenericEnds φ) {U : Set ℝ} {H : ℝ → ℝ} (hH : ∀ k ∈ U, 1 / 5 ≤ H k)
    {P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hP : ∀ k ∈ U, IsRectanglePotential (H k) φ (P k))
    {L : ℝ → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] RectangleE d (1 / 5)}
    (hLc : ContinuousOn L U)
    (hL : ∀ k (hk : k ∈ U), L k = moveOperator (isHeightMove_stretch_unstretch (hH k hk)).1
      le_rfl (hH k hk) (rectangleModelMap (hH k hk) (P k)))
    {K : ℝ → ℝ} (hKc : ContinuousOn K (Icc 0 1)) (hKm : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ U)
    {f : ∀ k (hk : k ∈ U), RectangleBorder d (hH k hk)} {m n : ℕ}
    {M : Matrix (Fin n) (Fin m) ℝ} {e : ℝ → Fin m → RectangleE d (1 / 5)}
    {ℓ : ℝ → Fin n → RectangleW d (le_refl (1 / 5 : ℝ)) →L[ℝ] ℝ}
    (hec : ContinuousOn e U) (hℓc : ContinuousOn ℓ U)
    (hf : ∀ k (hk : k ∈ U), moveBorder (isHeightMove_stretch_unstretch (hH k hk)).1 le_rfl
      (hH k hk) (f k hk) = ⟨m, n, e k, fun u i => ℓ k i u, M⟩)
    (hfr : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      IsRectangleFraming (f (K τ) (hKm τ hτ))
        (rectangleModelMap (hH _ (hKm τ hτ)) (P (K τ))))
    (h0 : K 0 ∈ U) (h1 : K 1 ∈ U) :
    sgn (H (K 1)) (hH _ h1) (P (K 1)) (f (K 1) h1) =
      sgn (H (K 0)) (hH _ h0) (P (K 0)) (f (K 0) h0) := by
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hLK : ContinuousOn (fun τ => L (K τ)) (Icc 0 1) := hLc.comp hKc hKm
  have key := hsys.moved (h := 1 / 5) le_rfl (H := fun τ => H (K τ))
    (fun τ hτ => hH _ (hKm τ hτ)) (g := fun τ => stretch (H (K τ)))
    (fun τ hτ => (isHeightMove_stretch_unstretch (hH _ (hKm τ hτ))).1)
    (B := fun τ => P (K τ)) (D := fun τ => L (K τ))
    (fun τ hτ => hP _ (hKm τ hτ)) (fun τ hτ => hL _ (hKm τ hτ)) hLK e0 e1
    (b := f (K 0) h0) (b' := f (K 1) h1) (σ := 1) (hfr 0 e0) (hfr 1 e1) (by
      rw [hf _ h0, hf _ h1]
      exact (banachRealisation _ _).transportSign_of_varying (Dt := fun τ => ⇑(L (K τ)))
        (Lt := fun τ => L (K τ)) (ψ := fun τ => e (K τ)) (Q := fun τ u i => ℓ (K τ) i u)
        (M := fun _ => M) (eψ := fun τ => e (K τ)) (ℓ := fun τ => ℓ (K τ))
        (fun _ _ => banachRealisation_realises _)
        (fun τ hτ => by
          rw [hL _ (hKm τ hτ)]
          exact isFredholm_moveOperator _ _ _
            ((hP _ (hKm τ hτ)).isFredholm_index hφ _).1)
        hLK
        (fun τ hτ => by
          rw [← hf _ (hKm τ hτ), hL _ (hKm τ hτ)]
          exact (isRectangleFraming_moveBorder _ _ _).2 (hfr τ hτ))
        (fun _ _ _ _ => rfl) (hec.comp hKc hKm) (fun _ _ _ _ => rfl) (hℓc.comp hKc hKm)
        continuousOn_const)
  rwa [one_mul] at key

end FloerTheory.RectangleSigns

end
