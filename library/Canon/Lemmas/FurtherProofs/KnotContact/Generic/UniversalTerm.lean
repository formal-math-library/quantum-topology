/-
The equation of the maps near a given map for all structures of a varied family, at one point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SeriesMap
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedBounds

/-!
# The universal equation at a point

The equation for the structures `vary J (W + ∑ t i μ i)` is affine in the sequence `t`, and linear
in `(1, V, V')`, where `V` and `V'` are the derivatives of the section.  So it is a function with
values in a space of operators, and this function is smooth.  It commutes with the scalings of the
covectors, hence the bounds for its derivatives do not depend on the size of the covectors.

## Main definition

* `KnotContact.universalTerm N J' J W μ a`: the equation for all structures.

## Main result

* `KnotContact.IsVariedFamily.exists_universalTerm`: its bounds.
-/

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily)
open FloerAnalysis (HasUniformDerivBounds)

/-- The equation with given coefficients, as a function of `(1, V, V')`. -/
def equationOf :
    (Vec →L[ℝ] Vec) × (Vec →L[ℝ] Vec) × Vec →L[ℝ] ℝ × Vec × Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => c.1.coprod c.2.1 ∘L ContinuousLinearMap.snd ℝ ℝ (Vec × Vec) +
        (ContinuousLinearMap.fst ℝ ℝ (Vec × Vec)).smulRight c.2.2
      map_add' := fun c c' => ContinuousLinearMap.ext fun v => by
        simp
        module
      map_smul' := fun r c => ContinuousLinearMap.ext fun v => by
        simp
        module }

theorem equationOf_apply (c : (Vec →L[ℝ] Vec) × (Vec →L[ℝ] Vec) × Vec) (V V' : Vec) :
    equationOf c (1, V, V') = c.1 V + c.2.1 V' + c.2.2 :=
  congrArg (c.1 V + c.2.1 V' + ·) (one_smul ℝ c.2.2)

variable {N : Phase → Phase} {J' J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {𝒯 : Set Target} {L : Set Phase}

/-- The coefficients of the varied equation are affine in the field. -/
theorem exists_variedTerms_add (N : Phase → Phase) (J' J : Phase → Phase →L[ℝ] Phase)
    (a : (Phase × Phase × Phase) × ℂ × Vec) :
    ∃ D : (Phase →L[ℝ] Phase) →L[ℝ] (Vec →L[ℝ] Vec) × (Vec →L[ℝ] Vec) × Vec, ∀ W K,
      variedTerms N J' J (W + K) a =
        variedTerms N J' J W a + D (K (nearby N J' a.1.1 a.2.2)) := by
  let E := fderiv ℝ (nearby N J' a.1.1) a.2.2
  let F := fderiv ℝ (fun y => nearby N J' y a.2.2) a.1.1
  let y := nearby N J' a.1.1 a.2.2
  let Q (A : Phase →L[ℝ] Phase) := a.2.1.im • A ∘L J y - a.2.1.re • A
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun A => (E.inverse ∘L (-A) ∘L E, E.inverse ∘L Q A ∘L E,
        E.inverse (Q A (F a.1.2.2) - A (F a.1.2.1)))
      map_add' := fun A B => ?_
      map_smul' := fun c A => ?_ }, fun W K => ?_⟩
  · refine Prod.ext (ContinuousLinearMap.ext fun v => ?_) (Prod.ext
      (ContinuousLinearMap.ext fun v => ?_) ?_) <;> simp [Q] <;> module
  · refine Prod.ext (ContinuousLinearMap.ext fun v => ?_) (Prod.ext
      (ContinuousLinearMap.ext fun v => ?_) ?_) <;> simp [Q] <;> module
  · refine Prod.ext (ContinuousLinearMap.ext fun v => ?_) (Prod.ext
      (ContinuousLinearMap.ext fun v => ?_) ?_) <;> simp [variedTerms, Q, E, F, y] <;> module

/-- Scaled arguments have covectors of size one. -/
theorem scaleTerms_mem_variedDomain {R ρ : ℝ} {a : (Phase × Phase × Phase) × ℂ × Vec}
    (ha : a ∈ pointDomain R ρ) : scaleTerms ‖a.1.1.2‖⁻¹ a ∈ variedDomain R ρ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ha
  have h6 : ‖(scaleFibre ‖a.1.1.2‖⁻¹ a.1.1).2‖ = 1 := norm_smul_inv_norm h0
  exact ⟨⟨⟨h6 ▸ by norm_num, h6 ▸ by norm_num, h1⟩, mem_ball_zero_iff.2 h2,
    mem_ball_zero_iff.2 h3⟩, mem_ball_zero_iff.2 h4, mem_ball_zero_iff.2 h5⟩

/-- The values and the derivatives of maps of bounded size in the cylindrical metric. -/
def valueDomain (R : ℝ) : Set (Phase × Phase × Phase) :=
  {y | y.1.2 ≠ 0 ∧ ‖y.1.1‖ < R ∧ ‖scaleFibre ‖y.1.2‖⁻¹ y.2.1‖ < R ∧
    ‖scaleFibre ‖y.1.2‖⁻¹ y.2.2‖ < R}

theorem mk_mem_pointDomain {R ρ : ℝ} {y : Phase × Phase × Phase} (hy : y ∈ valueDomain R)
    {b : ℂ × Vec} (hb : b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ) : (y, b) ∈ pointDomain R ρ :=
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, mem_ball_zero_iff.1 hb.1, mem_ball_zero_iff.1 hb.2⟩

/-- A function with uniform bounds at all scales for covectors of size near one is continuous, and
it has uniform bounds as a function of the last two arguments. -/
theorem exists_slices {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : (Phase × Phase × Phase) × ℂ × Vec → P} {R ρ : ℝ}
    (hf : HasUniformDerivBounds ⊤ (fun (c : Ioi (0 : ℝ)) a => f (scaleTerms c a))
      (variedDomain R ρ)) :
    (∀ a ∈ pointDomain R ρ, ContinuousAt f a) ∧
      HasUniformDerivBounds ⊤ (fun (y : valueDomain R) b => f (y, b))
        (ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ) := by
  have hD := isOpen_variedDomain R ρ
  constructor
  · intro a ha
    have hc : 0 < ‖a.1.1.2‖ := norm_pos_iff.2 ha.1
    have h1 := (hf.1 ⟨_, hc⟩).continuousOn.continuousAt
      (hD.mem_nhds (scaleTerms_mem_variedDomain ha))
    refine (h1.comp (contDiff_scaleTerms ‖a.1.1.2‖⁻¹).continuous.continuousAt).congr ?_
    exact .of_forall fun b => congrArg f (scaleTerms_inv hc.ne' b)
  · let c (y : valueDomain R) : Ioi (0 : ℝ) := ⟨‖y.1.1.2‖, norm_pos_iff.2 y.2.1⟩
    have h (y : valueDomain R) (b : ℂ × Vec) : ((scaleTerms (c y)⁻¹ (y, 0)).1, 0) +
        ContinuousLinearMap.inr ℝ (Phase × Phase × Phase) (ℂ × Vec) b = scaleTerms (c y)⁻¹ (y, b) :=
      Prod.ext (add_zero _) (zero_add _)
    refine ((hf.comp_index c).comp_affine hD.uniqueDiffOn
      (isOpen_ball.prod isOpen_ball).uniqueDiffOn
      (fun _ => ContinuousLinearMap.inr ℝ (Phase × Phase × Phase) (ℂ × Vec))
      (fun y => ((scaleTerms (c y)⁻¹ (y, 0)).1, 0)) (fun _ => le_rfl) fun y b hb => ?_).congr
        fun y b hb => ?_
    · beta_reduce
      rw [h]
      exact scaleTerms_mem_variedDomain (a := (y, b)) (mk_mem_pointDomain y.2 hb)
    · beta_reduce
      rw [h]
      exact congrArg f (scaleTerms_inv (c y).2.ne' (y, b)).symm

/-- The coefficients of the varied equation are uniformly smooth at all scales. -/
theorem IsRetraction.exists_variedTerms_scaleTerms (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    (hJ : IsCylindrical J) (R : ℝ) : ∃ ρ > 0, ∀ T ∈ 𝒯,
      (∀ a ∈ pointDomain R ρ, (nearby N T.acs a.1.1 a.2.2).2 ≠ 0) ∧
      ∀ {ι : Type} (c : ι → Ioi (0 : ℝ)) (K : ι → Phase → Phase →L[ℝ] Phase),
        HasUniformDerivBounds ⊤ (fun i => rescale (c i) (K i))
          {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} →
        HasUniformDerivBounds ⊤ (fun i a => variedTerms N T.acs J (K i) (scaleTerms (c i) a))
          (variedDomain R ρ) := by
  obtain ⟨ρ₁, hρ₁, hb⟩ := hN.exists_hasUniformDerivBounds_variedTerms h𝒯 hJ.contDiffOn R
  obtain ⟨ρ₂, hρ₂, M, h0⟩ := hN.exists_domain h𝒯 R
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun T hT => ?_⟩
  have hTc (c : Ioi (0 : ℝ)) : T.scale c ∈ 𝒯 := h𝒯.scale_mem T hT c c.2
  have h0' (c : Ioi (0 : ℝ)) {a : (Phase × Phase × Phase) × ℂ × Vec}
      (ha : a ∈ variedDomain R (min ρ₁ ρ₂)) :
      a.1.1.2 ≠ 0 ∧ (a.1.1 + complexFrame (T.scale c).acs a.1.1 a.2.2).2 ≠ 0 ∧
        (nearby N (T.scale c).acs a.1.1 a.2.2).2 ≠ 0 := by
    have h1 : a.1.1 ∈ shell (1 / 3) 3 R :=
      ⟨by linarith [ha.1.1.1], by linarith [ha.1.1.2.1], ha.1.1.2.2⟩
    obtain ⟨h2, h3, -⟩ := h0 _ (hTc c) _ h1 _ (ball_subset_ball (min_le_right _ _) ha.2.2)
    have h4 {x : Phase} {a b R : ℝ} (ha : 0 < a) (hx : x ∈ shell a b R) : x.2 ≠ 0 :=
      norm_pos_iff.1 (ha.trans hx.1)
    exact ⟨h4 (by norm_num) h1, h4 (by norm_num) h2,
      h4 (by norm_num) (mem_shell_of_relDist_le h1 h3)⟩
  constructor
  · intro a ha
    let c : Ioi (0 : ℝ) := ⟨‖a.1.1.2‖, norm_pos_iff.2 ha.1⟩
    have h5 := h0' c (scaleTerms_mem_variedDomain ha)
    have h6 := nearby_scaleFibre hN c.2 h5.1 h5.2.1
    rw [show scaleFibre c _ = a.1.1 from congrArg (fun a => a.1.1) (scaleTerms_inv c.2.ne' a)] at h6
    rw [show nearby N T.acs a.1.1 a.2.2 = _ from h6]
    exact smul_ne_zero c.2.ne' h5.2.2
  · intro ι c K hK
    refine ((hb (fun i => ⟨_, hTc (c i)⟩) _ hK).mono (prod_mono_right (prod_mono_right
      (ball_subset_ball (min_le_left _ _)))) (isOpen_variedDomain R _).uniqueDiffOn
        (isOpen_variedDomain R _).uniqueDiffOn).congr fun i a ha => ?_
    have h1 := h0' (c i) ha
    exact variedTerms_scaleTerms hN (h𝒯.contDiffOn_acs T hT) hJ (c i).2 h1.1 h1.2.1 h1.2.2

variable (N J' J W μ)

/-- The equation for all structures of a varied family at `(1, V, V')`: the part that does not
depend on the parameters, and the part that is linear in them. -/
def universalTerm (a : (Phase × Phase × Phase) × ℂ × Vec) :
    ℝ × Vec × Vec →L[ℝ] Vec × (Parameters →L[ℝ] Vec) :=
  (equationOf (variedTerms N J' J W a)).prod
    (seriesMap fun i => equationOf (variedTerms N J' J (μ i) a - variedTerms N J' J 0 a)).flip

variable {N J' J W μ}

/-- The equation for one of the structures. -/
theorem IsVariedFamily.variedEquation_eq_universalTerm (h : IsVariedFamily J W μ)
    {a : (Phase × Phase × Phase) × ℂ × Vec} (hy : (nearby N J' a.1.1 a.2.2).2 ≠ 0) (t : Parameters)
    (V V' : Vec) : variedEquation N J' J (W + combine μ t) a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2 V V' =
      (universalTerm N J' J W μ a (1, V, V')).1 + (universalTerm N J' J W μ a (1, V, V')).2 t := by
  obtain ⟨C, hC⟩ := h.exists_norm_le hy
  obtain ⟨D, hD⟩ := exists_variedTerms_add N J' J a
  have h1 (i : ℕ) : equationOf (variedTerms N J' J (μ i) a - variedTerms N J' J 0 a) =
      (equationOf ∘L D) (μ i (nearby N J' a.1.1 a.2.2)) := by
    have h2 := hD 0 (μ i)
    rw [zero_add] at h2
    rw [h2, add_sub_cancel_left]
    rfl
  have h2 : seriesMap (fun i => equationOf (variedTerms N J' J (μ i) a - variedTerms N J' J 0 a))
      t = equationOf (D (combine μ t (nearby N J' a.1.1 a.2.2))) := by
    simp only [h1]
    rw [seriesMap_apply fun i => (equationOf ∘L D).le_opNorm_of_le (hC i)]
    refine (((hasSum_smul_lp t hC).1.mapL (equationOf ∘L D)).congr_fun fun i => ?_).tsum_eq
    exact (map_smul _ _ _).symm
  refine (variedEquation_eq ..).trans ((equationOf_apply _ V V').symm.trans ?_)
  exact congrArg (· (1, V, V')) ((congrArg equationOf (hD W _)).trans
    ((map_add ..).trans (congrArg (_ + ·) h2.symm)))

/-- **The equation for all structures of a varied family** is continuous, and as a function of the
complex structure of the domain and the value of the section it is smooth with uniform bounds, for
all values and derivatives of the given map of bounded size in the cylindrical metric. -/
theorem IsVariedFamily.exists_universalTerm (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (R : ℝ) : ∃ ρ > 0, ∀ T ∈ 𝒯,
      (∀ a ∈ pointDomain R ρ, ContinuousAt (universalTerm N T.acs J W μ) a) ∧
      HasUniformDerivBounds ⊤ (fun (y : valueDomain R) b => universalTerm N T.acs J W μ (y, b))
        (ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ) ∧
      ∀ a ∈ pointDomain R ρ, (nearby N T.acs a.1.1 a.2.2).2 ≠ 0 := by
  obtain ⟨ρ, hρ, hb⟩ := hN.exists_variedTerms_scaleTerms h𝒯 h.isCylindrical R
  refine ⟨ρ, hρ, fun T hT => ?_⟩
  obtain ⟨hy, hb⟩ := hb T hT
  have hD := isOpen_variedDomain R ρ
  have h0 : HasUniformDerivBounds ⊤ (fun c : Ioi (0 : ℝ) × ℕ => rescale c.1 0)
      {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
    have h1 (c : ℝ) : rescale c 0 = 0 := funext fun x => by
      simp [rescale]
    simp only [h1]
    exact .of_const (c := fun _ => 0) fun _ => norm_zero.le
  have hW : HasUniformDerivBounds ⊤ (fun c : Ioi (0 : ℝ) => rescale c W)
      {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := h.bound.comp_index fun c : Ioi (0 : ℝ) => (none, c)
  have hμ : HasUniformDerivBounds ⊤ (fun c : Ioi (0 : ℝ) × ℕ => rescale c.1 (μ c.2))
      {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
    h.bound.comp_index fun c : Ioi (0 : ℝ) × ℕ => (some c.2, c.1)
  have h1 := (hb id (fun _ => W) hW).clm_comp equationOf hD.uniqueDiffOn
  have h2 := hasUniformDerivBounds_seriesMap hD
    (((hb _ _ hμ).sub (hb _ _ h0) hD.uniqueDiffOn).clm_comp equationOf hD.uniqueDiffOn)
  have h3 := h2.clm_comp (Z := ℝ × Vec × Vec →L[ℝ] Parameters →L[ℝ] Vec)
    (ContinuousLinearMap.flipₗᵢ ℝ Parameters (ℝ × Vec × Vec) Vec).toContinuousLinearEquiv
      hD.uniqueDiffOn
  have h4 := (h1.prodMk h3 hD.uniqueDiffOn).clm_comp
    (Z := ℝ × Vec × Vec →L[ℝ] Vec × (Parameters →L[ℝ] Vec))
    (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := ℝ × Vec × Vec) (F := Vec)
      (G := Parameters →L[ℝ] Vec)).toContinuousLinearEquiv hD.uniqueDiffOn
  obtain ⟨h5, h6⟩ := exists_slices (f := universalTerm N T.acs J W μ) h4
  exact ⟨h5, h6, hy⟩

end KnotContact

end
