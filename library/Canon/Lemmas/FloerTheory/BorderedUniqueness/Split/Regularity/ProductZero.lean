/-
Regular zeros of equations in two parts, the second linearised at zero.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.PairCoefficients
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularSections
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator

/-!
# Regular zeros in two parts

Let the first part of an equation on the strip be an equation in the first coordinates, and let
its second part vanish on vectors with second part zero and have a linear term of order zero.  A
regular zero of the first equation with zero as second part is a regular zero of the whole one as
soon as the operator of the second part along it is onto.

## Main definitions

* `FloerTheory.BorderedUniqueness.leftIncl`, `FloerTheory.BorderedUniqueness.rightIncl`: the
  inclusions of the parts.
* `FloerTheory.BorderedUniqueness.rightLead`: the structure of the second part along a section.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isRegularZero_of_parts`: the regular zero.
-/

open MeasureTheory Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.TR
open scoped ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m n : ℕ}

/-- The vectors of the first coordinates. -/
def leftIncl (m n : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin (m + n) → ℂ) :=
  ContinuousLinearMap.pi (Fin.addCases (fun k => ContinuousLinearMap.proj k) fun _ => 0)

/-- The vectors of the last coordinates. -/
def rightIncl (m n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin (m + n) → ℂ) :=
  ContinuousLinearMap.pi (Fin.addCases (fun _ => 0) fun k => ContinuousLinearMap.proj k)

/-- The parts of the inclusion of the first coordinates. -/
theorem parts_leftIncl (v : Fin m → ℂ) :
    leftVec (leftIncl m n v) = v ∧ rightVec (leftIncl m n v) = 0 :=
  ⟨funext fun k => by simp [leftIncl, leftVec], funext fun k => by simp [leftIncl, rightVec]⟩

/-- The parts of the inclusion of the last coordinates. -/
theorem parts_rightIncl (v : Fin n → ℂ) :
    leftVec (rightIncl m n v) = 0 ∧ rightVec (rightIncl m n v) = v :=
  ⟨funext fun k => by simp [rightIncl, leftVec], funext fun k => by simp [rightIncl, rightVec]⟩

/-- The parts of a sum. -/
theorem parts_add (v w : Fin (m + n) → ℂ) :
    leftVec (v + w) = leftVec v + leftVec w ∧ rightVec (v + w) = rightVec v + rightVec w :=
  ⟨rfl, rfl⟩

/-- The first inclusion keeps real vectors. -/
theorem leftIncl_mem {v : Fin m → ℂ} (hv : v ∈ CR.realSubspace m) :
    leftIncl m n v ∈ CR.realSubspace (m + n) :=
  fun k => Fin.addCases (fun i => by simpa [leftIncl] using hv i) (fun i => by simp [leftIncl]) k

/-- The second inclusion keeps real vectors. -/
theorem rightIncl_mem {v : Fin n → ℂ} (hv : v ∈ CR.realSubspace n) :
    rightIncl m n v ∈ CR.realSubspace (m + n) :=
  fun k => Fin.addCases (fun i => by simp [rightIncl]) (fun i => by simpa [rightIncl] using hv i) k

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The components of the image of a jet. -/
theorem jetLift_apply {k l : ℕ} (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ)) (j : Jet k) :
    Stab.jetLift L j = (L j.1, L j.2.1, L j.2.2) := rfl

/-- The structure of the second part along a section of the first. -/
def rightLead (A : LeadCoeff (m + n) (EuclideanSpace ℝ (Fin 0))) (ξ : StripSections m p)
    (q : ℝ × ℝ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (rightCLM m n).comp ((A q (0, leftIncl m n (CR.rep ξ q))).comp (rightIncl m n))

/-- The parts of the derivative of the expression at a jet with second part zero. -/
theorem fderiv_jetExpr_parts {ρ R R₁ : ℝ}
    {A₁ : LeadCoeff m (EuclideanSpace ℝ (Fin 0))} {B₁ : ZeroCoeff m (EuclideanSpace ℝ (Fin 0))}
    (h₁ : IsSmoothStripCoeff univ ρ R₁ A₁ B₁)
    {A : LeadCoeff (m + n) (EuclideanSpace ℝ (Fin 0))}
    {B : ZeroCoeff (m + n) (EuclideanSpace ℝ (Fin 0))} (h : IsSmoothStripCoeff univ ρ R A B)
    (L₀ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hlead : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin (m + n) → ℂ) ρ, ∀ w,
      leftVec (A q (0, v) w) = A₁ q (0, leftVec v) (leftVec w) ∧
        (rightVec w = 0 → rightVec (A q (0, v) w) = 0))
    (hzero : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin (m + n) → ℂ) ρ,
      leftVec (B q (0, v)) = B₁ q (0, leftVec v) ∧ rightVec (B q (0, v)) = L₀ (rightVec v))
    {q : ℝ × ℝ} (hq : q ∈ strip) {j : Jet m} (hj : j.1 ∈ ball (0 : Fin m → ℂ) ρ) (jA : Jet m)
    (jB : Jet n) :
    leftVec (fderiv ℝ (jetExpr A B q) (0, Stab.jetLift (leftIncl m n) j)
        (0, Stab.jetLift (leftIncl m n) jA + Stab.jetLift (rightIncl m n) jB)) =
      fderiv ℝ (jetExpr A₁ B₁ q) (0, j) (0, jA) ∧
    rightVec (fderiv ℝ (jetExpr A B q) (0, Stab.jetLift (leftIncl m n) j)
        (0, Stab.jetLift (leftIncl m n) jA + Stab.jetLift (rightIncl m n) jB)) =
      jB.2.1 + rightCLM m n (A q (0, leftIncl m n j.1) (rightIncl m n jB.2.2)) + L₀ jB.1 := by
  have hv : leftIncl m n j.1 ∈ ball (0 : Fin (m + n) → ℂ) ρ := mem_ball_zero_iff.2
    ((pi_norm_lt_iff h₁.radius_pos).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans_lt (mem_ball_zero_iff.1 hj))
      fun i => by simp [leftIncl, h₁.radius_pos]))
  set z₀ : EuclideanSpace ℝ (Fin 0) × Jet (m + n) := (0, Stab.jetLift (leftIncl m n) j)
  set jη : Jet (m + n) := Stab.jetLift (leftIncl m n) jA + Stab.jetLift (rightIncl m n) jB
  set π : EuclideanSpace ℝ (Fin 0) × Jet (m + n) →L[ℝ]
      EuclideanSpace ℝ (Fin 0) × (Fin (m + n) → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Jet (m + n))))
  set jt := (ContinuousLinearMap.snd ℝ (Fin (m + n) → ℂ) (Fin (m + n) → ℂ)).comp
    ((ContinuousLinearMap.snd ℝ (Fin (m + n) → ℂ) _).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Jet (m + n))))
  set js := (ContinuousLinearMap.fst ℝ (Fin (m + n) → ℂ) (Fin (m + n) → ℂ)).comp
    ((ContinuousLinearMap.snd ℝ (Fin (m + n) → ℂ) _).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Jet (m + n))))
  set jv := (ContinuousLinearMap.fst ℝ (Fin (m + n) → ℂ) _).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Jet (m + n)))
  have hdA : DifferentiableAt ℝ (A q) (π z₀) :=
    (continuousOn_fibreDeriv uniqueDiffOn_strip (isOpen_univ.prod isOpen_ball)
      h.contDiffOn_lead).2 (q, π z₀) ⟨hq, trivial, hv⟩
  have hdB : DifferentiableAt ℝ (B q) (π z₀) :=
    (continuousOn_fibreDeriv uniqueDiffOn_strip (isOpen_univ.prod isOpen_ball)
      h.contDiffOn_zero).2 (q, π z₀) ⟨hq, trivial, hv⟩
  have hdf : DifferentiableAt ℝ (jetExpr A B q) z₀ :=
    (js.differentiableAt.add
      ((hdA.comp z₀ π.differentiableAt).clm_apply jt.differentiableAt)).add
      (hdB.comp z₀ π.differentiableAt)
  have hnear : ∀ᶠ z in 𝓝 z₀, z.1 = 0 ∧ z.2.1 ∈ ball (0 : Fin (m + n) → ℂ) ρ := by
    filter_upwards [(isOpen_ball.preimage (continuous_fst.comp continuous_snd)).mem_nhds
      (x := z₀) hv] with z hz
    exact ⟨Subsingleton.elim _ _, hz⟩
  constructor
  · set Λ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 0)) (Jet (m + n))).prod
      ((Stab.jetLift (leftCLM m n)).comp (ContinuousLinearMap.snd ℝ _ _))
    have hΛ : Λ z₀ = (0, j) ∧ Λ (0, jη) = (0, jA) := by
      constructor <;> simp [Λ, z₀, jη, jetLift_apply, leftCLM_apply, parts_leftIncl,
        parts_rightIncl, parts_add]
    have hπ : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 0) × Jet m => (z.1, z.2.1))
        (0, j) := by fun_prop
    have hA₁ := (continuousOn_fibreDeriv uniqueDiffOn_strip (isOpen_univ.prod isOpen_ball)
      h₁.contDiffOn_lead).2 (q, (0, j.1)) ⟨hq, trivial, hj⟩
    have hB₁ := (continuousOn_fibreDeriv uniqueDiffOn_strip (isOpen_univ.prod isOpen_ball)
      h₁.contDiffOn_zero).2 (q, (0, j.1)) ⟨hq, trivial, hj⟩
    have hd₁ : DifferentiableAt ℝ (jetExpr A₁ B₁ q) (Λ z₀) := by
      rw [hΛ.1]
      exact ((by fun_prop : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 0) × Jet m => z.2.2.1) (0, j)).add
        ((hA₁.comp (0, j) hπ).clm_apply (by fun_prop))).add (hB₁.comp (0, j) hπ)
    have heq : (fun z => leftCLM m n (jetExpr A B q z)) =ᶠ[𝓝 z₀]
        fun z => jetExpr A₁ B₁ q (Λ z) := by
      filter_upwards [hnear] with z ⟨hz₀, hz⟩
      obtain ⟨zp, zj⟩ := z
      obtain rfl : zp = 0 := hz₀
      show leftCLM m n (zj.2.1 + A q (0, zj.1) zj.2.2 + B q (0, zj.1)) =
        leftVec zj.2.1 + A₁ q (0, leftVec zj.1) (leftVec zj.2.2) + B₁ q (0, leftVec zj.1)
      rw [map_add, map_add, leftCLM_apply, leftCLM_apply, leftCLM_apply, (hlead q hq _ hz _).1,
        (hzero q hq _ hz).1]
    have hd := (((leftCLM m n).hasFDerivAt.comp z₀ hdf.hasFDerivAt).congr_of_eventuallyEq
      heq.symm).unique (hd₁.hasFDerivAt.comp z₀ Λ.hasFDerivAt)
    refine (ContinuousLinearMap.ext_iff.1 hd (0, jη)).trans ?_
    rw [ContinuousLinearMap.comp_apply, hΛ.1, hΛ.2]
  · set u := (rightCLM m n).comp jt
    set c := fun z : EuclideanSpace ℝ (Fin 0) × Jet (m + n) =>
      (rightCLM m n).comp ((A q (π z)).comp (rightIncl m n))
    have hc : DifferentiableAt ℝ c z₀ := (differentiableAt_const _).clm_comp
      ((hdA.comp z₀ π.differentiableAt).clm_comp (differentiableAt_const _))
    have heq : (fun z => rightCLM m n (jetExpr A B q z)) =ᶠ[𝓝 z₀]
        fun z => (rightCLM m n).comp js z + c z (u z) + L₀ ((rightCLM m n).comp jv z) := by
      filter_upwards [hnear] with z ⟨hz₀, hz⟩
      obtain ⟨zp, zj⟩ := z
      obtain rfl : zp = 0 := hz₀
      show rightCLM m n (zj.2.1 + A q (0, zj.1) zj.2.2 + B q (0, zj.1)) =
        rightCLM m n zj.2.1 +
          rightCLM m n (A q (0, zj.1) (rightIncl m n (rightCLM m n zj.2.2))) +
          L₀ (rightCLM m n zj.1)
      have hsplit : zj.2.2 =
          leftIncl m n (leftVec zj.2.2) + rightIncl m n (rightVec zj.2.2) :=
        eq_of_parts
          (by rw [← leftCLM_apply, ← leftCLM_apply, map_add]
              simp [leftCLM_apply, parts_leftIncl, parts_rightIncl])
          (by rw [← rightCLM_apply, ← rightCLM_apply, map_add]
              simp [rightCLM_apply, parts_leftIncl, parts_rightIncl])
      rw [map_add, map_add, rightCLM_apply (B q _), (hzero q hq _ hz).2]
      conv_lhs => rw [hsplit, map_add, map_add]
      rw [show rightCLM m n (A q (0, zj.1) (leftIncl m n (leftVec zj.2.2))) = 0 from
        (hlead q hq _ hz _).2 (parts_leftIncl _).2, zero_add]
      rfl
    have hd := (((rightCLM m n).hasFDerivAt.comp z₀ hdf.hasFDerivAt).congr_of_eventuallyEq
      heq.symm).unique ((((rightCLM m n).comp js).hasFDerivAt.add
        (hc.hasFDerivAt.clm_apply u.hasFDerivAt)).add
        (L₀.hasFDerivAt.comp z₀ ((rightCLM m n).comp jv).hasFDerivAt))
    refine (ContinuousLinearMap.ext_iff.1 hd (0, jη)).trans ?_
    simp [c, π, z₀]
    simp [u, jt, js, jv, jη, jetLift_apply, rightCLM_apply, parts_leftIncl, parts_rightIncl,
      parts_add]

/-- **A regular zero with a second part zero.** -/
theorem exists_isRegularZero_of_parts (hp : 2 < p) (hp' : p ≠ ⊤) {ρ R R₁ : ℝ}
    {A₁ : LeadCoeff m (EuclideanSpace ℝ (Fin 0))} {B₁ : ZeroCoeff m (EuclideanSpace ℝ (Fin 0))}
    (h₁ : IsSmoothStripCoeff univ ρ R₁ A₁ B₁)
    {A : LeadCoeff (m + n) (EuclideanSpace ℝ (Fin 0))}
    {B : ZeroCoeff (m + n) (EuclideanSpace ℝ (Fin 0))} (h : IsSmoothStripCoeff univ ρ R A B)
    (L₀ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hlead : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin (m + n) → ℂ) ρ, ∀ w,
      leftVec (A q (0, v) w) = A₁ q (0, leftVec v) (leftVec w) ∧
        (rightVec w = 0 → rightVec (A q (0, v) w) = 0))
    (hzero : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin (m + n) → ℂ) ρ,
      leftVec (B q (0, v)) = B₁ q (0, leftVec v) ∧ rightVec (B q (0, v)) = L₀ (rightVec v))
    {ξ : StripSections m p} {r : ℝ} (hr : r < ρ) (hξ : ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hreg : IsRegularZero A₁ B₁ (0, ξ)) (hb : ∃ C, ∀ q ∈ strip, ‖rightLead A ξ q‖ ≤ C)
    (hsurj : Function.Surjective (linOperator (F₀ := fun _ => CR.realSubspace n)
      (F₁ := fun _ => CR.realSubspace n) (p := p) (rightLead A ξ) fun _ => L₀)) :
    ∃ ξ' : StripSections (m + n) p, (∀ q, CR.rep ξ' q = leftIncl m n (CR.rep ξ q)) ∧
      IsRegularZero A B (0, ξ') := by
  set ξ' : StripSections (m + n) p := Stab.sectionMap (leftIncl m n) (fun _ => leftIncl_mem) ξ
  have hrep : ∀ q, CR.rep ξ' q = leftIncl m n (CR.rep ξ q) := fun q => Stab.rep_sectionMap _ q
  refine ⟨ξ', hrep, ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hξ (0, 0))
  have hle : ∀ q, ‖leftIncl m n (CR.rep ξ q)‖ ≤ r := fun q =>
    (pi_norm_le_iff_of_nonneg hr0).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans (hξ q))
      fun i => by simp [leftIncl, hr0])
  have hmem₁ : ((0, ξ) : EuclideanSpace ℝ (Fin 0) × StripSections m p) ∈ stripDomain univ ρ :=
    ⟨trivial, r, hr, hξ⟩
  have hmem : ((0, ξ') : EuclideanSpace ℝ (Fin 0) × StripSections (m + n) p) ∈
      stripDomain univ ρ := ⟨trivial, r, hr, fun q => by rw [hrep]; exact hle q⟩
  have hjet := Stab.jet_sectionMap_ae (hL := fun _ => leftIncl_mem (n := n)) ξ
  refine ⟨Lp.ext ?_, fun g => ?_⟩
  · have hz₁ := h₁.stripMap_ae hp hp' hmem₁
    rw [hreg.1] at hz₁
    filter_upwards [h.stripMap_ae hp hp' hmem, hz₁, hjet, CR.rep_ae_eq ξ, ae_mem_stripSet,
      Lp.coeFn_zero (Fin m → ℂ) p (volume.restrict strip),
      Lp.coeFn_zero (Fin (m + n) → ℂ) p (volume.restrict strip)] with q e₁ e₂ e₃ e₄ hq z₁ z₂
    rw [z₂, e₁]
    rw [z₁] at e₂
    change CR.jet ξ' q = _ at e₃
    rw [e₃]
    have hv : leftIncl m n (CR.jet ξ q).1 ∈ ball (0 : Fin (m + n) → ℂ) ρ := by
      rw [show (CR.jet ξ q).1 = CR.rep ξ q from e₄]
      exact mem_ball_zero_iff.2 ((hle q).trans_lt hr)
    obtain ⟨b₁, b₂⟩ := hzero q hq _ hv
    obtain ⟨a₁, a₂⟩ := hlead q hq _ hv (leftIncl m n (CR.jet ξ q).2.2)
    refine eq_of_parts ?_ ?_
    · rw [← leftCLM_apply, ← leftCLM_apply]
      simp only [jetExpr, jetLift_apply, map_add,
        leftCLM_apply, a₁, b₁, (parts_leftIncl _).1]
      exact e₂.symm
    · rw [← rightCLM_apply, ← rightCLM_apply]
      simp only [jetExpr, jetLift_apply, map_add,
        rightCLM_apply, a₂ (parts_leftIncl _).2, b₂, (parts_leftIncl _).2, map_zero]
      rw [add_zero, add_zero]
      exact (map_zero (rightCLM m n)).symm
  · obtain ⟨ηA, hA⟩ := hreg.2 ((leftCLM m n).compLpL p (volume.restrict strip) g)
    obtain ⟨ηB, hB⟩ := hsurj ((rightCLM m n).compLpL p (volume.restrict strip) g)
    set η : StripSections (m + n) p := Stab.sectionMap (leftIncl m n) (fun _ => leftIncl_mem) ηA +
      Stab.sectionMap (rightIncl m n) (fun _ => rightIncl_mem) ηB
    refine ⟨η, Lp.ext ?_⟩
    have hKc : ContinuousOn (rightLead A ξ) strip := by
      refine continuousOn_const.clm_comp (ContinuousOn.clm_comp ?_ continuousOn_const)
      exact h.contDiffOn_lead.continuousOn.comp (f := fun q : ℝ × ℝ =>
          (q, ((0 : EuclideanSpace ℝ (Fin 0)), leftIncl m n (CR.rep ξ q))))
        (continuousOn_id.prodMk (continuousOn_const.prodMk
          ((leftIncl m n).continuous.comp_continuousOn (CR.continuousOn_rep ξ))))
        fun q hq => ⟨hq, trivial, mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩
    obtain ⟨C, hC⟩ := hb
    have hBae := linOperator_ae_eq (F₀ := fun _ => CR.realSubspace n)
      (F₁ := fun _ => CR.realSubspace n) (p := p) (J := rightLead A ξ) (A := fun _ => L₀) hKc
      continuousOn_const
      ⟨max C ‖L₀‖, fun q hq => ⟨(hC q hq).trans (le_max_left _ _), le_max_right _ _⟩⟩ ηB
    rw [hB] at hBae
    have hAae := h₁.fderiv_stripMap_ae hp hp' hmem₁ (0, ηA)
    rw [show fderiv ℝ (TR.stripMap A₁ B₁) (0, ξ) (0, ηA) =
      (leftCLM m n).compLpL p (volume.restrict strip) g from hA] at hAae
    show ⇑(fderiv ℝ (TR.stripMap A B) (0, ξ') (0, η)) =ᵐ[volume.restrict strip] ⇑g
    filter_upwards [h.fderiv_stripMap_ae hp hp' hmem (0, η), hAae, hBae, hjet, CR.rep_ae_eq ξ,
      Lp.coeFn_add (CR.jet (Stab.sectionMap (leftIncl m n) (fun _ => leftIncl_mem) ηA))
        (CR.jet (Stab.sectionMap (p := p) (rightIncl m n) (fun _ => rightIncl_mem) ηB)),
      Stab.jet_sectionMap_ae (hL := fun _ => leftIncl_mem (n := n)) ηA,
      Stab.jet_sectionMap_ae (hL := fun _ => rightIncl_mem (m := m)) ηB,
      (leftCLM m n).coeFn_compLpL (μ := volume.restrict strip) g,
      (rightCLM m n).coeFn_compLpL (μ := volume.restrict strip) g, ae_mem_stripSet]
      with q e eA eB ej erep eadd eηA eηB egA egB hq
    replace eA := egA.symm.trans eA
    replace eB := egB.symm.trans eB
    rw [e]
    change CR.jet ξ' q = _ at ej
    have ejη : CR.jet η q = Stab.jetLift (leftIncl m n) (CR.jet ηA q) +
        Stab.jetLift (rightIncl m n) (CR.jet ηB q) :=
      eadd.trans (congrArg₂ (fun a b : Jet (m + n) => a + b) eηA eηB)
    rw [ej, ejη]
    have hv₁ : (CR.jet ξ q).1 ∈ ball (0 : Fin m → ℂ) ρ := by
      rw [show (CR.jet ξ q).1 = CR.rep ξ q from erep]
      exact mem_ball_zero_iff.2 ((hξ q).trans_lt hr)
    obtain ⟨d₁, d₂⟩ :=
      fderiv_jetExpr_parts h₁ h L₀ hlead hzero hq hv₁ (CR.jet ηA q) (CR.jet ηB q)
    refine eq_of_parts (d₁.trans eA.symm) (d₂.trans ?_)
    refine Eq.trans ?_ eB.symm
    simp only [rightLead, ← show (CR.jet ξ q).1 = CR.rep ξ q from erep,
      ContinuousLinearMap.comp_apply]

end FloerTheory.BorderedUniqueness

end
