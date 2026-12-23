/-
Functionals on sections along the strip that annihilate an invariant block of the equation.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing

/-!
# Functionals on a block

Let `F` embed maps to `E₁` in the maps to `E` on an open part `O` of the strip, and let a functional
on `L^p` of the strip annihilate `F (ξ_s + a ξ_t + B ξ)` for the test maps `ξ` on `O`.  If it kills
the image of `F` near one point of the connected set `O`, it does so near every point.  And it does
so if it annihilates non-negative bumps of every field in `E₁` at the points of an open subset.

## Main definitions

* `FurtherProofs.FloerNaturality.KillsBlock`: the functional kills the image of `F` near a point.

## Main results

* `FurtherProofs.FloerNaturality.killsBlock_of_isPreconnected`: the zeros spread.
* `FurtherProofs.FloerNaturality.killsBlock_of_bumps`: zeros from bumps.
-/

open MeasureTheory Set Filter Metric FloerAnalysis
open scoped ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ} {F : ℝ × ℝ → E₁ →L[ℝ] E}
  {O : Set (ℝ × ℝ)} {C : ℝ}

variable (l F) in
/-- The functional kills the images of the test maps supported near the point `q`. -/
def KillsBlock (q : ℝ × ℝ) : Prop :=
  ∃ N ∈ 𝓝 q, ∀ f : ℝ × ℝ → E₁, Continuous f → HasCompactSupport f → tsupport f ⊆ N →
    ∀ hm : MemLp (fun q => F q (f q)) p (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0

/-- A functional that kills the range on a connected open set kills all test maps near every point
if it does so near one. -/
theorem vanishesNear_of_isPreconnected [FiniteDimensional ℝ E] {Ω : Set ℂ} {a B : ℂ → E →L[ℝ] E}
    {p : ℝ≥0} {l : continuousTests E Ω →ₗ[ℝ] ℝ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (ha2 : ∀ z ∈ Ω, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B Ω)
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → E) p volume).toReal)
    (hker : ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a z (fderiv ℝ ξ z Complex.I) + B z (ξ z)) → l f = 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) (h₁ : VanishesNear l z₁) {z : ℂ} (hz : z ∈ Ω) : VanishesNear l z := by
  have hZ : IsOpen {z | VanishesNear l z} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨δ, hδ, h⟩
    filter_upwards [ball_mem_nhds z (half_pos hδ)] with y hy
    exact ⟨δ / 2, half_pos hδ, fun f hf => h f (hf.trans
      (closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])))⟩
  refine hconn.subset_of_closure_inter_subset hZ ⟨z₁, hz₁, h₁⟩ ?_ hz
  rintro z ⟨hzc, hzΩ⟩
  obtain ⟨-, W, hW, hWs⟩ := exists_local_density hΩ ha ha2 hB hp hC hl hker hzΩ
  obtain ⟨b, hbW, hbZ⟩ := mem_closure_iff_nhds.1 hzc W hW
  exact hWs b hbW hbZ

/-- The real coordinates of the plane. -/
def xy : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM

/-- The functional on the test maps of a block. -/
theorem exists_blockFunctional {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ} (hO : IsOpen O)
    (hF : ContinuousOn F O) (hC : ∀ q ∈ O, ‖F q‖ ≤ C) :
    ∃ l₁ : continuousTests E₁ (xy ⁻¹' O) →ₗ[ℝ] ℝ,
      (∀ f, |l₁ f| ≤ ‖l‖ * |C| * (eLpNorm (f : ℂ → E₁) p volume).toReal) ∧
      ∀ f : continuousTests E₁ (xy ⁻¹' O),
        ∃ hm : MemLp (fun q => F q ((f : ℂ → E₁) (xy.symm q))) p
          (volume.restrict HeegaardFloer.strip), l₁ f = l (hm.toLp _) := by
  have hmp : MeasurePreserving xy.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hsupp : ∀ f : continuousTests E₁ (xy ⁻¹' O),
      tsupport (fun q => (f : ℂ → E₁) (xy.symm q)) ⊆ O := fun f q hq => by
    have h := closure_minimal (t := xy.symm ⁻¹' tsupport (f : ℂ → E₁))
      (fun y hy => subset_tsupport (f : ℂ → E₁) hy)
      ((isClosed_tsupport _).preimage xy.symm.continuous) hq
    simpa using f.2.2.2 h
  have hcs : ∀ f : continuousTests E₁ (xy ⁻¹' O),
      HasCompactSupport fun q => (f : ℂ → E₁) (xy.symm q) := fun f =>
    f.2.2.1.comp_homeomorph xy.symm.toHomeomorph
  have hcont : ∀ f : continuousTests E₁ (xy ⁻¹' O),
      Continuous fun q => F q ((f : ℂ → E₁) (xy.symm q)) := fun f =>
    continuous_iff_continuousAt.2 fun q => by
      by_cases hq : q ∈ O
      · exact (hF.continuousAt (hO.mem_nhds hq)).clm_apply
          (f.2.1.comp xy.symm.continuous).continuousAt
      · refine (continuousAt_const (y := (0 : E))).congr ?_
        filter_upwards [(isClosed_tsupport fun q => (f : ℂ → E₁) (xy.symm q)).isOpen_compl.mem_nhds
          fun h => hq (hsupp f h)] with y hy
        rw [image_eq_zero_of_notMem_tsupport (f := fun q => (f : ℂ → E₁) (xy.symm q)) hy, map_zero]
  have hmem : ∀ f : continuousTests E₁ (xy ⁻¹' O), MemLp
      (fun q => F q ((f : ℂ → E₁) (xy.symm q))) p volume := fun f =>
    (hcont f).memLp_of_hasCompactSupport (HasCompactSupport.intro (hcs f) fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport hq, map_zero])
  have hmemr := fun f => (hmem f).restrict HeegaardFloer.strip
  refine ⟨{ toFun := fun f => l ((hmemr f).toLp _)
            map_add' := fun f g => by
              rw [← map_add, ← MemLp.toLp_add]
              exact congrArg l (MemLp.toLp_congr _ _ (.of_forall fun q => map_add (F q) _ _))
            map_smul' := fun c f => by
              rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
              exact congrArg l (MemLp.toLp_congr _ _ (.of_forall fun q => map_smul (F q) c _)) },
    fun f => ?_, fun f => ⟨hmemr f, rfl⟩⟩
  refine (l.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (abs_nonneg C), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne) ((eLpNorm_mono_measure _
      Measure.restrict_le_self).trans ?_)
  rw [← eLpNorm_comp_measurePreserving f.2.1.aestronglyMeasurable hmp]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun q => ?_) _
  by_cases hq : q ∈ O
  · exact ((F q).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hC q hq).trans (le_abs_self C)) (norm_nonneg _))
  · have h0 : (f : ℂ → E₁) (xy.symm q) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun q => (f : ℂ → E₁) (xy.symm q))
        fun h => hq (hsupp f h)
    simp [h0]

omit [NormedSpace ℝ E₁] in
/-- Test maps on the plane and on the strip. -/
theorem tsupport_comp_xy {g : ℝ × ℝ → E₁} {S : Set (ℝ × ℝ)} (hg : tsupport g ⊆ S) :
    tsupport (fun z => g (xy z)) ⊆ xy ⁻¹' S :=
  (closure_minimal (t := xy ⁻¹' tsupport g) (fun _ hy => subset_tsupport g hy)
    ((isClosed_tsupport g).preimage xy.continuous)).trans (preimage_mono hg)

/-- The functional on the plane vanishes near a point where it kills the block. -/
theorem vanishesNear_iff_killsBlock {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ} (hO : IsOpen O)
    {l₁ : continuousTests E₁ (xy ⁻¹' O) →ₗ[ℝ] ℝ}
    (h₁ : ∀ f : continuousTests E₁ (xy ⁻¹' O),
      ∃ hm : MemLp (fun q => F q ((f : ℂ → E₁) (xy.symm q))) p
        (volume.restrict HeegaardFloer.strip), l₁ f = l (hm.toLp _)) {z : ℂ} (hz : xy z ∈ O) :
    VanishesNear l₁ z ↔ KillsBlock l F (xy z) := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨xy.symm ⁻¹' closedBall z δ ∩ O, inter_mem
      (xy.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using closedBall_mem_nhds z hδ))
      (hO.mem_nhds hz), fun f hf hc hs hm => ?_⟩
    have hs' := tsupport_comp_xy hs
    obtain ⟨hm', he⟩ := h₁ ⟨fun z => f (xy z), hf.comp xy.continuous,
      hc.comp_homeomorph xy.toHomeomorph, hs'.trans (preimage_mono inter_subset_right)⟩
    rw [h _ (hs'.trans fun y hy => by simpa using hy.1)] at he
    rw [he]
    exact congrArg l (MemLp.toLp_congr _ _ (.of_forall fun q => by simp))
  · rintro ⟨N, hN, h⟩
    obtain ⟨δ, hδ, hδN⟩ := nhds_basis_closedBall.mem_iff.1
      (xy.continuous.continuousAt.preimage_mem_nhds hN)
    refine ⟨δ, hδ, fun f hf => ?_⟩
    obtain ⟨hm, he⟩ := h₁ f
    rw [he]
    refine h _ (f.2.1.comp xy.symm.continuous) (f.2.2.1.comp_homeomorph xy.symm.toHomeomorph)
      (fun q hq => ?_) hm
    have hq' := closure_minimal (t := xy.symm ⁻¹' tsupport (f : ℂ → E₁))
      (fun y hy => subset_tsupport (f : ℂ → E₁) hy)
      ((isClosed_tsupport _).preimage xy.symm.continuous) hq
    simpa using hδN (hf hq')

variable {a B : ℝ × ℝ → E₁ →L[ℝ] E₁}

/-- The range of the operator on the plane. -/
theorem blockFunctional_range {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ}
    (hker : ∀ ξ : ℝ × ℝ → E₁, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ O →
      ∀ hm : MemLp (fun q => F q (fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + B q (ξ q))) p
        (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0)
    {l₁ : continuousTests E₁ (xy ⁻¹' O) →ₗ[ℝ] ℝ}
    (h₁ : ∀ f : continuousTests E₁ (xy ⁻¹' O),
      ∃ hm : MemLp (fun q => F q ((f : ℂ → E₁) (xy.symm q))) p
        (volume.restrict HeegaardFloer.strip), l₁ f = l (hm.toLp _))
    (ξ : ℂ → E₁) (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ xy ⁻¹' O)
    (f : continuousTests E₁ (xy ⁻¹' O)) (hf : ∀ z, (f : ℂ → E₁) z =
      fderiv ℝ ξ z 1 + a (xy z) (fderiv ℝ ξ z Complex.I) + B (xy z) (ξ z)) : l₁ f = 0 := by
  set ξ' : ℝ × ℝ → E₁ := fun q => ξ (xy.symm q) with hξ'
  have hd : ∀ q v, fderiv ℝ ξ' q v = fderiv ℝ ξ (xy.symm q) (xy.symm v) := fun q v => by
    have h : HasFDerivAt ξ' ((fderiv ℝ ξ (xy.symm q)).comp (xy.symm : ℝ × ℝ →L[ℝ] ℂ)) q :=
      ((hξ.differentiable one_ne_zero) _).hasFDerivAt.comp q xy.symm.hasFDerivAt
    simp [h.fderiv]
  have h1 : xy.symm ((1, 0) : ℝ × ℝ) = 1 := by simp [xy, Complex.equivRealProdCLM_symm_apply]
  have h2 : xy.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
    simp [xy, Complex.equivRealProdCLM_symm_apply]
  obtain ⟨hm, he⟩ := h₁ f
  have hfe : (fun q => F q ((f : ℂ → E₁) (xy.symm q))) = fun q => F q (fderiv ℝ ξ' q (1, 0) +
      a q (fderiv ℝ ξ' q (0, 1)) + B q (ξ' q)) := funext fun q => by
    rw [hd, hd, h1, h2, hf]
    simp [hξ']
  rw [he, MemLp.toLp_congr hm (hfe ▸ hm) (.of_forall fun q => congrFun hfe q)]
  refine hker ξ' (hξ.comp xy.symm.contDiff) (hc.comp_homeomorph xy.symm.toHomeomorph)
    (fun q hq => ?_) _
  have hq' := closure_minimal (t := xy.symm ⁻¹' tsupport ξ)
    (fun y hy => subset_tsupport ξ hy) ((isClosed_tsupport _).preimage xy.symm.continuous) hq
  simpa using hs hq'

variable [FiniteDimensional ℝ E₁]

/-- **The zeros of a functional on an invariant block spread.** -/
theorem killsBlock_of_isPreconnected (hp : 2 ≤ p) (hp' : p ≠ ∞) (hO : IsOpen O)
    (hconn : IsPreconnected O) (hF : ContinuousOn F O) (hC : ∀ q ∈ O, ‖F q‖ ≤ C)
    (ha : ContDiffOn ℝ 1 a O) (ha2 : ∀ q ∈ O, ∀ x, a q (a q x) = -x) (hB : ContinuousOn B O)
    (hker : ∀ ξ : ℝ × ℝ → E₁, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ O →
      ∀ hm : MemLp (fun q => F q (fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + B q (ξ q))) p
        (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0)
    {q₁ q : ℝ × ℝ} (hq₁ : q₁ ∈ O) (h : KillsBlock l F q₁) (hq : q ∈ O) : KillsBlock l F q := by
  obtain ⟨p', rfl⟩ : ∃ p' : ℝ≥0, (p' : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  obtain ⟨l₁, hl₁, h₁⟩ := exists_blockFunctional (l := l) hO hF hC
  have key := vanishesNear_of_isPreconnected (a := fun z => a (xy z)) (B := fun z => B (xy z))
    (hO.preimage xy.continuous) (xy.toHomeomorph.isPreconnected_preimage.2 hconn)
    (ha.comp xy.contDiff.contDiffOn fun z hz => hz) (fun z hz => ha2 _ hz)
    (hB.comp xy.continuous.continuousOn fun z hz => hz) (by exact_mod_cast hp)
    (mul_nonneg (norm_nonneg l) (abs_nonneg C)) hl₁ (blockFunctional_range hker h₁)
    (z₁ := xy.symm q₁) (by simpa using hq₁)
    ((vanishesNear_iff_killsBlock hO h₁ (by simpa using hq₁)).2 (by simpa using h))
    (z := xy.symm q) (by simpa using hq)
  simpa using (vanishesNear_iff_killsBlock hO h₁ (by simpa using hq)).1 key

/-- **A functional on an invariant block that annihilates bumps of every field vanishes.** -/
theorem killsBlock_of_bumps (hp : 2 ≤ p) (hp' : p ≠ ∞) (hO : IsOpen O)
    (hconn : IsPreconnected O) (hF : ContinuousOn F O) (hC : ∀ q ∈ O, ‖F q‖ ≤ C)
    (ha : ContDiffOn ℝ 1 a O) (ha2 : ∀ q ∈ O, ∀ x, a q (a q x) = -x) (hB : ContinuousOn B O)
    (hker : ∀ ξ : ℝ × ℝ → E₁, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ O →
      ∀ hm : MemLp (fun q => F q (fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + B q (ξ q))) p
        (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ O ∧ ∀ z ∈ U, ∀ v : E₁,
      ∃ w : ℝ × ℝ → E₁, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ,
        (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
        HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
        ∀ hm : MemLp (fun q => F q (ρ q • w q)) p (volume.restrict HeegaardFloer.strip),
          l (hm.toLp _) = 0) {q : ℝ × ℝ} (hq : q ∈ O) : KillsBlock l F q := by
  obtain ⟨p', rfl⟩ : ∃ p' : ℝ≥0, (p' : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  obtain ⟨l₁, hl₁, h₁⟩ := exists_blockFunctional (l := l) hO hF hC
  have key : l₁ = 0 := by
    refine eq_zero_on_continuousTests (a := fun z => a (xy z)) (B := fun z => B (xy z))
      (hO.preimage xy.continuous) (xy.toHomeomorph.isPreconnected_preimage.2 hconn)
      (ha.comp xy.contDiff.contDiffOn fun z hz => hz) (fun z hz => ha2 _ hz)
      (hB.comp xy.continuous.continuousOn fun z hz => hz) (by exact_mod_cast hp)
      (mul_nonneg (norm_nonneg l) (abs_nonneg C)) hl₁ (blockFunctional_range hker h₁) ?_
    obtain ⟨U, hU, hUne, hUO, hUb⟩ := hpert
    refine ⟨xy ⁻¹' U, hU.preimage xy.continuous, hUne.preimage xy.surjective, preimage_mono hUO,
      fun z hz v => ?_⟩
    obtain ⟨w, hw, hwz, hW⟩ := hUb (xy z) hz v
    refine ⟨fun y => w (xy y), hw.comp xy.continuous.continuousAt, hwz, fun W hWn => ?_⟩
    obtain ⟨ρ, hρ, hρz, hc, hcs, hts, h0⟩ := hW (xy.symm ⁻¹' W)
      (xy.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hWn))
    refine ⟨fun y => ρ (xy y), fun y => hρ _, hρz, hc.comp xy.continuous,
      hcs.comp_homeomorph xy.toHomeomorph,
      (tsupport_comp_xy hts).trans fun y hy => by simpa using hy, fun f hf => ?_⟩
    obtain ⟨hm, he⟩ := h₁ f
    have hfe : (fun q => F q ((f : ℂ → E₁) (xy.symm q))) = fun q => F q (ρ q • w q) :=
      funext fun q => by simp [hf]
    rw [he, MemLp.toLp_congr hm (hfe ▸ hm) (.of_forall fun q => congrFun hfe q)]
    exact h0 _
  have h2 : VanishesNear l₁ (xy.symm q) := ⟨1, one_pos, fun f _ => by rw [key]; rfl⟩
  simpa using (vanishesNear_iff_killsBlock hO h₁ (by simpa using hq)).1 h2

end FurtherProofs.FloerNaturality

end
