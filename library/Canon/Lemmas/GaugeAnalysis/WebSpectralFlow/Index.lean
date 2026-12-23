/-
A path of connections whose linearised operator has kernel and cokernel of positive dimension.
-/
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Index
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Inversion
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Path

/-!
# The index along a path through a degenerate connection

Along `WebSpectralFlow.path` four eigenvalues of the extended Hessian on constant pairs rise through
zero and eight fall.  The decaying kernel of the linearised operator has dimension four, the
cokernel eight, and the index is `-4`.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.kernelQuad`, `GaugeAnalysis.WebSpectralFlow.cokernelQuad`.

## Main results

* `GaugeAnalysis.WebSpectralFlow.hasIndex_path`, `GaugeAnalysis.WebSpectralFlow.hasIndex_path_iff`: the
  index.
* `GaugeAnalysis.WebSpectralFlow.exists_kernel_path`: kernel elements other than zero.
* `GaugeAnalysis.WebSpectralFlow.not_isRegular_path`: the operator is not onto.
-/

open Set MeasureTheory InstantonWeb
open scoped ContDiff
open InstantonFloer.Admissible.TorusModel (atlas bundle metric Torus)
open GaugeAnalysis.WebIndexValue
open GaugeAnalysis.WebObstructed (IsPath cubeMean cubeMean_fst components_spec pairOf_mem
  pairOf_sub_sum integrableOn_slice)

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The components of the elements of the kernel. -/
def kernelQuad (j : Fin 4) : Quadruples :=
  fun k l p => coshPow (-(2 * slope)) p.1 * risingVector j k l

/-- The components of the directions of the cokernel. -/
def cokernelQuad (ρ : ℝ → ℝ) (j : Fin 8) : Quadruples :=
  fun k l p => ρ p.1 * fallingVector j k l

/-- A product of a path and a constant decays and is periodic. -/
theorem isDecaying_mul_const {δ : ℝ} {m : ℝ → ℝ} (hm : IsPath δ m) (r : ℝ) :
    IsDecaying δ (fun p : WebIndexValue.SpaceTime => m p.1 * r) ∧
      IsSlicePeriodic (fun p : WebIndexValue.SpaceTime => m p.1 * r) := by
  refine ⟨?_, fun t x n => rfl⟩
  simpa [mul_comm] using (hm.const_mul r).isDecaying

/-- They decay and are periodic. -/
theorem kernelQuad_spec (j : Fin 4) (k : Fin 4) (l : Fin 3) :
    IsDecaying (2 * slope) (kernelQuad j k l) ∧ IsSlicePeriodic (kernelQuad j k l) :=
  isDecaying_mul_const (by simpa using isPath_coshPow (-(2 * slope))) _

/-- They decay as the path does, and are periodic. -/
theorem cokernelQuad_spec {ρ : ℝ → ℝ} {δ : ℝ} (hρ : IsPath δ ρ) (j : Fin 8) (k : Fin 4)
    (l : Fin 3) :
    IsDecaying δ (cokernelQuad ρ j k l) ∧ IsSlicePeriodic (cokernelQuad ρ j k l) :=
  isDecaying_mul_const hρ _

/-- The path of pairs of no components is zero. -/
theorem pairOf_zero : pairOf (0 : Quadruples) = 0 := by
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
    · simp [pairOf, fieldOf, valueAt]
      exact fun _ => map_zero ofEntries

/-- Combinations of components give combinations of paths. -/
theorem pairOf_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (G : ι → Quadruples) :
    pairOf (fun k l p => ∑ j, c j * G j k l p) = ∑ j, c j • pairOf (G j) := by
  refine sub_eq_zero.1 ?_
  rw [← pairOf_sub_sum, show (fun k l p => (∑ j, c j * G j k l p) - ∑ j, c j * G j k l p) =
    (0 : Quadruples) from funext fun k => funext fun l => funext fun p => sub_self _, pairOf_zero]

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- The components of a solution: the operator sends them to those of the right-hand side. -/
theorem exists_components_flow {u y : ℝ → FramePair atlas} (hu : u ∈ cylinderSections bundle)
    (Y : Quadruples) (hy : y = pairOf Y)
    (h : AgreeOnCharts (linearizedOperator metric ([] : Perturbation atlas U w) L path u) y) :
    ∃ δ > 0, ∃ F : Quadruples, pairOf F = u ∧
      (∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) ∧ flowOp F = Y := by
  obtain ⟨he, δ, hδ, -, hF⟩ := components_spec hu
  refine ⟨δ, hδ, _, he, hF, eq_of_agreeOnCharts fun t i x hx => ?_⟩
  have hop := agree_pairOf_path L (fun k l => (hF k l).1.contDiff) t i x hx
  rw [he] at hop
  have hr := h t i x hx
  rw [hy] at hr
  exact ⟨hop.1.symm.trans hr.1, hop.2.symm.trans hr.2⟩

/-- The kernel elements are annihilated. -/
theorem agree_kernelQuad (j : Fin 4) :
    AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L path (pairOf (kernelQuad j))) 0 :=
    by
  have hd : ∀ k l, ContDiff ℝ ∞ (kernelQuad j k l) := fun k l => (kernelQuad_spec j k l).1.1
  have e : flowOp (kernelQuad j) = 0 := by
    funext k l p
    have ht : ∀ a b v, dirDeriv v (kernelQuad j a b) p =
        v.1 * (-(2 * slope) * Real.tanh p.1 * coshPow (-(2 * slope)) p.1) * risingVector j a b :=
      fun a b v => by
      have h := ((hasDerivAt_coshPow (-(2 * slope)) p.1).hasFDerivAt.comp p
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).mul_const (risingVector j a b)
      simp only [WebIndexValue.dirDeriv]
      unfold kernelQuad
      simp only [Function.comp_def] at h
      rw [h.fderiv]
      simp
      ring
    rw [flowOp_apply_real,
      show (fun a b => kernelQuad j a b p) = coshPow (-(2 * slope)) p.1 • risingVector j from rfl,
      bracketMap_smul, bracketMap_risingVector]
    refine Fin.cases ?_ (fun μ => ?_) k <;>
      simp [cylinderOp, timeDiff, spaceDiff, ht, WebIndexValue.axis] <;> ring
  intro t i x hx
  have := agree_pairOf_path L hd t i x hx
  rwa [e, pairOf_zero] at this

/-- The weighted integral of the mean after subtracting multiples of the cokernel directions. -/
theorem fallingPart_weighted_residual {δ : ℝ} (hδ : 0 ≤ δ) {Y : Quadruples}
    (hY : ∀ k l, IsDecaying δ (Y k l)) {ρ : ℝ → ℝ} (hρ : IsPath δ ρ)
    (h1 : ∫ t, coshPow (-slope) t * ρ t = 1) (c : Fin 8 → ℝ) :
    fallingPart (weighted (meanVec fun k l p => Y k l p - ∑ j, c j * cokernelQuad ρ j k l p)) =
      fallingPart (weighted (meanVec Y)) - ∑ j, c j • fallingVector j := by
  set a : Fin 4 → Fin 3 → ℝ := ∑ j, c j • fallingVector j with ha
  have e : (fun k l p => Y k l p - ∑ j, c j * cokernelQuad ρ j k l p) =
      fun k l (p : WebIndexValue.SpaceTime) => Y k l p - ρ p.1 * a k l := by
    funext k l p
    simp [ha, cokernelQuad, Finset.sum_apply, Finset.mul_sum, mul_left_comm]
  have hw : weighted (meanVec fun k l p => Y k l p - ∑ j, c j * cokernelQuad ρ j k l p) =
      weighted (meanVec Y) - a := by
    rw [e]
    funext k l
    have hm : ∀ t, cubeMean (fun p => Y k l p - ρ p.1 * a k l) t =
        cubeMean (Y k l) t - ρ t * a k l := fun t =>
      (integral_sub (integrableOn_slice (hY k l) t)
        (integrableOn_slice (isDecaying_mul_const hρ (a k l)).1 t)).trans
        (congrArg _ (cubeMean_fst (fun s => ρ s * a k l) t))
    show ∫ t, coshPow (-slope) t * cubeMean (fun p => Y k l p - ρ p.1 * a k l) t =
      (∫ t, coshPow (-slope) t * cubeMean (Y k l) t) - a k l
    simp only [hm, mul_sub]
    have hi := integrable_weighted (g := fun t k' l' => ρ t * a k' l') hδ
      (fun k' l' => by simpa [mul_comm] using hρ.const_mul (a k' l')) k l
    have hi' : Integrable fun t => coshPow (-slope) t * cubeMean (Y k l) t :=
      integrable_weighted (g := meanVec Y) hδ (isPathQuad_meanVec hδ hY) k l
    rw [integral_sub hi' hi]
    simp only [← mul_assoc, integral_mul_const, h1, one_mul]
  rw [hw, map_sub, fallingPart_of_eigen a (by
    rw [ha, show bracketMap (∑ j, c j • fallingVector j) = bracketLin ℝ (∑ j, c j • fallingVector j)
      from rfl, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, show bracketLin ℝ (fallingVector j) = bracketMap (fallingVector j) from rfl,
        bracketMap_fallingVector, smul_neg])]

/-- **The linearised operator along the path has index `-4`.** -/
theorem hasIndex_path :
    HasIndex metric ([] : Perturbation atlas U w) L path (-4) := by
  have hsl := slope_pos
  obtain ⟨ρ, hρ, h1⟩ := exists_isPath_integral_eq_one (neg_nonpos.2 hsl.le)
  refine ⟨4, 8, fun j => pairOf (kernelQuad j), fun j => pairOf (cokernelQuad ρ j), by norm_num,
    Fintype.linearIndependent_iff.2 fun c hc => ?_,
    fun j => ⟨pairOf_mem (by linarith) (kernelQuad_spec j), agree_kernelQuad L j⟩,
    fun u hu h => ?_, fun j => pairOf_mem one_pos (cokernelQuad_spec (hρ 1 le_rfl) j),
    fun y hy => ?_⟩
  · rw [← pairOf_sum, ← pairOf_zero] at hc
    have e := eq_of_agreeOnCharts (F := fun k l p => ∑ j, c j * kernelQuad j k l p) (G := 0)
      fun t i x _ => by rw [hc]; exact ⟨rfl, rfl⟩
    have e0 : ∑ j, c j • risingVector j = 0 := funext fun k => funext fun l => by
      simpa [kernelQuad, coshPow_zero_right, Finset.sum_apply] using
        congrFun (congrFun (congrFun e k) l) 0
    intro j
    rw [← congrFun (risingCoord_sum c) j, e0]
    fin_cases j <;> simp [risingCoord]
  · obtain ⟨δ, hδ, F, rfl, hF, hop⟩ := exists_components_flow L hu 0 pairOf_zero.symm h
    have hs : IsZeroModeSolution (meanVec F) 0 := by
      have := isZeroModeSolution_meanVec hδ.le hF
      rwa [hop, show meanVec (0 : Quadruples) = 0 from
        funext fun t => funext fun k => funext fun l => by simp [meanVec, cubeMean]] at this
    set v := risingPart (meanVec F 0) with hv
    have e : F = fun k l p => ∑ j, risingCoord v j * kernelQuad j k l p := by
      funext k l p
      rw [eq_meanVec_of_flowOp_eq_zero hδ.le hF (fun a b q => by rw [hop]; rfl) k l p,
        zeroMode_kernel hδ.le (isPathQuad_meanVec hδ.le fun a b => (hF a b).1) hs p.1, ← hv]
      conv_lhs => rw [eq_sum_risingVector (v := v) (hv ▸ bracketMap_risingPart _)]
      simp [kernelQuad, Finset.sum_apply, Finset.mul_sum, mul_left_comm]
    rw [e, pairOf_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · obtain ⟨heq, δ₀, hδ₀, -, hY₀⟩ := components_spec hy
    set Y : Quadruples := fun k => component (slot y k) with hYdef
    set δ := min δ₀ slope with hδdef
    have hδ : 0 < δ := lt_min hδ₀ hsl
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num [slope])
    have hY : ∀ k l, IsDecaying δ (Y k l) ∧ IsSlicePeriodic (Y k l) := fun k l =>
      ⟨(hY₀ k l).1.mono (min_le_left _ _), (hY₀ k l).2⟩
    set R : (Fin 8 → ℝ) → Quadruples := fun c k l p =>
      Y k l p - ∑ j, c j * cokernelQuad ρ j k l p with hRdef
    have hsum : ∀ c : Fin 8 → ℝ, y - ∑ j, c j • pairOf (cokernelQuad ρ j) = pairOf (R c) := fun c =>
      by rw [hRdef, pairOf_sub_sum Y c (cokernelQuad ρ), heq]
    have hiff : ∀ (r s : ℝ → FramePair atlas),
        AgreeOnCharts (r + s) y ↔ AgreeOnCharts r (y - s) := fun r s =>
      forall_congr' fun t => forall_congr' fun i => forall₂_congr fun x _ =>
        and_congr eq_sub_iff_add_eq.symm eq_sub_iff_add_eq.symm
    have hQ : ∀ c, fallingPart (weighted (meanVec (R c))) =
        fallingPart (weighted (meanVec Y)) - ∑ j, c j • fallingVector j := fun c =>
      fallingPart_weighted_residual hδ.le (fun k l => (hY k l).1) (hρ δ hδ1) h1 c
    have hRs : ∀ c k l, IsDecaying δ (R c k l) ∧ IsSlicePeriodic (R c k l) := fun c k l => by
      have e : R c k l = fun p => Y k l p - ρ p.1 * ∑ j, c j * fallingVector j k l :=
        funext fun p => by simp [hRdef, cokernelQuad, Finset.mul_sum, mul_left_comm]
      rw [e]
      refine ⟨(hY k l).1.sub (isDecaying_mul_const (hρ δ hδ1) _).1, fun t x n => ?_⟩
      have := (hY k l).2 t x n
      simp only at this ⊢
      rw [this]
    refine ⟨fallingCoord (fallingPart (weighted (meanVec Y))), ?_, fun c hc => ?_⟩
    · obtain ⟨F, hF, hFe⟩ := exists_flowOp_eq hδ.le (min_le_right _ _) (hRs _) (by
        rw [hQ, ← eq_sum_fallingVector (bracketMap_fallingPart _), sub_self])
      refine ⟨pairOf F, pairOf_mem hδ hF, (hiff _ _).2 ?_⟩
      rw [hsum, ← funext fun k => funext fun l => funext (hFe k l)]
      exact agree_pairOf_path L fun k l => (hF k l).1.contDiff
    · obtain ⟨u, hu, ha⟩ := hc
      rw [hiff] at ha
      obtain ⟨δ', hδ', F, -, hF, hop⟩ := exists_components_flow L hu _ (hsum c) ha
      have hm : (0 : ℝ) < min δ δ' := lt_min hδ hδ'
      have hF' : ∀ k l, IsDecaying (min δ δ') (F k l) ∧ IsSlicePeriodic (F k l) := fun k l =>
        ⟨(hF k l).1.mono (min_le_right _ _), (hF k l).2⟩
      have hs := isZeroModeSolution_meanVec hm.le hF'
      rw [hop] at hs
      have h0 := fallingPart_weighted_eq_zero hm.le
        (isPathQuad_meanVec hm.le fun k l => (hF' k l).1)
        (isPathQuad_meanVec hm.le fun k l => ((hRs c k l).1).mono (min_le_left _ _)) hs
      rw [hQ, sub_eq_zero] at h0
      rw [h0, fallingCoord_sum]

/-- The index `-4` is the only one. -/
theorem hasIndex_path_iff {d : ℤ} :
    HasIndex metric ([] : Perturbation atlas U w) L path d ↔ d = -4 :=
  ⟨fun h => hasIndex_nil_unique metric L h (hasIndex_path L), fun h => h ▸ hasIndex_path L⟩

/-- The kernel is not zero. -/
theorem exists_kernel_path : ∃ u ∈ cylinderSections bundle, u ≠ 0 ∧
    AgreeOnCharts (linearizedOperator metric ([] : Perturbation atlas U w) L path u) 0 := by
  refine ⟨pairOf (kernelQuad 0), pairOf_mem (mul_pos two_pos slope_pos) (kernelQuad_spec 0),
    fun h => ?_, agree_kernelQuad L 0⟩
  rw [← pairOf_zero] at h
  have e := congrFun (congrFun (congrFun (eq_of_agreeOnCharts (F := kernelQuad 0) (G := 0)
    fun t i x _ => by rw [h]; exact ⟨rfl, rfl⟩) 1) 0) 0
  simp [kernelQuad, coshPow_zero_right, risingVector] at e

/-- The operator along the path is not onto. -/
theorem not_isRegular_path :
    ¬ IsRegular metric ([] : Perturbation atlas U w) L path := by
  intro h
  obtain ⟨ρ, hρ, h1⟩ := exists_isPath_integral_eq_one (neg_nonpos.2 slope_pos.le)
  obtain ⟨u, hu, ha⟩ := h _ (pairOf_mem one_pos (cokernelQuad_spec (hρ 1 le_rfl) 0))
  obtain ⟨δ, hδ, F, -, hF, hop⟩ := exists_components_flow L hu _ rfl ha
  set η := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hs := isZeroModeSolution_meanVec hη0.le fun k l =>
    ⟨(hF k l).1.mono (min_le_left δ 1), (hF k l).2⟩
  rw [hop] at hs
  have hz := fun k l => (cokernelQuad_spec (hρ η (min_le_right _ _)) 0 k l).1
  have h0 := fallingPart_weighted_eq_zero hη0.le
    (isPathQuad_meanVec hη0.le fun k l => (hF k l).1.mono (min_le_left _ _))
    (isPathQuad_meanVec hη0.le hz) hs
  have hr := fallingPart_weighted_residual hη0.le hz (hρ η (min_le_right _ _))
    h1 (Pi.single 0 1)
  have hR : (fun k l p => cokernelQuad ρ 0 k l p -
      ∑ j, (Pi.single 0 1 : Fin 8 → ℝ) j * cokernelQuad ρ j k l p) = (0 : Quadruples) := by
    funext k l p
    simp [Pi.single_apply]
  rw [hR, h0, show weighted (meanVec (0 : Quadruples)) = 0 from
    funext fun k => funext fun l => by simp [weighted, meanVec, cubeMean], map_zero] at hr
  have := congrFun (congrFun hr 1) 0
  simp [Pi.single_apply, fallingVector] at this

end GaugeAnalysis.WebSpectralFlow

end
