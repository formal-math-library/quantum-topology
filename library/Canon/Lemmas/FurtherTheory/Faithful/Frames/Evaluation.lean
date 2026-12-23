/-
Evaluation of functions in a Sobolev space of high order, and families smooth in every order.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Algebra
import Canon.Lemmas.Analysis.OperatorFamily
import Canon.Lemmas.FurtherTheory.Faithful.Frames.SmoothFamily
import Canon.Lemmas.FurtherTheory.Faithful.Frames.SobolevModel

/-!
# Families that are smooth in every Sobolev space

On a closed manifold the evaluations at the points of a patch are functionals on the Sobolev space
of order `k`, of class `C^j` in the point when `k` is large.  Hence smooth functions that depend
smoothly on a parameter as elements of every Sobolev space are smooth in the parameter and the
point together.

## Main results

* `FurtherTheory.Faithful.exists_evaluation`: the evaluations.
* `FurtherTheory.Faithful.isSmoothFamily_of_contDiffOn_toModel`: joint smoothness.
-/

open Bundle Set Filter EllipticPatch Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]

/-- The square of the norm of a smooth function in `L²` is the integral of its square. -/
theorem norm_smoothFunToL2_sq (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    ‖smoothFunToL2 g s‖ ^ 2 = ∫ x, ‖s.1 x‖ ^ 2 ∂Riemannian.volumeMeasure g := by
  have h := inner_self_eq_norm_sq (𝕜 := 𝕜) (smoothFunToL2 g s)
  rw [← h, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_smoothFunToL2 g s] with x hx
  rw [hx, inner_self_eq_norm_sq]

/-- The square integral over a compact part of a patch is bounded by the norm in `L²`. -/
theorem exists_setIntegral_patch_le (P : Patch n M) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ P.chart.target) :
    ∃ C : ℝ, ∀ s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      ∫ z in K, ‖s.1 (P.chart.symm z)‖ ^ 2 ≤ C * ‖smoothFunToL2 g s‖ ^ 2 := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (((P.contDiffOn_density g).continuousOn.mono hKP).inv₀
      fun y hy => (P.density_pos g (hKP hy)).ne')
  refine ⟨max A 0, fun s => ?_⟩
  have hs : Continuous s.1 := continuous_contMDiffSections_trivial s
  have hK' : IsCompact (P.chart.symm '' K) :=
    hK.image_of_continuousOn (P.chart.continuousOn_symm.mono hKP)
  have hint : Integrable (fun x => ‖s.1 x‖ ^ 2) (Riemannian.volumeMeasure g) :=
    (hs.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set f : M → ℝ := (P.chart.symm '' K).indicator fun x => ‖s.1 x‖ ^ 2
  have hf : Integrable f (Riemannian.volumeMeasure g) := hint.indicator hK'.measurableSet
  have hfs : Function.support f ⊆ P.chart.source := by
    refine support_indicator_subset.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact P.chart.map_target (hKP hz)
  have h1 := P.integral_eq g hf.aestronglyMeasurable hfs
  have h2 : ∫ x, f x ∂Riemannian.volumeMeasure g ≤ ‖smoothFunToL2 g s‖ ^ 2 := by
    rw [norm_smoothFunToL2_sq]
    exact integral_mono hf hint fun x => indicator_le_self' (fun _ _ => by positivity) x
  have h3 : ∫ z in P.chart.target, P.density g z • f (P.chart.symm z) =
      ∫ z in K, P.density g z * ‖s.1 (P.chart.symm z)‖ ^ 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero P.chart.open_target.measurableSet hKP]
    · exact setIntegral_congr_fun hK.measurableSet fun z hz => by
        simp [f, indicator_of_mem (mem_image_of_mem P.chart.symm hz)]
    · rintro z ⟨hz, hzK⟩
      have : P.chart.symm z ∉ P.chart.symm '' K := by
        rintro ⟨w, hw, hwz⟩
        exact hzK (P.chart.symm.injOn (hKP hw) hz hwz ▸ hw)
      simp [f, this]
  have hc : ContinuousOn (fun z => ‖s.1 (P.chart.symm z)‖ ^ 2) K :=
    ((hs.comp_continuousOn (P.chart.continuousOn_symm.mono hKP)).norm.pow 2)
  have hA0 : ∀ z ∈ K, 1 ≤ max A 0 * P.density g z := fun z hz => by
    rw [← div_le_iff₀ (P.density_pos g (hKP hz)), one_div]
    exact ((le_abs_self _).trans (hA z hz)).trans (le_max_left A 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h3.symm.trans h1.symm).trans_le h2)
    (le_max_right A 0))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hc.integrableOn_compact hK) ((((P.contDiffOn_density
    g).continuousOn.mono hKP).mul hc).const_smul (max A 0) |>.integrableOn_compact hK)
    hK.measurableSet fun z hz => ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (hA0 z hz)

variable (𝕜) in
/-- In the part of a patch where the cut-off is one the composites of the derivations, up to the
order `k`, of the smooth functions in the unit ball of order `k` are bounded. -/
theorem isBddSobolev_patchDerivList (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M)
    (hθ : tsupport θ ⊆ P.chart.source) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hUP : U ⊆ P.chart.target) (h1 : ∀ z ∈ U, θ (P.chart.symm z) = 1) {k : ℕ} (j : ℕ)
    (L : List (Fin n)) (hL : L.length + j ≤ k) :
    DiracSystem.IsBddSobolev volume (Pi.basisFun ℝ (Fin n)) U j
      fun (s : {s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) // ‖toModel g k s‖ ≤ 1})
        z => (patchDerivList θ P hθ L s.1).1 (P.chart.symm z) := by
  have hsm : ∀ s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      ContDiffOn ℝ ∞ (fun z => (s.1 (P.chart.symm z) : 𝕜)) U := fun s =>
    (contDiffOn_comp_symm P (mem_contMDiffSections_trivial_iff.1 s.2)).mono hUP
  induction j generalizing L with
  | zero =>
    refine ⟨fun s => hsm _, fun s => (hsm _).continuousOn, fun K hK hKU => ?_⟩
    obtain ⟨C, hC⟩ := exists_setIntegral_patch_le (𝕜 := 𝕜) g P hK (hKU.trans hUP)
    let D : SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k :=
      ⟨patchDerivList θ P hθ L, (isDifferentialOperator_patchDerivList θ P hθ L).mono (by omega)⟩
    refine ⟨|C| * ‖modelComponent g D‖ ^ 2, fun s => (hC _).trans ?_⟩
    have h2 := (modelComponent g D).le_of_opNorm_le_of_le le_rfl s.2
    rw [modelComponent_toModel, mul_one] at h2
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity)
      (abs_nonneg C)
  | succ j ih =>
    refine ⟨(ih L (by omega)).mono (Nat.zero_le _), fun i => ?_⟩
    refine (ih (i :: L) (by simp; omega)).congr hU fun s z hz => ?_
    show Manifold.patchDerivFun θ P (Pi.single i 1) _ _ = _
    rw [Manifold.patchDerivFun, h1 z hz, one_smul, P.chart.right_inv (hUP hz)]
    simp [Function.comp_def]

variable (𝕜) in
/-- The evaluations at the points of a patch are functionals on the Sobolev spaces of high order
that are of class `C^j` in the point. -/
theorem exists_evaluation (P : Patch n M) {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ P.chart.target) (j : ℕ) :
    ∃ (k : ℕ) (L : (Fin n → ℝ) → SobolevModel g 𝕜 k →L[ℝ] 𝕜), ContDiffAt ℝ j L z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ∀ s, L z (toModel g k s) = s.1 (P.chart.symm z) := by
  obtain ⟨θ, hθ1, hθ⟩ := exists_cutoff_one_near (n := n)
    (isClosed_singleton (x := P.chart.symm z₀)) P.chart.open_source
    (singleton_subset_iff.2 (P.chart.map_target hz₀))
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (hθ1 _ rfl)
  set U : Set (Fin n → ℝ) := P.chart.target ∩ P.chart.symm ⁻¹' V
  have hU : IsOpen U := P.chart.isOpen_inter_preimage_symm hVo
  have hz : z₀ ∈ U := ⟨hz₀, hzV⟩
  set k := j + 1 + n
  have hb := isBddSobolev_patchDerivList g 𝕜 θ P hθ hU inter_subset_left (fun z hz => hV _ hz.2)
    (k := k) k [] (by simp)
  let e : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[ℝ] SobolevModel g 𝕜 k :=
    (toModel g k).restrictScalars ℝ
  let f : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[ℝ] (Fin n → ℝ) → 𝕜 :=
    { toFun := fun s z => s.1 (P.chart.symm z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨L, hL, hLe⟩ := ContinuousLinearMap.exists_contDiffOn_extension (e := e) j hU
    (denseRange_toModel (𝕜 := 𝕜) g k) f (fun s => (contDiffOn_comp_symm P
      (mem_contMDiffSections_trivial_iff.1 s.2)).mono inter_subset_left) fun i hi K hK hKU => by
    obtain ⟨C, hC⟩ := hb.exists_norm_iteratedFDeriv_le_of_le hU (j := i)
      (by rw [Fintype.card_fin]; omega) hK hKU
    refine ⟨C, fun s x hx => ?_⟩
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hp : 0 < ‖toModel g k s‖ :=
      norm_pos_iff.2 ((map_ne_zero_iff _ (toModel_injective g k)).2 hs)
    have h := hC ⟨((‖toModel g k s‖⁻¹ : ℝ) : 𝕜) • s, by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hp),
        inv_mul_cancel₀ hp.ne']⟩ x hx
    have he : (fun z => (patchDerivList θ P hθ [] (((‖toModel g k s‖⁻¹ : ℝ) : 𝕜) • s)).1
        (P.chart.symm z)) = ‖toModel g k s‖⁻¹ • f s := funext fun z =>
      (RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖toModel g k s‖⁻¹ (s.1 (P.chart.symm z))).symm
    have hd : ContDiffAt ℝ i (f s) x := (((contDiffOn_comp_symm P
      (mem_contMDiffSections_trivial_iff.1 s.2)).contDiffAt
        (P.chart.open_target.mem_nhds (hKU hx).1))).of_le (by exact_mod_cast le_top)
    rw [he, iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp, mul_comm] at h
    exact h
  exact ⟨k, L, hL.contDiffAt (hU.mem_nhds hz), by
    filter_upwards [hU.mem_nhds hz] with z hz s using hLe z hz s⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set Y}

/-- Smooth functions that depend smoothly on a parameter as elements of every Sobolev space are
smooth in the parameter and the point together. -/
theorem isSmoothFamily_of_contDiffOn_toModel (hO : IsOpen O)
    {u : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hu : ∀ k, ContDiffOn ℝ ∞ (fun y => toModel g k (u y)) O) :
    IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (u y).1 := by
  refine isSmoothFamily_of_patch hO fun x => Or.inr ?_
  obtain ⟨P, hP, -⟩ := exists_patch (n := n) x univ_mem
  refine ⟨P, fun q => (u q.1).1 (P.chart.symm q.2), hP, ?_, ?_⟩
  · rintro ⟨y, z⟩ ⟨hy, hz⟩
    refine (contDiffAt_infty.2 fun j => ?_).contDiffWithinAt
    obtain ⟨k, L, hL, hLe⟩ := exists_evaluation g 𝕜 P hz j
    have h1 : ContDiffAt ℝ j (fun q : Y × (Fin n → ℝ) => L q.2 (toModel g k (u q.1))) (y, z) :=
      (hL.comp (y, z) contDiffAt_snd).clm_apply
        ((((hu k).contDiffAt (hO.mem_nhds hy)).of_le (by exact_mod_cast le_top)).comp (y, z)
          contDiffAt_fst)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hLe] with q hq using (hq _).symm
  · filter_upwards [P.chart.open_source.mem_nhds hP] with x' hx' y _
    rw [P.chart.left_inv hx']

end FurtherTheory.Faithful

end
