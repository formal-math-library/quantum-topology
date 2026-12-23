/-
Kähler forms of the resolved conifold given by potentials that are homogeneous at infinity.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Potential

/-!
# Potentials that are homogeneous at infinity

A function `g` of matrices is homogeneous of degree zero at infinity when the functions
`W ↦ g (W / ν)` have a smooth extension to `ν = 0` off the zero matrix.

## Main results

* `FurtherProofs.OoguriVafa.isKahlerForm_add`: the form of a potential that is less than the form
  of the cone keeps the standard form Kähler.
* `FurtherProofs.OoguriVafa.exists_isKahlerForm_add`: a small multiple of the form of such a
  potential keeps the standard form Kähler.
* `FurtherProofs.OoguriVafa.isAsymptoticToConeForm_add`: it keeps the standard form asymptotic to
  the form of the cone.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

section Slice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ × E → F} {U : Set (ℝ × E)}

/-- The derivatives of a slice of a smooth function are at most those of the function. -/
theorem norm_iteratedFDeriv_slice_le (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {p : ℝ × E}
    (hp : p ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f (p.1, y)) p.2‖ ≤ ‖iteratedFDeriv ℝ k f p‖ := by
  let T : ℝ × E → ℝ × E := fun q => (p.1, 0) + q
  have hT : ContDiff ℝ ∞ T := contDiff_const.add contDiff_id
  have hTU : IsOpen (T ⁻¹' U) := hU.preimage hT.continuous
  have hi : IsOpen (ContinuousLinearMap.inr ℝ ℝ E ⁻¹' (T ⁻¹' U)) :=
    hTU.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
  have hTp : T (ContinuousLinearMap.inr ℝ ℝ E p.2) = p := by simp [T]
  have hm : ContinuousLinearMap.inr ℝ ℝ E p.2 ∈ T ⁻¹' U := by
    rw [mem_preimage, hTp]
    exact hp
  have h1 := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right
    (hf.comp hT.contDiffOn (mapsTo_preimage T U)) hTU.uniqueDiffOn hi.uniqueDiffOn hm
    (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hi hm, iteratedFDerivWithin_of_isOpen k hTU hm] at h1
  have h2 : iteratedFDeriv ℝ k (f ∘ T) (ContinuousLinearMap.inr ℝ ℝ E p.2) =
      iteratedFDeriv ℝ k f p :=
    (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) k (p.1, (0 : E)) _).trans
      (congrArg (iteratedFDeriv ℝ k f) hTp)
  have h3 : (fun y => f (p.1, y)) = (f ∘ T) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext y
    simp [T]
  rw [h3, h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)

/-- The derivatives of the slices of a smooth function are bounded on compact sets. -/
theorem exists_norm_iteratedFDeriv_slice_le (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∃ C, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (fun y => f (p.1, y)) p.2‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) K := fun p hp =>
    (((hf.contDiffAt (hU.mem_nhds (hKU hp))).iteratedFDeriv_right (m := 0)
      (by exact_mod_cast le_top)).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨C, fun p hp => (norm_iteratedFDeriv_slice_le hU hf (hKU hp) k).trans (hC p hp)⟩

/-- The derivatives of the slices of a smooth function are smooth. -/
theorem contDiffOn_fderiv_slice (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun y => f (p.1, y)) p.2) U := fun p hp => by
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × E) (y : E) => f (q.1, y)) (p, p.2) :=
    (hf.contDiffAt (hU.mem_nhds hp)).comp (p, p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv h contDiffAt_snd (by simp)).contDiffWithinAt

end Slice

section Hessian

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {g : M → ℝ} {Γ : ℝ × M → ℝ}

/-- The second derivative of a slice of the extended potential. -/
def sliceHessian (Γ : ℝ × M → ℝ) (p : ℝ × M) : M →L[ℝ] M →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ fun W => Γ (p.1, W)) p.2

/-- The second derivative of a slice is smooth off the zero matrix. -/
theorem contDiffOn_sliceHessian (hΓ : ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0}) :
    ContDiffOn ℝ ∞ (sliceHessian Γ) {p | p.2 ≠ 0} := by
  have hU : IsOpen {p : ℝ × M | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  exact contDiffOn_fderiv_slice hU (contDiffOn_fderiv_slice hU hΓ)

/-- The second derivative of the potential at a multiple of a matrix. -/
theorem fderiv_fderiv_smul (h : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) {ν : ℝ}
    (hν : ν ∈ Ioc (0 : ℝ) 1) (W : M) :
    (ν⁻¹ * ν⁻¹) • fderiv ℝ (fderiv ℝ g) (ν⁻¹ • W) = sliceHessian Γ (ν, W) := by
  have h1 : (fun W => Γ (ν, W)) = fun W => g (ν⁻¹ • W) := funext fun W => (h ν hν W).symm
  have h2 : fderiv ℝ (fun W => g (ν⁻¹ • W)) = ν⁻¹ • fun W => fderiv ℝ g (ν⁻¹ • W) :=
    funext fun W => fderiv_comp_smul (f := g) ν⁻¹
  rw [sliceHessian]
  simp only [h1, h2]
  rw [fderiv_const_smul_field (F := M →L[ℝ] ℝ), Pi.smul_apply, fderiv_comp_smul, smul_smul]

/-- The second derivative of a potential that is homogeneous at infinity is bounded. -/
theorem exists_norm_fderiv_fderiv_le [ProperSpace M] (hg : ContDiff ℝ ∞ g)
    (hΓ : ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0})
    (h : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) :
    ∃ C, ∀ W u v, ‖fderiv ℝ (fderiv ℝ g) W u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : M) 1).exists_bound_of_continuousOn
    (((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous.continuousOn)
  have hs : ContinuousOn (sliceHessian Γ) (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
    (contDiffOn_sliceHessian hΓ).continuousOn.mono fun p hp =>
      ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
    (E := M →L[ℝ] M →L[ℝ] ℝ) hs
  refine ⟨max C D, fun W u v => ?_⟩
  rcases le_total ‖W‖ 1 with hW | hW
  · exact (ContinuousLinearMap.le_opNorm₂ _ u v).trans (by
      gcongr
      exact (hC W (by simpa using hW)).trans (le_max_left _ _))
  have h0 : 0 < ‖W‖ := one_pos.trans_le hW
  have hν : ‖W‖⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.2 h0, inv_le_one_of_one_le₀ hW⟩
  have h1 : ‖sliceHessian Γ (‖W‖⁻¹, ‖W‖⁻¹ • W) u v‖ ≤ D * ‖u‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ u v).trans (by
      gcongr
      exact hD _ ⟨⟨hν.1.le, hν.2⟩, by simp [norm_smul, h0.ne']⟩)
  rw [← fderiv_fderiv_smul h hν, inv_inv, smul_inv_smul₀ h0.ne', smul_apply, smul_apply,
    norm_smul] at h1
  refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (h1.trans (by
    gcongr
    exact le_max_right _ _))
  rw [norm_mul, norm_norm]
  exact one_le_mul_of_one_le_of_one_le hW hW

end Hessian

variable {g : (Fin 2 → Fin 2 → ℂ) → ℝ} {Γ : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ}

/-- The square of the norm of a matrix is at most the sum of the squares of its entries. -/
theorem norm_sq_le_sum_normSq (W : Fin 2 → Fin 2 → ℂ) :
    ‖W‖ ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (W i j) := by
  have h0 : ∀ i, 0 ≤ ∑ j, Complex.normSq (W i j) := fun i =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => h0 i)).1 ?_
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (W i j)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i))

/-- The cone form on a vector and its multiple by `i`. -/
theorem coneForm_self (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    coneForm ![v, complexStructure x v] = (1 / 2) * ∑ i, ∑ j, Complex.normSq (v.2 i j) := by
  simp [coneForm_apply, complexStructure, Fin.sum_univ_two, Complex.normSq_apply]

/-- The form of a potential with a bounded second derivative is at most a multiple of the form of
the cone. -/
theorem exists_abs_potentialForm_le_of_bounded (hg : ContDiff ℝ ∞ g)
    (h : ∃ C, ∀ W u v, ‖fderiv ℝ (fderiv ℝ g) W u v‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃ C > 0, ∀ x v, |potentialForm g x ![v, complexStructure x v]| ≤
      C * coneForm ![v, complexStructure x v] := by
  obtain ⟨C, hC⟩ := h
  refine ⟨4 * (|C| + 1), by positivity, fun x v => ?_⟩
  have hI : ‖Complex.I • v.2‖ = ‖v.2‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := hC x.2 (Complex.I • v.2) (Complex.I • v.2)
  have h2 := hC x.2 v.2 v.2
  rw [hI] at h1
  rw [potentialForm_self hg, coneForm_self]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : C * ‖v.2‖ * ‖v.2‖ ≤ (|C| + 1) * ∑ i, ∑ j, Complex.normSq (v.2 i j) := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul ((le_abs_self C).trans (by linarith)) (norm_sq_le_sum_normSq _)
      (sq_nonneg _) (by positivity)
  linarith

/-- The form of a potential that is homogeneous at infinity is at most a multiple of the form of the
cone. -/
theorem exists_abs_potentialForm_le (hg : ContDiff ℝ ∞ g) (hΓ : ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0})
    (h : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) :
    ∃ C > 0, ∀ x v, |potentialForm g x ![v, complexStructure x v]| ≤
      C * coneForm ![v, complexStructure x v] :=
  exists_abs_potentialForm_le_of_bounded hg (exists_norm_fderiv_fderiv_le hg hΓ h)

/-- The form of a potential that is less than the form of the cone can be added to the standard
Kähler form. -/
theorem isKahlerForm_add (hg : ContDiff ℝ ∞ g) {C c t : ℝ} (hC : ∀ x v,
      |potentialForm g x ![v, complexStructure x v]| ≤ C * coneForm ![v, complexStructure x v])
    (hc : 0 < c) (ht : |t| * C < 1) :
    IsKahlerForm fun x => standardForm c x + t • potentialForm g x := by
  have hP := contDiff_potentialForm hg
  have hS := contDiff_standardForm c
  refine ⟨hS.add (hP.const_smul t), fun x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := (standardForm_isKahlerForm c hc).2 x hx
  refine ⟨fun u hu v hv w hw => ?_, fun u hu v hv => ?_, fun v hv hv0 => ?_⟩
  · rw [extDeriv_fun_add (hS.differentiable (by simp) x)
      ((hP.const_smul t).differentiable (by simp) x),
      show extDeriv (fun y => t • potentialForm g y) x = 0 from
        (extDeriv_smul t (potentialForm g)).trans (by rw [extDeriv_potentialForm hg]; simp),
      add_zero]
    exact h1 u hu v hv w hw
  · rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply, h2 u hu v hv,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      potentialForm_complexStructure hg]
  · have hd : 0 < 1 - |t| * C := sub_pos.2 ht
    have h3 := mul_pos hd
      (((standardForm_isKahlerForm _ (div_pos hc hd)).2 x hx).2.2 v hv hv0)
    have h4 := abs_le.1 ((abs_mul t _).le.trans (mul_le_mul_of_nonneg_left (hC x v) (abs_nonneg t)))
    simp only [standardForm, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hd.ne'] at h3 ⊢
    linarith [h4.1]

/-- A small multiple of the form of a potential that is homogeneous at infinity can be added to the
standard Kähler form. -/
theorem exists_isKahlerForm_add (hg : ContDiff ℝ ∞ g) (hΓ : ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0})
    (h : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) :
    ∃ ε > 0, ∀ c ∈ Ioo 0 ε, IsKahlerForm fun x => standardForm c x + c • potentialForm g x := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_potentialForm_le hg hΓ h
  refine ⟨C⁻¹, inv_pos.2 hC0, fun c hc => isKahlerForm_add hg hC hc.1 ?_⟩
  rw [abs_of_pos hc.1, ← lt_div_iff₀ hC0, one_div]
  exact hc.2

/-- The transition matches the derivatives of the radial flows. -/
theorem fderiv_retractedMap_liouvilleFlow (s : ℝ)
    {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hb : b ∈ regularSet)
    (u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ retractedMap (liouvilleFlow s b) (fderiv ℝ (liouvilleFlow s) b u) =
      conifoldFlow s (fderiv ℝ retractedMap b u) := by
  let M : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (Real.exp (s / 2) • ContinuousLinearMap.snd ℝ _ _)
  have h1 : retractedMap ∘ liouvilleFlow s = M ∘ retractedMap := funext fun y => by
    rw [Function.comp_apply, retractedMap, (liouvilleFlow_regularSet s y).1,
      conifoldMap_liouvilleFlow]
    rfl
  have h2 : DifferentiableAt ℝ (liouvilleFlow s) b :=
    (((ContinuousLinearMap.fst ℝ _ _).prod (Real.exp s • ContinuousLinearMap.snd ℝ _ _) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] _)).differentiableAt
  have h3 := fderiv_comp b ((contDiffAt_retractedMap _
    ((liouvilleFlow_regularSet s b).2 hb)).differentiableAt (by simp)) h2
  rw [h1, fderiv_comp b M.differentiableAt ((contDiffAt_retractedMap b hb).differentiableAt
    (by simp)), M.fderiv] at h3
  exact (DFunLike.congr_fun h3 u).symm

/-- The matrix of a point of the transition is not zero. -/
theorem snd_retractedMap_ne_zero {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hb : b ∈ regularSet) : (retractedMap b).2 ≠ 0 := fun h =>
  (conifoldMap_mem (cotangentRetraction_mem hb.1) hb.2).2
    ⟨(conifoldMap_mem (cotangentRetraction_mem hb.1) hb.2).1, h⟩

/-- The unit covectors of the sphere form a compact set. -/
theorem isCompact_unitCotangentSphere :
    IsCompact {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
  refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
    fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩
  exact ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- **The discrepancy of the standard form** with the form of a potential, moved by the Liouville
flow. -/
theorem pullbackTwoForm_conifoldDiscrepancy_add (hg : ContDiff ℝ ∞ g) (c t s : ℝ)
    {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hy : y ∈ regularSet) :
    pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
        standardForm c x + t • potentialForm g x) y =
      linePart c y + (t * Real.exp s) •
        hessianForm (fderiv ℝ (fderiv ℝ g) (Real.exp (s / 2) • (retractedMap y).2))
          (fderiv ℝ retractedMap y) := by
  have h1 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (standardForm c)) y =
      linePart c y := by
    rw [← linePart_liouvilleFlow c s y hy, pullbackTwoForm, pullbackTwoForm,
      conifoldDiscrepancy_standardForm c _ ((liouvilleFlow_regularSet s y).2 hy)]
  have h2 : retractedMap (liouvilleFlow s y) = conifoldFlow s (retractedMap y) := by
    rw [retractedMap, (liouvilleFlow_regularSet s y).1, conifoldMap_liouvilleFlow]
    rfl
  have h3 : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by rw [← Real.exp_add, add_halves]
  refine twoForm_ext fun u v => ?_
  have h4 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
      standardForm c x + t • potentialForm g x) y ![u, v] =
      pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (standardForm c)) y ![u, v] +
        t * potentialForm g (retractedMap (liouvilleFlow s y))
          ![fderiv ℝ retractedMap (liouvilleFlow s y) (fderiv ℝ (liouvilleFlow s) y u),
            fderiv ℝ retractedMap (liouvilleFlow s y) (fderiv ℝ (liouvilleFlow s) y v)] := by
    simp only [pullbackTwoForm_apply, conifoldDiscrepancy, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact add_sub_right_comm _ _ _
  rw [h4, h1, h2, fderiv_retractedMap_liouvilleFlow s hy, fderiv_retractedMap_liouvilleFlow s hy,
    potentialForm_apply hg]
  simp only [conifoldFlow, smul_comm Complex.I, map_smul, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hessianForm_apply, h3]
  ring

/-- **The form of a potential that is homogeneous at infinity** keeps the standard form asymptotic
to the form of the cone. -/
theorem isAsymptoticToConeForm_add (hg : ContDiff ℝ ∞ g) (hΓ : ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0})
    (h : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) (c t : ℝ) :
    IsAsymptoticToConeForm fun x => standardForm c x + t • potentialForm g x := by
  let f : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    linePart c p.2 + t • hessianForm (sliceHessian Γ (p.1, (retractedMap p.2).2))
      (fderiv ℝ retractedMap p.2)
  have hU : IsOpen {p : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) |
      p.2 ∈ regularSet} := isOpen_regularSet.preimage continuous_snd
  have hU' : IsOpen {p : ℝ × (Fin 2 → Fin 2 → ℂ) | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hf : ContDiffOn ℝ ∞ f {p | p.2 ∈ regularSet} := fun p hp => by
    have h1 := contDiffAt_retractedMap p.2 hp
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =>
        retractedMap q.2) p := h1.comp p contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =>
        fderiv ℝ retractedMap q.2) p := (h1.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd
    have h4 := ((contDiffOn_sliceHessian hΓ).contDiffAt (hU'.mem_nhds
      (show (p.1, (retractedMap p.2).2) ∈ {p : ℝ × (Fin 2 → Fin 2 → ℂ) | p.2 ≠ 0} from
        snd_retractedMap_ne_zero hp))).comp p (contDiffAt_fst.prodMk h2.snd)
    exact (((contDiffAt_linePart c p.2 hp).comp p contDiffAt_snd).add
      ((contDiffAt_hessianForm h4 h3).const_smul t)).contDiffWithinAt
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      a ∈ cotangentSphere ∧ ‖a.2‖ = 1}) := isCompact_Icc.prod isCompact_unitCotangentSphere
  refine ⟨1, one_pos, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_slice_le hU hf hK
    (fun p hp => mem_regularSet p.2 hp.2.1 fun h0 => by simpa [h0] using hp.2.2) k
  refine ⟨C, fun s hs a ha hp => ?_⟩
  have hν : Real.exp (-(s / 2)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hreg := mem_regularSet a ha (fun h0 => by simp [h0] at hp)
  have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
      standardForm c x + t • potentialForm g x) =ᶠ[𝓝 a] fun b => f (Real.exp (-(s / 2)), b) := by
    filter_upwards [isOpen_regularSet.mem_nhds hreg] with y hy
    rw [pullbackTwoForm_conifoldDiscrepancy_add hg c t s hy]
    refine congrArg (linePart c y + ·) (twoForm_ext fun u v => ?_)
    have h3 : sliceHessian Γ (Real.exp (-(s / 2)), (retractedMap y).2) =
        Real.exp s • fderiv ℝ (fderiv ℝ g) (Real.exp (s / 2) • (retractedMap y).2) := by
      rw [← fderiv_fderiv_smul h hν, ← Real.exp_neg, neg_neg, ← Real.exp_add, add_halves]
    simp only [h3, hessianForm_apply, ContinuousAlternatingMap.smul_apply, smul_apply, smul_eq_mul]
    ring
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa using hC (Real.exp (-(s / 2)), a) ⟨⟨hν.1.le, hν.2⟩, ha, hp⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
