/-
Face functions of a trisection, patched from local ones.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Patching.Local

/-!
# Global face functions

Local face functions are multiplied by bump functions and added.  The sums keep the signs on the
pieces, and at a zero on a face their differentials are combinations with non-negative coefficients
of differentials which are non-negative in a common direction, one of them positive there.  On the
surface the common directions are the three rays between the sector blocks, and the two conditions
at each ray make any two of the sums independent.

## Main results

* `HandleCalculus.Trisect.exists_isFaceFunctions`: every trisection has face functions.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {φ : EuclideanSpace ℝ (Fin 4) → M} {z : EuclideanSpace ℝ (Fin 4)}

/-- A function with vanishing derivative in a parametrisation has no differential. -/
theorem differential_eq_zero_of_comp {f : M → ℝ} {ψ : M → EuclideanSpace ℝ (Fin 4)} {y : M}
    (hψ : MDifferentiableAt (𝓡 4) (𝓡 4) ψ y) (hzy : ψ y = z) (hinv : ∀ᶠ y' in 𝓝 y, φ (ψ y') = y')
    (hf : DifferentiableAt ℝ (f ∘ φ) z) (h : fderiv ℝ (f ∘ φ) z = 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) f y = 0 := by
  subst hzy
  have heq : (f ∘ φ) ∘ ψ =ᶠ[𝓝 y] f := hinv.mono fun y' hy' => congrArg f hy'
  have hm : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f y = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) ((f ∘ φ) ∘ ψ) y :=
    heq.mfderiv_eq.symm
  ext v
  rw [differential, hm, mfderiv_comp y hf.mdifferentiableAt hψ, mfderiv_eq_fderiv, h]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A function which is not negative where another is positive has a derivative which is not
negative along every direction in which the other increases. -/
theorem fderiv_nonneg_of_pos_imp {G₀ G : EuclideanSpace ℝ (Fin 4) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin 4)} (hG₀ : DifferentiableAt ℝ G₀ z) (h₀ : G₀ z = 0)
    (hG : DifferentiableAt ℝ G z) (h : G z = 0) (hξ : 0 < fderiv ℝ G₀ z ξ)
    (himp : ∀ᶠ u in 𝓝 z, 0 < G₀ u → 0 ≤ G u) : 0 ≤ fderiv ℝ G z ξ := by
  refine nonneg_of_eventually_nonneg_line hG h ?_
  have hd : HasDerivAt (fun t : ℝ => G₀ (z + t • ξ)) (fderiv ℝ G₀ z ξ) 0 :=
    hG₀.hasFDerivAt.hasLineDerivAt ξ
  have ht : Tendsto (fun t : ℝ => z + t • ξ) (𝓝[>] 0) (𝓝 z) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  have hs := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => (mem_Ioi.1 ht).ne')).eventually
      (eventually_gt_nhds hξ)
  filter_upwards [hs, ht.eventually himp, self_mem_nhdsWithin] with t hst hit (ht0 : 0 < t)
  refine hit ?_
  simp only [slope_def_field, zero_smul, add_zero, h₀, sub_zero] at hst
  exact (div_pos_iff_of_pos_right ht0).1 hst

variable {ι : Type*} {s : Finset ι} {ρ : ι → M → ℝ} {V : ι → Set M} {w : ι → M → ℝ}

/-- At a common zero of the summands the derivative of a patched function is the combination of
their derivatives. -/
theorem hasFDerivAt_patch (hρ : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ V i) (hV : ∀ i, IsOpen (V i))
    (hw : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w i) (V i))
    (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ z) (h0 : ∀ i, φ z ∈ V i → w i (φ z) = 0) :
    HasFDerivAt ((fun y => ∑ i ∈ s, ρ i y * w i y) ∘ φ)
      (∑ i ∈ s, ρ i (φ z) • fderiv ℝ (w i ∘ φ) z) z := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  by_cases hi : φ z ∈ tsupport (ρ i)
  · have hdw : DifferentiableAt ℝ (w i ∘ φ) z := mdifferentiableAt_iff_differentiableAt.1
      ((((hw i).contMDiffAt ((hV i).mem_nhds (hsupp i hi))).mdifferentiableAt
        (by simp)).comp z hφ)
    have hdρ : DifferentiableAt ℝ (ρ i ∘ φ) z := mdifferentiableAt_iff_differentiableAt.1
      (((hρ i _).mdifferentiableAt (by simp)).comp z hφ)
    exact (hdρ.hasFDerivAt.mul hdw.hasFDerivAt).congr_fderiv
      (by simp [h0 i (hsupp i hi)])
  · have hz : (ρ i ∘ φ) =ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hi).comp_tendsto hφ.continuousAt
    have h1 : ρ i (φ z) = 0 := image_eq_zero_of_notMem_tsupport hi
    rw [h1, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
      (hz.mono fun u hu => by simp at hu; simp [hu])

namespace IsLocalFaceFunctions

variable {T : Fin 3 → Set M} {V : Set M} {w : Fin 3 → M → ℝ} (hw : IsLocalFaceFunctions T V w)
  {c : Fin 3}
include hw

/-- A local face function composed with a parametrisation is differentiable. -/
theorem differentiableAt_comp (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ z) (hz : φ z ∈ V) :
    DifferentiableAt ℝ (w c ∘ φ) z :=
  mdifferentiableAt_iff_differentiableAt.1
    ((((hw.contMDiffOn c).contMDiffAt (hw.isOpen.mem_nhds hz)).mdifferentiableAt
      (by simp)).comp z hφ)

/-- A local face function vanishes on its face. -/
theorem eq_zero_of_mem_face {y : M} (hy : y ∈ V) (h : y ∈ T (c + 2) ∩ T c) : w c y = 0 :=
  (hw.sign c y hy h.2).2.2 h.1

/-- Along the rays of a trisection chart at a point of the surface a local face function is
critical on its face and increases into its piece. -/
theorem fderiv_faceRay (hφT : ∀ d, φ ⁻¹' T d = sectorBlock d)
    (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ 0) (hV : φ 0 ∈ V) (hS : φ 0 ∈ ⋂ d, T d) :
    fderiv ℝ (w c ∘ φ) 0 (faceRay c) = 0 ∧ 0 ≤ fderiv ℝ (w c ∘ φ) 0 (faceRay (c + 1)) ∧
      (fderiv ℝ (w c ∘ φ) 0 ≠ 0 → 0 < fderiv ℝ (w c ∘ φ) 0 (faceRay (c + 1))) := by
  have hblock : ∀ d v, v ∈ sectorBlock d → φ v ∈ T d := fun d v hv => by
    rw [← hφT d] at hv
    exact hv
  have hnear := hφ.continuousAt.eventually_mem (hw.isOpen.mem_nhds hV)
  refine derivative_of_blockSigns (hw.differentiableAt_comp hφ hV)
    (hw.eq_zero_of_mem_face hV ⟨mem_iInter.1 hS _, mem_iInter.1 hS _⟩) ?_ ?_
  · filter_upwards [hnear] with v hv hvc
    exact (hw.sign c _ hv (hblock c v hvc)).1
  · filter_upwards [hnear] with v hv hvc
    have := (hw.succ_sign (c + 2) _ hv (hblock _ v hvc)).1
    rwa [show c + 2 + 1 = c by fin_cases c <;> rfl] at this

/-- At a point of a face off the surface, other local face functions do not decrease where one of
them increases. -/
theorem fderiv_nonneg_of_pos {V' : Set M} {w' : Fin 3 → M → ℝ}
    (hw' : IsLocalFaceFunctions T V' w') (hT : ∀ y, ∃ d, y ∈ T d) (hC : IsClosed (T (c + 1)))
    (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ z) (hV : φ z ∈ V) (hV' : φ z ∈ V')
    (hy : φ z ∈ T (c + 2) ∩ T c) (hy' : φ z ∉ T (c + 1)) {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < fderiv ℝ (w c ∘ φ) z ξ) : 0 ≤ fderiv ℝ (w' c ∘ φ) z ξ := by
  refine fderiv_nonneg_of_pos_imp (hw.differentiableAt_comp hφ hV)
    (hw.eq_zero_of_mem_face hV hy) (hw'.differentiableAt_comp hφ hV')
    (hw'.eq_zero_of_mem_face hV' hy) hξ ?_
  filter_upwards [hφ.continuousAt.eventually_mem ((hw.isOpen.inter
    (hw'.isOpen.inter hC.isOpen_compl)).mem_nhds ⟨hV, hV', hy'⟩)] with v ⟨hv, hv', hv1⟩ hp
  obtain ⟨d, hd⟩ := hT (φ v)
  obtain rfl | rfl | rfl := (by decide : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2) c d
  · exact (hw'.sign d _ hv' hd).1
  · exact absurd hd hv1
  · have hle := (hw.succ_sign (c + 2) _ hv hd).1
    rw [show c + 2 + 1 = c by fin_cases c <;> rfl] at hle
    exact absurd hp hle.not_gt

end IsLocalFaceFunctions

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- **Every trisection has face functions.** -/
theorem exists_isFaceFunctions (hT : IsTrisection g k T) : ∃ u, IsFaceFunctions T u := by
  have : CompactSpace M := hT.compactSpace
  choose V w hxV hw using exists_isLocalFaceFunctions hT
  choose B _ hB using fun x =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) x).mem_iff.1
      ((hw x).isOpen.mem_nhds (hxV x))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | 0 < B x y})
    (fun x => isOpen_lt continuous_const (B x).continuous)
    fun y _ => mem_iUnion.2 ⟨y, show 0 < B y y by rw [(B y).eq_one]; exact one_pos⟩
  have hmem : ∀ i y, B i y ≠ 0 → y ∈ V i := fun i y h => hB i (subset_tsupport _ h)
  have hcov : ∀ y, ∃ i ∈ s, 0 < B i y ∧ y ∈ V i := fun y => by
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    exact ⟨i, hi, hiy, hmem i y (ne_of_gt hiy)⟩
  set u : Fin 3 → M → ℝ := fun c y => ∑ i ∈ s, B i y * w i c y with hu
  have hsm : ∀ c, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (u c) := fun c => by
    refine ContMDiff.sum fun i _ => contMDiff_of_tsupport fun y hy => ?_
    exact (B i).contMDiffAt.mul (((hw i).contMDiffOn c).contMDiffAt
      ((hw i).isOpen.mem_nhds (hB i (tsupport_mul_subset_left hy))))
  -- the terms have the signs of the sums
  have hsign : ∀ c, ∀ y ∈ T c, 0 ≤ u c y ∧ (u c y = 0 ↔ y ∈ T (c + 2)) := fun c y hy => by
    have hterm : ∀ i, 0 ≤ B i y * w i c y := fun i => by
      by_cases h : B i y = 0
      · simp [h]
      · exact mul_nonneg (B i).nonneg ((hw i).sign c y (hmem i y h) hy).1
    refine ⟨Finset.sum_nonneg fun i _ => hterm i, ?_, fun h2 => ?_⟩
    · intro h0
      obtain ⟨i, hi, hpos, hiV⟩ := hcov y
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h0 i hi
      exact ((hw i).sign c y hiV hy).2.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : B i y = 0
      · simp [h]
      · rw [((hw i).sign c y (hmem i y h) hy).2.2 h2, mul_zero]
  have hsucc : ∀ c, ∀ y ∈ T c, u (c + 1) y ≤ 0 ∧ (u (c + 1) y = 0 ↔ y ∈ T (c + 1)) :=
      fun c y hy => by
    have hterm : ∀ i, B i y * w i (c + 1) y ≤ 0 := fun i => by
      by_cases h : B i y = 0
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (B i).nonneg
          ((hw i).succ_sign c y (hmem i y h) hy).1
    refine ⟨Finset.sum_nonpos fun i _ => hterm i, ?_, fun h2 => ?_⟩
    · intro h0
      obtain ⟨i, hi, hpos, hiV⟩ := hcov y
      have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hterm i).1 h0 i hi
      exact ((hw i).succ_sign c y hiV hy).2.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : B i y = 0
      · simp [h]
      · rw [((hw i).succ_sign c y (hmem i y h) hy).2.2 h2, mul_zero]
  -- on a face the derivative is positive along a direction in which none of the terms decreases
  have hderiv : ∀ c {φ : EuclideanSpace ℝ (Fin 4) → M} {z ξ}, φ z ∈ T (c + 2) ∩ T c →
      MDifferentiableAt (𝓡 4) (𝓡 4) φ z →
      (∀ i, φ z ∈ V i → 0 ≤ fderiv ℝ (w i c ∘ φ) z ξ) →
      (∃ i ∈ s, 0 < B i (φ z) ∧ 0 < fderiv ℝ (w i c ∘ φ) z ξ) →
      0 < fderiv ℝ (u c ∘ φ) z ξ := by
    intro c φ z ξ hy hφ hnn ⟨i, hi, hBi, hdi⟩
    rw [(hasFDerivAt_patch (ρ := fun i => ⇑(B i)) (fun i => (B i).contMDiff) hB
      (fun i => (hw i).isOpen) (fun i => (hw i).contMDiffOn c) hφ
      fun i hiV => ((hw i).sign c _ hiV hy.2).2.2 hy.1).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, hi, mul_pos hBi hdi⟩
    by_cases h : B j (φ z) = 0
    · simp [h]
    · exact mul_nonneg (B j).nonneg (hnn j (hmem j _ h))
  -- on the surface
  have hray : ∀ y ∈ ⋂ c, T c, ∃ φ : EuclideanSpace ℝ (Fin 4) → M, φ 0 = y ∧
      MDifferentiableAt (𝓡 4) (𝓡 4) φ 0 ∧
      ∀ c, fderiv ℝ (u c ∘ φ) 0 (faceRay c) = 0 ∧
        0 < fderiv ℝ (u c ∘ φ) 0 (faceRay (c + 1)) := fun y hy => by
    obtain ⟨f, -, -, he, -, hcorner⟩ := hT.piece 0
    obtain ⟨q, hq, rfl⟩ : y ∈ f '' Trisection.model (k 0) := he.symm ▸ mem_iInter.1 hy 0
    obtain ⟨a, φ, -, -, ha0, -, ⟨ho, hl, hφT⟩, hfa⟩ := hcorner q hq hy
    have h00 : φ 0 = f q := by
      have h := hfa 0 le_rfl
      rwa [ha0, cornerMap_zero, eq_comm] at h
    have hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ 0 :=
      (hl 0).contMDiffAt.mdifferentiableAt (by simp)
    refine ⟨φ, h00, hφ, fun c => ?_⟩
    rw [← h00] at hy
    have hy' : φ 0 ∈ T (c + 2) ∩ T c := ⟨mem_iInter.1 hy _, mem_iInter.1 hy _⟩
    have hG := fun i (hi : φ 0 ∈ V i) => (hw i).fderiv_faceRay (c := c) hφT hφ hi hy
    refine ⟨?_, hderiv c hy' hφ (fun i hi => (hG i hi).2.1) ?_⟩
    · rw [(hasFDerivAt_patch (ρ := fun i => ⇑(B i)) (fun i => (B i).contMDiff) hB
        (fun i => (hw i).isOpen) (fun i => (hw i).contMDiffOn c) hφ
        fun i hiV => ((hw i).sign c _ hiV hy'.2).2.2 hy'.1).fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : B i (φ 0) = 0
      · simp [h]
      · rw [(hG i (hmem i _ h)).1, mul_zero]
    · obtain ⟨i, hi, hpos, hiV⟩ := hcov (φ 0)
      refine ⟨i, hi, hpos, (hG i hiV).2.2 fun h0 => ?_⟩
      exact (hw i).differential_ne_zero c _ hiV hy' (differential_eq_zero_of_comp
        ((PieceSplitting.contMDiffAt_invFun hl ho.injective 0).mdifferentiableAt (by simp))
        (leftInverse_invFun ho.injective 0)
        (eventually_of_mem (ho.isOpen_range.mem_nhds ⟨0, rfl⟩) fun v hv => invFun_eq hv)
        ((hw i).differentiableAt_comp hφ hiV) h0)
  refine ⟨u, hsm, fun y => ?_, fun c y hy => (hsign c y hy).1, fun c y hy => (hsign c y hy).2,
    fun c y hy => (hsucc c y hy).1, fun c y hy => (hsucc c y hy).2, fun c y hy => ?_,
    fun y hy => ?_⟩
  · simp only [hu, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : B i y = 0
    · simp [h]
    · rw [(hw i).sum_eq_zero y (hmem i y h), mul_zero]
  · by_cases hyS : y ∈ ⋂ c, T c
    · obtain ⟨φ, rfl, hφ, hr⟩ := hray y hyS
      intro h0
      refine (hr c).2.ne' ?_
      rw [fderiv_comp_apply_differential ((hsm c _).mdifferentiableAt (by simp)) hφ, h0]
      rfl
    have hy1 : y ∉ T (c + 1) := fun h => hyS (mem_iInter.2 fun d => by
      obtain rfl | rfl | rfl := (by decide : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2) c d
      exacts [hy.2, h, hy.1])
    set e := chartAt (EuclideanSpace ℝ (Fin 4)) y
    have hey : e.symm (e y) = y := e.left_inv (mem_chart_source _ y)
    have hφ : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm (e y) :=
      ((contMDiffOn_chart_symm (n := (∞ : WithTop ℕ∞))).contMDiffAt
        (e.open_target.mem_nhds (mem_chart_target _ y))).mdifferentiableAt (by simp)
    have hy' : e.symm (e y) ∈ T (c + 2) ∩ T c := by rwa [hey]
    obtain ⟨i, hi, hpos, hiV⟩ := hcov y
    rw [← hey] at hpos hiV hy1
    obtain ⟨ξ, hξ⟩ : ∃ ξ, 0 < fderiv ℝ (w i c ∘ e.symm) (e y) ξ := by
      by_contra! hcon
      refine (hw i).differential_ne_zero c y (hey ▸ hiV) hy (differential_eq_zero_of_comp
        (mdifferentiableAt_atlas (chart_mem_atlas _ y) (mem_chart_source _ y)) rfl
        (eventually_of_mem (e.open_source.mem_nhds (mem_chart_source _ y)) fun v hv =>
          e.left_inv hv) ((hw i).differentiableAt_comp hφ hiV)
        (ContinuousLinearMap.ext fun v => ?_))
      have h1 := hcon (-v)
      rw [map_neg] at h1
      exact le_antisymm (hcon v) (by simpa using neg_nonpos.1 h1)
    intro h
    refine (hderiv c hy' hφ (fun j hj => (hw i).fderiv_nonneg_of_pos (hw j)
      (fun x => mem_iUnion.1 (hT.iUnion_eq.ge (mem_univ x))) (hT.isClosed_piece _) hφ hiV hj
      hy' hy1 hξ) ⟨i, hi, hpos, hξ⟩).ne' ?_
    rw [fderiv_comp_apply_differential ((hsm c _).mdifferentiableAt (by simp)) hφ]
    rw [← hey] at h
    rw [h]
    rfl
  · obtain ⟨φ, rfl, hφ, hr⟩ := hray y hy
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    have hev : ∀ v, p * fderiv ℝ (u 1 ∘ φ) 0 v + q * fderiv ℝ (u 2 ∘ φ) 0 v = 0 := fun v => by
      rw [fderiv_comp_apply_differential ((hsm 1 _).mdifferentiableAt (by simp)) hφ,
        fderiv_comp_apply_differential ((hsm 2 _).mdifferentiableAt (by simp)) hφ]
      exact DFunLike.congr_fun hpq _
    have h1 := hev (faceRay 1)
    have h2 := hev (faceRay 2)
    rw [(hr 1).1, mul_zero, zero_add] at h1
    have hneg : fderiv ℝ (u 2 ∘ φ) 0 (faceRay 1) = -fderiv ℝ (u 2 ∘ φ) 0 (faceRay 0) := by
      rw [show faceRay 1 = -faceRay 0 + -faceRay 2 by
        rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero]
        simpa [add_comm, add_left_comm, sub_eq_add_neg] using faceRay_sum, map_add, map_neg,
        map_neg, (hr 2).1, neg_zero, add_zero]
    have hq : q = 0 := (mul_eq_zero.1 h1).resolve_right
      (hneg ▸ neg_ne_zero.2 (hr 2).2.ne')
    rw [hq, zero_mul, add_zero] at h2
    exact ⟨(mul_eq_zero.1 h2).resolve_right (hr 1).2.ne', hq⟩

end HandleCalculus.Trisect

end
