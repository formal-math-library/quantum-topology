/-
Boxes across a level for the bend.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftShrink
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ModelBlocks

/-!
# Boxes across a level

A chart of a copy of a level and the flow give a chart of the manifold in which the level is
`x₃ = 0`, the cut is a multiple of `x₃` and the orbits keep the coordinates of the model of the
bend.  Its range is the whole space shrunk onto a box which holds the support of the bend.

## Main definitions and results

* `HandleCalculus.Trisect.boxShrink`: the shrinking onto the box.
* `HandleCalculus.Trisect.exists_collarBox`: the charts.
* `HandleCalculus.Trisect.contMDiff_extend_zero`: functions of compact support in a chart extend.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.BirthModel HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The first two coordinates. -/
def frontPair : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The last two coordinates. -/
def backPair : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 2, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

theorem frontPair_apply (x : EuclideanSpace ℝ (Fin 4)) : frontPair x = !₂[x 0, x 1] := rfl

theorem backPair_apply (x : EuclideanSpace ℝ (Fin 4)) : backPair x = !₂[x 2, x 3] := rfl

/-- The shrinking of the plane onto the disc of radius `ρ` fixing that of radius `ρ / 2`. -/
def discShrink (ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  softShrink ρ (ρ⁻¹ • w)

/-- The shrinking of space onto a product of two discs, fixing the support of the bend. -/
def boxShrink (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[discShrink 92 (frontPair x) 0, discShrink 92 (frontPair x) 1,
    discShrink 100000 (backPair x) 0, discShrink 100000 (backPair x) 1]

theorem frontPair_boxShrink (x : EuclideanSpace ℝ (Fin 4)) :
    frontPair (boxShrink x) = discShrink 92 (frontPair x) := by
  ext i; fin_cases i <;> simp [frontPair_apply, boxShrink]

theorem backPair_boxShrink (x : EuclideanSpace ℝ (Fin 4)) :
    backPair (boxShrink x) = discShrink 100000 (backPair x) := by
  ext i; fin_cases i <;> simp [backPair_apply, boxShrink]

theorem pairs_ext {x y : EuclideanSpace ℝ (Fin 4)} (h1 : frontPair x = frontPair y)
    (h2 : backPair x = backPair y) : x = y := by
  ext i
  have a := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) h1
  have b := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) h2
  fin_cases i
  · simpa [frontPair_apply] using a 0
  · simpa [frontPair_apply] using a 1
  · simpa [backPair_apply] using b 0
  · simpa [backPair_apply] using b 1

theorem norm_frontPair_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖frontPair x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [frontPair_apply, EuclideanSpace.real_norm_sq_eq]

theorem norm_backPair_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖backPair x‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  simp [backPair_apply, EuclideanSpace.real_norm_sq_eq]

theorem discShrink_eq {ρ : ℝ} (hρ : 0 < ρ) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ ρ / 2) :
    discShrink ρ w = w := by
  have h : ‖ρ⁻¹ • w‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_le_iff₀ hρ]
    linarith
  rw [discShrink, softShrink, softFactor_eq ρ h, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

/-- The shrinking multiplies the last two coordinates by a positive factor. -/
theorem exists_boxShrink_factor (x : EuclideanSpace ℝ (Fin 4)) :
    ∃ s : ℝ, 0 < s ∧ boxShrink x 2 = s * x 2 ∧ boxShrink x 3 = s * x 3 := by
  refine ⟨softFactor 100000 ((100000 : ℝ)⁻¹ • backPair x) * (100000 : ℝ)⁻¹,
    mul_pos (softFactor_pos (by norm_num) _) (by norm_num), ?_, ?_⟩ <;>
  simp [boxShrink, discShrink, softShrink, backPair_apply, mul_assoc]

theorem boxShrink_mem (x : EuclideanSpace ℝ (Fin 4)) :
    ‖frontPair (boxShrink x)‖ < 92 ∧ ‖backPair (boxShrink x)‖ < 100000 := by
  rw [frontPair_boxShrink, backPair_boxShrink]
  exact ⟨norm_softShrink_lt (by norm_num) _, norm_softShrink_lt (by norm_num) _⟩

theorem boxShrink_eq {x : EuclideanSpace ℝ (Fin 4)} (h1 : ‖frontPair x‖ ≤ 46)
    (h2 : ‖backPair x‖ ≤ 50000) : boxShrink x = x :=
  pairs_ext (by rw [frontPair_boxShrink, discShrink_eq (by norm_num) (by linarith)])
    (by rw [backPair_boxShrink, discShrink_eq (by norm_num) (by linarith)])

theorem injective_boxShrink : Injective boxShrink := fun x y h => by
  have hd : ∀ {ρ : ℝ}, 0 < ρ → Injective (discShrink ρ) := fun hρ a b e =>
    smul_right_injective _ (inv_pos.2 hρ).ne' (softShrink_injective hρ e)
  exact pairs_ext
      (hd (ρ := 92) (by norm_num) (by rw [← frontPair_boxShrink, h, frontPair_boxShrink]))
    (hd (ρ := 100000) (by norm_num) (by rw [← backPair_boxShrink, h, backPair_boxShrink]))

theorem isLocalDiffeomorph_boxShrink : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ boxShrink := by
  have hd : ∀ ρ : ℝ, ContDiff ℝ ∞ (discShrink ρ) := fun ρ =>
    (contDiff_softShrink ρ).comp (contDiff_id.const_smul ρ⁻¹)
  have hs : ContDiff ℝ ∞ boxShrink := by
    have hc : ∀ {ρ : ℝ} (P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
        ContDiff ℝ ∞ fun x => discShrink ρ (P x) j := fun P j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
        ((hd _).comp P.contDiff)
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [boxShrink]
    exacts [hc frontPair 0, hc frontPair 1, hc backPair 0, hc backPair 1]
  have hinj : ∀ {ρ : ℝ}, 0 < ρ → ∀ w, Injective (fderiv ℝ (discShrink ρ) w) := fun {ρ} hρ w => by
    have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (discShrink ρ) w :=
      IsLocalDiffeomorphAt.comp _ _
        ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 2))
          (Units.mk0 ρ⁻¹ (inv_pos.2 hρ).ne')).toDiffeomorph.isLocalDiffeomorph w)
        (isLocalDiffeomorph_softShrink hρ _)
    have h := (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    intro a b e
    refine h ?_
    show mfderiv (𝓡 2) (𝓡 2) (discShrink ρ) w a = mfderiv (𝓡 2) (𝓡 2) (discShrink ρ) w b
    rw [mfderiv_eq_fderiv]
    exact e
  intro x
  have hzero : ∀ {ρ : ℝ}, 0 < ρ → ∀ (P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ y, P (boxShrink y) = discShrink ρ (P y)) → ∀ v, fderiv ℝ boxShrink x v = 0 → P v = 0 :=
    fun {ρ} hρ P hP v hv => by
      have h1 := (P.hasFDerivAt.comp x (hs.differentiable (by simp) x).hasFDerivAt).unique
        ((((hd ρ).differentiable (by simp) (P x)).hasFDerivAt.comp x
            P.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall hP))
      have h2 := DFunLike.congr_fun h1 v
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h2
      exact hinj hρ _ (h2.symm.trans (map_zero _).symm)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hs.contMDiff y) ?_
  rw [mfderiv_eq_fderiv]
  have hi : Injective (fderiv ℝ boxShrink x) := (injective_iff_map_eq_zero _).2 fun v hv =>
    pairs_ext (by rw [hzero (by norm_num) _ frontPair_boxShrink v hv, map_zero])
      (by rw [hzero (by norm_num) _ backPair_boxShrink v hv, map_zero])
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ boxShrink x).toLinearMap)).1 hi⟩

/-- The coordinates of the model of the bend stay in the ball of radius `128` over the box. -/
theorem bendPoint_mem_closedBall {x : EuclideanSpace ℝ (Fin 4)} (h1 : ‖frontPair x‖ < 92)
    (h2 : ‖backPair x‖ < 100000) : bendPoint x ∈ closedBall 0 128 := by
  have hA : x 0 ^ 2 + x 1 ^ 2 ≤ 8464 := by
    rw [← norm_frontPair_sq]; nlinarith [norm_nonneg (frontPair x)]
  have hB : x 2 ^ 2 ≤ 100000 ^ 2 := by
    have := norm_backPair_sq x
    nlinarith [norm_nonneg (backPair x), sq_nonneg (x 3)]
  have hf := flat_bendPoint x
  have e1 : bendPoint x 1 = x 0 := by simp [bendPoint]
  have e2 : bendPoint x 2 = x 1 := by simp [bendPoint]
  rw [flat, e1, e2] at hf
  set u := bendPoint x 0
  have hu : |u| < 69 := by
    by_contra! hc
    have hx2 := abs_le.1 (abs_le_of_sq_le_sq hB (by norm_num))
    rcases le_abs.1 hc with hc | hc <;>
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 69) hc 3, sq_nonneg (x 0),
        sq_nonneg (x 1)]
  rw [mem_closedBall_zero_iff]
  have hn : ‖bendPoint x‖ ^ 2 ≤ 128 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, e1, e2]
    nlinarith [sq_abs u, abs_nonneg u]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function of compact support in an embedded space extends by zero. -/
theorem contMDiff_extend_zero [T2Space M] {Φ : EuclideanSpace ℝ (Fin 4) → M}
    (hΦ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Φ) (hinj : Injective Φ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (extend Φ f fun _ => 0) := by
  intro p
  by_cases hp : p ∈ Φ '' tsupport f
  · obtain ⟨x, -, rfl⟩ := hp
    have hl := hΦ x
    refine ((hf.contMDiff.contMDiffAt).comp (Φ x) hl.localInverse_contMDiffAt).congr_of_eventuallyEq
      ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
    rw [Function.comp_apply]
    conv_lhs => rw [← hl.localInverse_right_inv hz]
    exact hinj.extend_apply _ _ _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hsupp.image hΦ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hp]
      with z hz
    by_cases h : ∃ x, Φ x = z
    · obtain ⟨x, rfl⟩ := h
      rw [hinj.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun hx => hz (mem_image_of_mem _ hx)
    · rw [extend_apply' _ _ _ h]

variable [CompactSpace M]

/-- Near a level every orbit of it rises, uniformly. -/
theorem exists_collar (hflow : IsConvergentFlow X φ) (hh : IsFlowCut X h) :
    ∃ τ ε : ℝ, 0 < τ ∧ 0 < ε ∧ ∀ q, h q = 0 → StrictMonoOn (fun s => h (φ s q)) (Icc (-τ) τ) ∧
      (∀ s ∈ Icc (-τ) τ, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (φ s q) (X (φ s q))) ∧
      ε ≤ h (φ τ q) ∧ h (φ (-τ) q) ≤ -ε := by
  have hφ := hflow.isFlow
  have hL : IsCompact {q | h q = 0} :=
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
  have hr := continuous_differential_apply hflow.contMDiff_field hh.contMDiff
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 <|
    hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s q => 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (φ s q) (X (φ s q))) fun q hq =>
        ((hr.comp hφ.continuous).tendsto ((0 : ℝ), q)).eventually
          (eventually_gt_nhds (by simpa [hφ.map_zero] using hh.pos q hq))
  set τ := r / 2
  have hτ : 0 < τ := half_pos hr0
  have hd : ∀ q s, HasDerivAt (fun s => h (φ s q))
      (differential (𝓡 4) 𝓘(ℝ, ℝ) h (φ s q) (X (φ s q))) s := fun q s =>
    hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) q s
  have hrate : ∀ q, h q = 0 → ∀ s ∈ Icc (-τ) τ,
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (φ s q) (X (φ s q)) := fun q hq s hs => by
    refine hball ?_ q hq
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 hs).trans_lt (half_lt_self hr0)
  have hmono : ∀ q, h q = 0 → StrictMonoOn (fun s => h (φ s q)) (Icc (-τ) τ) := fun q hq =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hd q s).continuousAt.continuousWithinAt)
      fun s hs => by
        rw [(hd q s).deriv]
        exact hrate q hq s (interior_subset hs)
  have hc : ∀ s, Continuous fun q => h (φ s q) := fun s => hh.contMDiff.continuous.comp
    (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  obtain ⟨a, ha, ha'⟩ := hL.exists_forall_le' (a := 0) (hc τ).continuousOn fun q hq => by
    simpa [hφ.map_zero, show h q = 0 from hq] using hmono q hq h0 ⟨by linarith, le_rfl⟩ hτ
  obtain ⟨b, hb, hb'⟩ := hL.exists_forall_le' (a := 0) (hc (-τ)).neg.continuousOn fun q hq => by
    simpa [hφ.map_zero, show h q = 0 from hq] using
      hmono q hq ⟨le_rfl, by linarith⟩ h0 (by linarith : -τ < 0)
  exact ⟨τ, min a b, hτ, lt_min ha hb, fun q hq =>
      ⟨hmono q hq, hrate q hq, (min_le_left _ _).trans (ha' q hq),
    by have := hb' q hq; simp only [Pi.neg_apply] at this; linarith [min_le_right a b]⟩⟩

variable {N : ClosedOrientedManifold 3}

/-- Boxes across a level. -/
theorem exists_collarBox {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ} [Nonempty N.carrier]
    {κ : N.carrier → M} (hflow : IsConvergentFlow X φ) (hh : IsFlowCut X h)
    (hκ : IsLevelCopy κ h) {ψ : OpenPartialHomeomorph N.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N.carrier) (hball : closedBall 0 128 ⊆ ψ.target) :
    ∃ (C : Set M) (ε : ℝ), IsCompact C ∧ C ⊆ IsFlowCut.crossed φ h ∧ {x | h x = 0} ⊆ C ∧ 0 < ε ∧
      ∀ m : ℝ, 0 < m → 100000 ≤ m * ε → ∃ Φ : EuclideanSpace ℝ (Fin 4) → M,
        Topology.IsOpenEmbedding Φ ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Φ ∧
          ∀ x, Φ x ∈ C ∧ h (Φ x) = -(boxShrink x 3) / m ∧
            invFun κ (crossPoint φ h (Φ x)) = ψ.symm (bendPoint (boxShrink x)) := by
  have hφ := hflow.isFlow
  obtain ⟨τ, ε, hτ, hε, hcol⟩ := exists_collar hflow hh
  set C : Set M := (fun z : ℝ × M => φ z.1 z.2) '' (Icc (-τ) τ ×ˢ {q | h q = 0})
  have hC : IsCompact C := (isCompact_Icc.prod
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact).image hφ.continuous
  have hcross : ∀ {s : ℝ} {q : M}, h q = 0 → φ s q ∈ IsFlowCut.crossed φ h ∧
      crossPoint φ h (φ s q) = q ∧ IsFlowCut.crossTime φ h (φ s q) = s := fun {s q} hq => by
    obtain ⟨h1, h2⟩ := crossPoint_eq_of_flow_eq hh hφ (x := φ s q) (y := q) (t := -s)
      (hφ.neg_apply s q) hq
    exact ⟨h1, h2, hh.crossTime_eq hφ (by rw [hφ.neg_apply]; exact hq)⟩
  refine ⟨C, ε, hC, ?_, fun q hq => ⟨(0, q), ⟨⟨by linarith, hτ.le⟩, hq⟩, hφ.map_zero q⟩, hε,
    fun m hm hmε => ?_⟩
  · rintro _ ⟨⟨s, q⟩, ⟨-, hq⟩, rfl⟩
    exact (hcross hq).1
  set r : M → N.carrier := fun p => invFun κ (crossPoint φ h p)
  set E : M → EuclideanSpace ℝ (Fin 4) := fun p =>
    !₂[ψ (r p) 1, ψ (r p) 2, flat 1 (-1) (ψ (r p)), -m * h p] with hEdef
  set B : Set (EuclideanSpace ℝ (Fin 4)) := {x | ‖frontPair x‖ < 92 ∧ ‖backPair x‖ < 100000}
  have hB : IsOpen B := (isOpen_lt frontPair.continuous.norm continuous_const).inter
    (isOpen_lt backPair.continuous.norm continuous_const)
  have hr : ∀ p ∈ IsFlowCut.crossed φ h, ContMDiffAt (𝓡 4) (𝓡 3) ∞ r p := fun p hp =>
    (hκ.contMDiffOn_invFun hh (fun z hz => (contMDiffAt_crossPoint hh hφ hz).contMDiffWithinAt)
      fun z hz => apply_crossPoint hz).contMDiffAt ((isOpen_crossed hh hφ).mem_nhds hp)
  have hEs : ∀ p ∈ IsFlowCut.crossed φ h, r p ∈ ψ.source →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ E p := fun p hp hpψ => by
    have hc := (contMDiffAt_of_mem_maximalAtlas hψ hpψ).comp p (hr p hp)
    have hslice : ContDiff ℝ ∞ fun z : Space × ℝ => (!₂[z.1 1, z.1 2, flat 1 (-1) z.1, z.2] :
        EuclideanSpace ℝ (Fin 4)) := by
      refine contDiff_piLp' 2 fun i => ?_
      have hp' : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : Space × ℝ => z.1 j := fun j =>
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp contDiff_fst
      fin_cases i <;> simp
      exacts [hp' 1, hp' 2, (contDiff_flat 1 (-1)).comp contDiff_fst, contDiff_snd]
    exact hslice.contMDiff.contMDiffAt.comp p
      (hc.prodMk_space ((contMDiff_const.mul hh.contMDiff) p))
  set W : Set M := {p | p ∈ IsFlowCut.crossed φ h ∧ IsFlowCut.crossTime φ h p ∈ Ioo (-τ) τ ∧
    r p ∈ ψ.source ∧ E p ∈ B}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun p ⟨h1, h2, h3, h4⟩ => by
    filter_upwards [(isOpen_crossed hh hφ).mem_nhds h1,
      (hh.contMDiffAt_crossTime hφ h1).2.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h2),
      (hr p h1).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds h3),
      (hEs p h1 h3).continuousAt.preimage_mem_nhds (hB.mem_nhds h4)] with z a b c d
    exact ⟨a, b, c, d⟩
  -- every point of the box is attained
  have hsurj : ∀ x ∈ B, ∃ p ∈ W, E p = x := fun x hx => by
    have hy : bendPoint x ∈ ψ.target := hball (bendPoint_mem_closedBall hx.1 hx.2)
    set q := κ (ψ.symm (bendPoint x))
    have hq : h q = 0 := hκ.apply_eq_zero _
    obtain ⟨hmono, -, h1, h2⟩ := hcol q hq
    have hx3 : |x 3| < 100000 := by
      refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      have := norm_backPair_sq x
      nlinarith [norm_nonneg (backPair x), hx.2, sq_nonneg (x 2)]
    have ha : |-(x 3) / m| < ε := by
      rw [abs_div, abs_neg, abs_of_pos hm, div_lt_iff₀ hm]
      linarith
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Ioo (show -τ ≤ τ by linarith)
      (f := fun s => h (φ s q)) ((hh.contMDiff.continuous.comp (hφ.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn)
      (show -(x 3) / m ∈ Ioo (h (φ (-τ) q)) (h (φ τ q)) from
        ⟨h2.trans_lt (abs_lt.1 ha).1, (abs_lt.1 ha).2.trans_le h1⟩)
    obtain ⟨c1, c2, c3⟩ := hcross (s := s) hq
    have hrp : r (φ s q) = ψ.symm (bendPoint x) := by
      show invFun κ (crossPoint φ h (φ s q)) = _
      rw [c2]
      exact hκ.invFun_apply _
    have hEx : E (φ s q) = x := by
      simp only [hEdef, hrp, ψ.right_inv hy, flat_bendPoint,
        show h (φ s q) = -(x 3) / m from hsa]
      ext i
      fin_cases i <;> simp [bendPoint]
      field_simp
    exact ⟨φ s q, ⟨c1, by rw [c3]; exact hs, hrp ▸ ψ.map_target hy, hEx.symm ▸ hx⟩, hEx⟩
  have hinj : InjOn E W := fun p hp p' hp' e => by
    have hψe : ψ (r p) = ψ (r p') := by
      have e' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v j) e
      have := congrArg bendPoint e
      rw [hEdef] at this
      have hb : ∀ (y : Space) (a : ℝ), bendPoint !₂[y 1, y 2, flat 1 (-1) y, a] = y := fun y a => by
        rw [bendPoint, Homeomorph.symm_apply_eq]
        ext i
        fin_cases i <;> simp
      rwa [hb, hb] at this
    have hre : r p = r p' := ψ.injOn hp.2.2.1 hp'.2.2.1 hψe
    have hcp : crossPoint φ h p = crossPoint φ h p' := by
      rw [← hκ.apply_invFun (apply_crossPoint hp.1), ← hκ.apply_invFun (apply_crossPoint hp'.1)]
      exact congrArg κ hre
    set q := crossPoint φ h p with hqdef
    have hback : ∀ {z : M}, crossPoint φ h z = q → φ (IsFlowCut.crossTime φ h z) q = z :=
      fun {z} hz => by rw [← hz]; exact hφ.apply_neg _ z
    have hh3 : h p = h p' := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
      simpa [hEdef, hm.ne'] using this
    have hs : IsFlowCut.crossTime φ h p = IsFlowCut.crossTime φ h p' := by
      refine (hcol q (apply_crossPoint hp.1)).1.injOn (Ioo_subset_Icc_self hp.2.1)
        (Ioo_subset_Icc_self hp'.2.1) ?_
      show h (φ _ q) = h (φ _ q)
      rw [hback rfl, hback hcp.symm]
      exact hh3
    rw [← hback rfl, hs, hback hcp.symm]
  have hloc : ∀ p ∈ W, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ E p := fun p ⟨h1, h2, h3, h4⟩ => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [(isOpen_crossed hh hφ).mem_nhds h1,
        (hr p h1).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds h3)] with z a b
      exact hEs z a b
    -- the orbits of the points of the chart
    set y₀ := ψ (r p)
    set z₀ : EuclideanSpace ℝ (Fin 4) := !₂[y₀ 1, y₀ 2, flat 1 (-1) y₀,
      IsFlowCut.crossTime φ h p]
    set G : EuclideanSpace ℝ (Fin 4) → M := fun z => φ (z 3) (κ (ψ.symm (bendPoint z)))
    have hz₀ : bendPoint z₀ = y₀ := by
      rw [bendPoint, Homeomorph.symm_apply_eq]
      ext i
      fin_cases i <;> simp [z₀]
    have hG : ContMDiffAt (𝓡 4) (𝓡 4) ∞ G z₀ :=
      hφ.contMDiff.contMDiffAt.comp z₀
        (((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff
          z₀).prodMk ((hκ.contMDiff _).comp z₀
            (((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
              (ψ.open_target.mem_nhds (hz₀.symm ▸ ψ.map_source h3))).comp z₀
                (contDiff_bendPoint.contMDiff z₀))))
    have hG0 : G z₀ = p := by
      show φ (z₀ 3) (κ (ψ.symm (bendPoint z₀))) = p
      rw [hz₀, ψ.left_inv h3, hκ.apply_invFun (apply_crossPoint h1)]
      simp [z₀, crossPoint, hφ.apply_neg]
    set u : EuclideanSpace ℝ (Fin 4) → ℝ := fun z => -m * h (G z)
    have hcomp : E ∘ G =ᶠ[𝓝 z₀] fun z => !₂[z 0, z 1, z 2, u z] := by
      filter_upwards [contDiff_bendPoint.continuous.continuousAt.preimage_mem_nhds
        (ψ.open_target.mem_nhds (hz₀.symm ▸ ψ.map_source h3))] with z hz
      obtain ⟨-, c2, -⟩ := hcross (s := z 3) (hκ.apply_eq_zero (ψ.symm (bendPoint z)))
      have hrz : r (G z) = ψ.symm (bendPoint z) := by
        show invFun κ (crossPoint φ h (φ _ _)) = _
        rw [c2]
        exact hκ.invFun_apply _
      simp only [comp_apply, hEdef, hrz, ψ.right_inv hz, flat_bendPoint]
      ext i
      fin_cases i <;> simp [bendPoint, u]
    have hu : HasFDerivAt u (fderiv ℝ u z₀) z₀ :=
      ((contMDiffAt_const.mul (hh.contMDiff.contMDiffAt.comp z₀ hG)).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt
    have hu3 : fderiv ℝ u z₀ (EuclideanSpace.single 3 1) ≠ 0 := by
      have hline : HasDerivAt (fun t : ℝ => z₀ + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single 3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add z₀
      have h5 := hu.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have heq : (u ∘ fun t : ℝ => z₀ + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
          fun t => -m * h (φ t p) := funext fun t => by
        have hbp : bendPoint (z₀ + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = bendPoint z₀ :=
          by simp [bendPoint]
        show -m * h (G _) = _
        rw [← hG0]
        simp only [G, hbp, ← hφ.map_add]
        congr 3
        simp [add_comm]
      rw [heq] at h5
      have h6 := (hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) p 0).const_mul (-m)
      rw [h5.unique h6, hφ.map_zero]
      refine mul_ne_zero (neg_ne_zero.2 hm.ne') (ne_of_gt ?_)
      have hq := apply_crossPoint (φ := φ) h1
      have hpos := (hcol _ hq).2.1 _ (Ioo_subset_Icc_self h2)
      rwa [crossPoint, hφ.apply_neg] at hpos
    set P : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
    have hF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) =>
        (!₂[z 0, z 1, z 2, u z] : EuclideanSpace ℝ (Fin 4)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
          (fderiv ℝ u z₀ - P 3).smulRight (EuclideanSpace.single 3 1)) z₀ := by
      refine ((hasFDerivAt_id z₀).add ((hu.sub (P 3).hasFDerivAt).smul_const
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      ext i
      fin_cases i <;> simp [P]
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) E p
    let L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) G z₀
    have hL : ∀ v : EuclideanSpace ℝ (Fin 4), v + (fderiv ℝ u z₀ v - v 3) •
        EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = L (L' v) := by
      have hEd : HasMFDerivAt (𝓡 4) (𝓡 4) E p L :=
        ((hEs p h1 h3).mdifferentiableAt (by simp)).hasMFDerivAt
      have hGd : HasMFDerivAt (𝓡 4) (𝓡 4) G z₀ L' := (hG.mdifferentiableAt (by simp)).hasMFDerivAt
      have hch : HasMFDerivAt (𝓡 4) (𝓡 4) (E ∘ G) z₀ (L.comp L') :=
        HasMFDerivAt.comp z₀ (hG0.symm ▸ hEd) hGd
      exact DFunLike.congr_fun (hF.unique (hasMFDerivAt_iff_hasFDerivAt.1
        (hch.congr_of_eventuallyEq hcomp.symm)))
    have hs : Surjective L := fun w => by
      refine ⟨_, (hL (w + ((w 3 - fderiv ℝ u z₀ w) / fderiv ℝ u z₀ (EuclideanSpace.single 3 1)) •
          EuclideanSpace.single 3 1)).symm.trans ?_⟩
      ext i
      fin_cases i <;> simp
      field_simp
      ring
    exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hs, hs⟩
  have : Nonempty M := ⟨κ (Classical.arbitrary _)⟩
  set Φ : EuclideanSpace ℝ (Fin 4) → M := fun x => invFunOn E W (boxShrink x)
  have hΦ : ∀ x, Φ x ∈ W ∧ E (Φ x) = boxShrink x := fun x =>
    invFunOn_pos (hsurj _ (boxShrink_mem x))
  have hΦd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Φ := fun x => by
    show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFunOn E W ∘ boxShrink) x
    refine IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_boxShrink x) ?_
    rw [← (hΦ x).2]
    exact isLocalDiffeomorphAt_invFunOn hW hinj (hΦ x).1 (hloc _ (hΦ x).1)
  have hΦi : Injective Φ := fun x y e => injective_boxShrink (by rw [← (hΦ x).2, e, (hΦ y).2])
  refine ⟨Φ, hΦd.isLocalHomeomorph.isOpenEmbedding_of_injective hΦi, hΦd, fun x => ?_⟩
  obtain ⟨⟨h1, h2, h3, -⟩, hE⟩ := hΦ x
  refine ⟨⟨(IsFlowCut.crossTime φ h (Φ x), crossPoint φ h (Φ x)),
    ⟨Ioo_subset_Icc_self h2, apply_crossPoint h1⟩, hφ.apply_neg _ _⟩, ?_, ?_⟩
  · rw [← hE]
    simp [hEdef]
    field_simp
  · conv_rhs => rw [← hE]
    have hb : ∀ (y : Space) (a : ℝ), bendPoint !₂[y 1, y 2, flat 1 (-1) y, a] = y := fun y a => by
      rw [bendPoint, Homeomorph.symm_apply_eq]
      ext i
      fin_cases i <;> simp
    rw [hEdef, hb, ψ.left_inv h3]

end HandleCalculus.Trisect

end
