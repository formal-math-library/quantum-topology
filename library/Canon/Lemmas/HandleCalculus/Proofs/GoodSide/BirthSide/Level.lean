/-
Charts and transfers in the levels of a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy

/-!
# Charts and transfers in the levels of a birth

A parametrisation of a part of a level in a chart is one of a copy of the level.  The old level of
a birth has in its copy the chart of the coordinates other than the first, which holds the ball of
radius `122`.  Where two cuts agree the copies of their levels are locally the same.

## Main definitions and results

* `HandleCalculus.BirthSide.levelParam`: a lift read in a copy;
* `HandleCalculus.BirthSide.exists_flat_chart`: the chart of the old level;
* `HandleCalculus.BirthSide.exists_level_transfer`, `HandleCalculus.BirthSide.transfer_critical`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthSide

open Canon HandleCalculus.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {h : M → ℝ}
  {N N' : ClosedOrientedManifold 3} {κ : N.carrier → M} {κ' : N'.carrier → M}

/-- A lift to a chart, read in a copy of a level. -/
def levelParam [Nonempty N.carrier] (κ : N.carrier → M) (ψ : OpenPartialHomeomorph M (Space 3))
    (lift : E3 → Space 3) (z : E3) : N.carrier :=
  invFun κ (ψ.symm (lift z))

/-- An embedding into a level in a chart parametrises the copy. -/
theorem levelParam_spec [Nonempty N.carrier] (hκ : Trisect.IsLevelCopy κ h) (hh : IsFlowCut X h)
    {ψ : OpenPartialHomeomorph M (Space 3)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    {lift : E3 → Space 3} {W : Set E3} (hW : IsOpen W) (hl : ContDiffOn ℝ ∞ lift W)
    (hi : InjOn lift W) (hd : ∀ z ∈ W, Injective (fderiv ℝ lift z))
    (hmem : ∀ z ∈ W, lift z ∈ ψ.target ∧ h (ψ.symm (lift z)) = 0) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (levelParam κ ψ lift) W ∧ InjOn (levelParam κ ψ lift) W ∧
      (∀ z ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) (levelParam κ ψ lift) z)) ∧
      ∀ z ∈ W, κ (levelParam κ ψ lift z) = ψ.symm (lift z) := by
  have hlift : ∀ z ∈ W, κ (levelParam κ ψ lift z) = ψ.symm (lift z) := fun z hz =>
    hκ.apply_invFun (hmem z hz).2
  have hs : ContMDiffOn (𝓡 3) (𝓡 4) ∞ (fun z => ψ.symm (lift z)) W :=
    (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp hl.contMDiffOn fun z hz => (hmem z hz).1
  have hs' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (levelParam κ ψ lift) W :=
    hκ.contMDiffOn_invFun hh hs fun z hz => (hmem z hz).2
  refine ⟨hs', fun z hz z' hz' e => hi hz hz' (ψ.symm.injOn (hmem z hz).1 (hmem z' hz').1
    (by rw [← hlift z hz, ← hlift z' hz', e])), fun z hz => ?_, hlift⟩
  let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) (levelParam κ ψ lift) z
  have hld : MDifferentiableAt (𝓡 3) (𝓡 4) lift z :=
    (hl.contDiffAt (hW.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp)
  have hsymm := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (hmem z hz).1
  have hinj : Injective D := fun u v e => by
    refine hd z hz ?_
    have h1 : mfderiv (𝓡 3) (𝓡 4) (κ ∘ levelParam κ ψ lift) z =
        mfderiv (𝓡 3) (𝓡 4) (ψ.symm ∘ lift) z :=
      Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hW.mem_nhds hz) hlift)
    rw [mfderiv_comp z (hκ.contMDiff.mdifferentiableAt (by simp))
      ((hs'.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)),
      mfderiv_comp z (hsymm.mdifferentiableAt (by simp)) hld] at h1
    rw [← mfderiv_eq_fderiv]
    refine (hsymm.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    have hu := fun w => (DFunLike.congr_fun
      (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hsymm (by simp))
      (mfderiv (𝓡 3) (𝓡 4) lift z w)).trans (DFunLike.congr_fun h1 w).symm
    exact (hu u).trans ((congrArg (mfderiv (𝓡 3) (𝓡 4) κ (levelParam κ ψ lift z)) e).trans
      (hu v).symm)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

/-- The point of the old level over the coordinates other than the first. -/
def flatLift (z : E3) : Space 3 := (flatCoord (morseSign 1)).symm !₂[0, z 0, z 1, z 2]

theorem flatLift_apply (z : E3) (i : Fin 3) : flatLift z i.succ = z i := by
  rw [flatLift, flatCoord_symm_apply_succ]
  fin_cases i <;> simp

theorem flat_flatLift (z : E3) : flat (morseSign 1) (flatLift z) = 0 := by
  rw [← flatCoord_apply_zero]
  simp [flatLift]

/-- Over the ball of radius `122` the old level lies in the ball of radius `128`. -/
theorem norm_flatLift_le {z : E3} (hz : ‖z‖ ≤ 122) : ‖flatLift z‖ ≤ 128 := by
  have hT : transSq (flatLift z) = ‖z‖ ^ 2 := by
    simp only [transSq, flatLift_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hflat := flat_flatLift z
  rw [flat] at hflat
  have hF := abs_le.1 (abs_transForm_le (morseSign_sq (m := 3) 1) (flatLift z))
  rw [hT] at hF
  have hz2 : ‖z‖ ^ 2 ≤ 14884 := by nlinarith [norm_nonneg z]
  set u := flatLift z 0
  have hu : |u| ≤ 357 / 10 := by
    by_contra! hlt
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hlt
      nlinarith [pow_lt_pow_left₀ hlt (by norm_num) three_ne_zero]
    · rw [abs_of_neg h0] at hlt
      nlinarith [pow_lt_pow_left₀ hlt (by norm_num) three_ne_zero]
  have hu2 : u ^ 2 ≤ (357 / 10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [norm_sq_eq, hT]
  linarith

/-- **The chart of the old level.** -/
theorem exists_flat_chart [Nonempty N.carrier] (hκ : Trisect.IsLevelCopy κ h) (hh : IsFlowCut X h)
    {ψ : OpenPartialHomeomorph M (Space 3)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (h128 : closedBall 0 128 ⊆ ψ.target) {a : ℝ} (ha : a ≠ 0)
    (hflat : ∀ x ∈ ψ.source, h x = a * flat (morseSign 1) (ψ x)) :
    ∃ e : OpenPartialHomeomorph N.carrier E3, e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N.carrier ∧
      e.source = κ ⁻¹' ψ.source ∧ closedBall 0 122 ⊆ e.target ∧
      ∀ q ∈ e.source, ∀ i : Fin 3, e q i = ψ (κ q) i.succ := by
  set L : E3 → Space 3 := fun z => !₂[0, z 0, z 1, z 2]
  have hLc : ContDiff ℝ ∞ L := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [L] <;> fun_prop
  have hl : ContDiff ℝ ∞ flatLift := (contDiff_flatCoord_symm _).comp hLc
  set W : Set E3 := flatLift ⁻¹' ψ.target
  have hW : IsOpen W := ψ.open_target.preimage hl.continuous
  set P : Space 3 →L[ℝ] E3 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj i.succ)
  have hP : ∀ z, P (flatLift z) = z := fun z => by
    ext i
    simp [P, flatLift_apply]
  have hi : InjOn flatLift W := fun z _ z' _ e => by rw [← hP z, e, hP z']
  have hd : ∀ z ∈ W, Injective (fderiv ℝ flatLift z) := fun z _ u v e => by
    have he := (P.hasFDerivAt.comp z (hl.differentiable (by simp) z).hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall hP))
    rw [← show P (fderiv ℝ flatLift z u) = u from DFunLike.congr_fun he u, e]
    exact DFunLike.congr_fun he v
  obtain ⟨h1, h2, h3, h4⟩ := levelParam_spec hκ hh hψ hW hl.contDiffOn hi hd fun z hz =>
    ⟨hz, by rw [hflat _ (ψ.map_target hz), ψ.right_inv hz, flat_flatLift, mul_zero]⟩
  obtain ⟨e, he, hsrc, htgt, hval, -⟩ := exists_chart_of_injOn hW h1 h2 h3
  refine ⟨e, he, ?_, fun z hz => htgt ▸ h128 (mem_closedBall_zero_iff.2
    (norm_flatLift_le (mem_closedBall_zero_iff.1 hz))), fun q hq i => ?_⟩
  · rw [hsrc]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      show κ _ ∈ ψ.source
      rw [h4 z hz]
      exact ψ.map_target hz
    · intro hq
      have h0 : flat (morseSign 1) (ψ (κ q)) = 0 := by
        have := hflat _ hq
        rw [hκ.apply_eq_zero] at this
        exact (mul_eq_zero.1 this.symm).resolve_left ha
      have hz : flatLift (P (ψ (κ q))) = ψ (κ q) := by
        have e : !₂[0, P (ψ (κ q)) 0, P (ψ (κ q)) 1, P (ψ (κ q)) 2] =
            flatCoord (morseSign 1) (ψ (κ q)) := by
          ext j
          refine Fin.cases ?_ (fun j => ?_) j
          · simp [h0]
          · rw [flatCoord_apply_succ]
            fin_cases j <;> simp [P]
        rw [flatLift, e, Homeomorph.symm_apply_apply]
      have hzW : P (ψ (κ q)) ∈ W := by
        show flatLift _ ∈ ψ.target
        rw [hz]
        exact ψ.map_source hq
      refine ⟨_, hzW, hκ.injective ?_⟩
      rw [h4 _ hzW, hz, ψ.left_inv hq]
  · rw [hsrc] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [hval z hz, h4 z hz, ψ.right_inv hz, flatLift_apply]

/-- Where two cuts agree their levels are locally the same. -/
theorem exists_level_transfer [Nonempty N.carrier] (hκ : Trisect.IsLevelCopy κ h) (hh : IsFlowCut X h)
    {h' : M → ℝ} (hκ' : Trisect.IsLevelCopy κ' h') {K : Set M} (hK : IsClosed K)
    (heq : ∀ x ∉ K, h' x = h x) :
    ∃ τ : N'.carrier → N.carrier, ∀ q, κ' q ∉ K →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ τ q ∧ ∀ᶠ z in 𝓝 q, κ (τ z) = κ' z := by
  set O : Set N'.carrier := κ' ⁻¹' Kᶜ
  have hO : IsOpen O := hK.isOpen_compl.preimage hκ'.contMDiff.continuous
  have hzero : ∀ z ∈ O, h (κ' z) = 0 := fun z hz => (heq _ hz).symm.trans (hκ'.apply_eq_zero z)
  have hlift : ∀ z ∈ O, κ (invFun κ (κ' z)) = κ' z := fun z hz => hκ.apply_invFun (hzero z hz)
  have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun κ ∘ κ') O :=
    hκ.contMDiffOn_invFun hh hκ'.contMDiff.contMDiffOn hzero
  refine ⟨invFun κ ∘ κ', fun q hq => ?_⟩
  have hev : ∀ᶠ z in 𝓝 q, κ ((invFun κ ∘ κ') z) = κ' z :=
    eventually_of_mem (hO.mem_nhds hq) hlift
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((hO.eventually_mem hq).mono fun z hz => hs.contMDiffAt (hO.mem_nhds hz)) ?_, hev⟩
  let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) (invFun κ ∘ κ') q
  have hinj : Injective D := fun u v e => by
    refine hκ'.mfderiv_injective q ?_
    have hc := mfderiv_comp q (hκ.contMDiff.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (show (κ ∘ (invFun κ ∘ κ')) =ᶠ[𝓝 q] κ' from hev)] at hc
    rw [hc]
    exact congrArg (mfderiv (𝓡 3) (𝓡 4) κ ((invFun κ ∘ κ') q)) e
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

variable {P Q : Type*} [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P]
  [TopologicalSpace Q] [ChartedSpace E3 Q] [IsManifold (𝓡 3) ∞ Q]

omit [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡 3) ∞ Q] in
/-- A local diffeomorphism carries vectors to vectors with the same rates. -/
theorem exists_tangent_of_transfer {τ : P → Q} {q : P}
    (hτ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ τ q) (w : TangentSpace (𝓡 3) (τ q)) :
    ∃ w' : TangentSpace (𝓡 3) q, ∀ (f : Q → ℝ) (f' : P → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      f' =ᶠ[𝓝 q] f ∘ τ →
        differential (𝓡 3) 𝓘(ℝ, ℝ) f' q w' = differential (𝓡 3) 𝓘(ℝ, ℝ) f (τ q) w := by
  refine ⟨(hτ.mfderivToContinuousLinearEquiv (by simp)).symm w, fun f f' hf hev => ?_⟩
  rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f' q = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ τ) q from hev.mfderiv_eq,
    mfderiv_comp q (hf.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp))]
  refine congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (τ q)) ?_
  rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hτ (by simp)]
  exact (hτ.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply w

/-- Critical points, their non-degeneracy and lowness are transferred. -/
theorem transfer_critical {τ : P → Q} {q : P} (hτ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ τ q)
    {f : Q → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {f' : P → ℝ} (hev : f' =ᶠ[𝓝 q] f ∘ τ) :
    (IsCriticalPoint (𝓡 3) f' q ↔ IsCriticalPoint (𝓡 3) f (τ q)) ∧
      (IsNondegenerateCriticalPoint (𝓡 3) f (τ q) → IsNondegenerateCriticalPoint (𝓡 3) f' q) ∧
      (IsLowCritical f' q ↔ IsLowCritical f (τ q)) :=
  ⟨(isCriticalPoint_iff_of_eventuallyEq hev).trans
      (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hτ (hf.mdifferentiableAt (by simp))),
    fun h => (h.comp_isLocalDiffeomorphAt hτ).congr_of_eventuallyEq hev,
    (and_congr (isCriticalPoint_iff_of_eventuallyEq hev)
      (by rw [chartHessian_congr_of_eventuallyEq hev])).trans (isLowCritical_comp_iff hτ hf)⟩

end HandleCalculus.BirthSide

end
