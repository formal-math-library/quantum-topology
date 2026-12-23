/-
Pairs of half-spaces with edge ℝ³ in ℂ³, bent in the last imaginary direction.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientedBoundaryReverse
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# Bent chains on the flat brane

Two half-spaces `v ↦ (v₁, v₂, v₃ + i g(v₀))`, for two functions `g` with `g(0) = 0`, have the edge
`ℝ³` in `ℂ³`.  They leave it upwards or downwards according to the sign of `g'(0)`.

## Main definitions

* `SkeinCount.bentMap g h`: the two half-spaces.
* `SkeinCount.space`: the edge, for links in three-space.
-/

noncomputable section

open Set SkeinsOnBranes.Flat
open scoped Manifold ContDiff

namespace SkeinCount

/-- The map `v ↦ (g(v₀), v₁, v₂, v₃)`. -/
def bend (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Function.update v.ofLp 0 (g (v 0)))

/-- The two half-spaces `v ↦ (v₁, v₂, v₃ + i g(v₀))`, for `g` and for `h`. -/
def bentMap (g h : ℝ → ℝ) : Chain → Fin 3 → ℂ :=
  Sum.elim (fun v => halfLinear 1 (bend g v.val)) fun v => halfLinear 1 (bend h v.val)

/-- The bent half-space in coordinates. -/
theorem halfLinear_bend (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    halfLinear 1 (bend g v) = ![(v 1 : ℂ), (v 2 : ℂ), (v 3 : ℂ) + (g (v 0) : ℂ) * Complex.I] := by
  rw [halfLinear_apply]
  funext k
  fin_cases k <;> simp [bend]

/-- The flat chain. -/
theorem bentMap_id_neg : bentMap id (fun t => -t) = chainMap := by
  funext w
  rcases w with v | v <;> funext k <;> fin_cases k <;>
    simp [bentMap, chainMap, bend, halfLinear_apply]

/-- If `g` is smooth, so is `bend g`. -/
theorem contDiff_bend {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (bend g) := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simpa using! hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  · simpa [Function.update_of_ne hk] using (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

/-- If `g` and `h` are smooth, so is the map of the two bent half-spaces. -/
theorem contMDiff_bentMap {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (bentMap g h) :=
  ContMDiff.sumElim
    (((halfLinear 1).contDiff.comp (contDiff_bend hg)).contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))
    (((halfLinear 1).contDiff.comp (contDiff_bend hh)).contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))

/-- If `g` is proper, so is `bend g`. -/
theorem isProperMap_bend {g : ℝ → ℝ} (hg : IsProperMap g) : IsProperMap (bend g) := by
  let f : Fin 4 → ℝ → ℝ := fun k => if k = 0 then g else id
  have hf : ∀ k, IsProperMap (f k) := fun k => by
    by_cases hk : k = 0
    · simpa [f, hk] using hg
    · simp [f, hk, isProperMap_id]
  have h := ((PiLp.homeomorph 2 fun _ : Fin 4 => ℝ).symm.isProperMap.comp
    ((IsProperMap.pi_map hf).comp (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ).isProperMap))
  convert h using 1
  funext v
  ext k
  by_cases hk : k = 0
  · subst hk
    simp [bend, f, PiLp.homeomorph]
  · simp [bend, f, hk, PiLp.homeomorph]

/-- If `g` and `h` are proper, so is the map of the two bent half-spaces. -/
theorem isProperMap_bentMap {g h : ℝ → ℝ} (hg : IsProperMap g) (hh : IsProperMap h) :
    IsProperMap (bentMap g h) := by
  have key : ∀ g : ℝ → ℝ, IsProperMap g →
      IsProperMap fun v : EuclideanHalfSpace 4 => halfLinear 1 (bend g v.val) := fun g hg =>
    ((halfLinear 1).toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 (halfLinear_injective one_ne_zero))).isProperMap.comp
      ((isProperMap_bend hg).comp (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin 4)).continuous).isClosedEmbedding_subtypeVal.isProperMap)
  have h1 := key g hg
  have h2 := key h hh
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨h1.continuous.sumElim h2.continuous, h1.isClosedMap.sumElim h2.isClosedMap, fun y => ?_⟩
  have e : bentMap g h ⁻¹' {y} =
      Sum.inl '' ((fun v : EuclideanHalfSpace 4 => halfLinear 1 (bend g v.val)) ⁻¹' {y}) ∪
        Sum.inr '' ((fun v : EuclideanHalfSpace 4 => halfLinear 1 (bend h v.val)) ⁻¹' {y}) := by
    ext w
    rcases w with v | v <;> simp [bentMap]
  rw [e]
  exact ((h1.isCompact_preimage isCompact_singleton).image continuous_inl).union
    ((h2.isCompact_preimage isCompact_singleton).image continuous_inr)

/-- The edge is `ℝ³`. -/
theorem bentMap_boundaryParam {g h : ℝ → ℝ} (hg : g 0 = 0) (hh : h 0 = 0)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    bentMap g h (boundaryParam m) = real (Sum.elim id id m) := by
  rcases m with x | x <;> funext k <;> fin_cases k <;>
    simp [bentMap, boundaryParam, halfLinear_bend, edge_val, edgeLinear_apply, hg, hh, real_apply]

/-- Where the functions have no other zero the chain meets `ℝ³` in its edge only. -/
theorem mem_range_of_bentMap {g h : ℝ → ℝ} (hg : ∀ t > 0, g t ≠ 0) (hh : ∀ t > 0, h t ≠ 0)
    (w : Chain) (hw : bentMap g h w ∈ range real) : w ∈ range boundaryParam := by
  obtain ⟨x, hx⟩ := hw
  have key : ∀ g : ℝ → ℝ, (∀ t > 0, g t ≠ 0) → ∀ v : EuclideanHalfSpace 4,
      halfLinear 1 (bend g v.val) = real x → v ∈ range edge := fun g hg v h => by
    rw [range_edge, mem_boundary_iff]
    have h2 := congrArg Complex.im (congrFun h 2)
    rw [halfLinear_bend] at h2
    by_contra h0
    exact hg _ (lt_of_le_of_ne v.2 (Ne.symm h0)) (by simpa [real_apply] using h2)
  rcases w with v | v
  · obtain ⟨y, rfl⟩ := key g hg v hx.symm
    exact ⟨Sum.inl y, rfl⟩
  · obtain ⟨y, rfl⟩ := key h hh v hx.symm
    exact ⟨Sum.inr y, rfl⟩

/-- The differential of one half-space at its edge. -/
theorem hasMFDerivAt_sheet {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
      (fun v : EuclideanHalfSpace 4 => halfLinear 1 (bend g v.val)) (edge x) (halfLinear a) := by
  have h0 : (edge x).val 0 = 0 := by simp [edge_val, edgeLinear_apply]
  have hd : HasFDerivAt (fun v => halfLinear 1 (bend g v)) (halfLinear a) (edge x).val := by
    rw [hasFDerivAt_pi']
    have hp : ∀ k : Fin 4, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => v k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (edge x).val := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have ho : ∀ k : Fin 4, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => (v k : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj k)) (edge x).val := fun k =>
      Complex.ofRealCLM.hasFDerivAt.comp _ (hp k)
    have hg' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => (g (v 0) : ℂ) * Complex.I)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight ((a : ℂ) * Complex.I))
        (edge x).val := by
      have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => g (v 0))
          (a • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
          (edge x).val := HasDerivAt.comp_hasFDerivAt (edge x).val (h0.symm ▸ hg) (hp 0)
      refine ((Complex.ofRealCLM.hasFDerivAt.comp _ h1).mul_const Complex.I).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_mul]
      ring
    intro k
    have e : (fun v => halfLinear 1 (bend g v) k) = fun v : EuclideanSpace ℝ (Fin 4) =>
        ![(v 1 : ℂ), (v 2 : ℂ), (v 3 : ℂ) + (g (v 0) : ℂ) * Complex.I] k :=
      funext fun v => congrFun (halfLinear_bend g v) k
    rw [e]
    fin_cases k
    · exact ho 1
    · exact ho 2
    · exact (ho 3).add hg'
  exact hd.hasMFDerivAt.comp (edge x) ((𝓡∂ 4).hasMFDerivAt (x := edge x))

/-- The differential of the two half-spaces at their edges. -/
theorem mfderiv_bentMap {g h : ℝ → ℝ} {a b : ℝ} (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hg : HasDerivAt g a 0) (hh : HasDerivAt h b 0)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (bentMap g h) (boundaryParam m) ν =
      halfLinear (Sum.elim (fun _ => a) (fun _ => b) m) ν := by
  have hb := (contMDiff_bentMap hgs hhs).mdifferentiable (by norm_num) (boundaryParam m)
  rcases m with x | x
  · have h1 := mfderiv_comp (edge x) hb
      (ContMDiff.inl.mdifferentiable (n := ∞) (by norm_num) (edge x))
    rw [mfderiv_sumInl (q := edge x) (p := Sum.inl (edge x))] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans
      (DFunLike.congr_fun (hasMFDerivAt_sheet hg x).mfderiv ν)
  · have h1 := mfderiv_comp (edge x) hb
      (ContMDiff.inr.mdifferentiable (n := ∞) (by norm_num) (edge x))
    rw [mfderiv_sumInr (q' := edge x)] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans
      (DFunLike.congr_fun (hasMFDerivAt_sheet hh x).mfderiv ν)

/-- The points of the edges are boundary points of the chain. -/
theorem isBoundaryPoint_boundaryParam (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    (𝓡∂ 4).IsBoundaryPoint (boundaryParam m) := by
  have h : boundaryParam m ∈ (𝓡∂ 4).boundary Chain :=
    isBoundary_boundaryParam.2.2.1 ▸ mem_range_self m
  exact h

/-- Along the edges the vector `-e₀` points outwards. -/
theorem isOutwardPointing_boundaryParam
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) (EuclideanSpace.single 0 (-1 : ℝ)) :=
  (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
    ⟨isBoundaryPoint_boundaryParam m, by simp⟩

/-- The inclusion of `ℝ³` in `ℂ³` is its own derivative. -/
theorem mfderiv_real (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x v = real v := by
  rw [mfderiv_eq_fderiv, real.fderiv]
  rfl

/-- The threefold `ℝ³` in `ℂ³`, as a map of the thickened plane. -/
def space (m : thickening univ) : Fin 3 → ℂ := real m

/-- The derivative of the threefold `ℝ³` in `ℂ³`. -/
theorem hasMFDerivAt_space (m : thickening univ) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) space m real := by
  have h := (contMDiff_subtype_val (n := 1) (I := 𝓡 3)).mdifferentiable one_ne_zero m
  have h' := real.hasMFDerivAt.comp m h.hasMFDerivAt
  rwa [Manifold.mfderiv_opens_subtype_val] at h'

/-- The height of the linear half-space over `ℝ³`. -/
theorem im_halfLinear (e : ℝ) (ν : EuclideanSpace ℝ (Fin 4)) :
    (halfLinear e ν 2).im = e * ν 0 := by
  simp [halfLinear_apply, mul_comm]

/-- The field `i ∂/∂x₃` points upwards. -/
theorem im_mulI_field : (mulI (real field) 2).im = 1 := by
  simp [mulI_apply, real_apply, field]

/-- The unit vector across the edge goes to a multiple of `i ∂/∂x₃`. -/
theorem halfLinear_single (a : ℝ) :
    halfLinear a (EuclideanSpace.single 0 (-1 : ℝ)) = -(a • mulI (real field)) := by
  rw [halfLinear_apply]
  funext k
  fin_cases k <;> simp [mulI_apply, real_apply, field]

/-- With `g'(0) = 1` the first half leaves `ℝ³` along `i ∂/∂x₃`. -/
theorem exists_ray_up {g h : ℝ → ℝ} {b : ℝ} (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hg : HasDerivAt g 1 0) (hh : HasDerivAt h b 0) (m : EuclideanSpace ℝ (Fin 3)) :
    ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam (.inl m)) ν ∧
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (bentMap g h)
        (boundaryParam (.inl m)) ν) =
        -(show Fin 3 → ℂ from complexStructure (real m)
          (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m field)) :=
  ⟨_, isOutwardPointing_boundaryParam _,
    (mfderiv_bentMap hgs hhs hg hh _ _).trans ((halfLinear_single 1).trans (by
      rw [one_smul]; exact congrArg (fun q => -mulI q) (mfderiv_real m _).symm))⟩

/-- With `h'(0) = -1` the second half leaves `ℝ³` along `-i ∂/∂x₃`. -/
theorem exists_ray_down {g h : ℝ → ℝ} {a : ℝ} (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hg : HasDerivAt g a 0) (hh : HasDerivAt h (-1) 0) (m : EuclideanSpace ℝ (Fin 3)) :
    ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam (.inr m)) ν ∧
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (bentMap g h)
        (boundaryParam (.inr m)) ν) =
        (show Fin 3 → ℂ from complexStructure (real m)
          (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m field)) :=
  ⟨_, isOutwardPointing_boundaryParam _,
    (mfderiv_bentMap hgs hhs hg hh _ _).trans ((halfLinear_single (-1)).trans (by
      rw [neg_one_smul, neg_neg]; exact congrArg mulI (mfderiv_real m _).symm))⟩

end SkeinCount
