/-
The explicit chart of the twisted character variety.
-/
import Canon.FurtherTheory.LagrangianFloer.TwistedCharacterVariety
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.Nondegenerate
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicTools
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# The explicit chart of the twisted character variety

The tuples near the representations of the closed surface, completed by a last pair, give classes of
twisted representations.  Different tuples have different classes, and the symplectic form has no
radical on them, so that they form an open part of every model of the twisted character variety,
with its symplectic form.

## Main results

* `FurtherTheory.LagrangianFloer.eq_one_or_eq_neg_one_of_slice`: conjugations between last pairs.
* `FurtherTheory.LagrangianFloer.isLocalDiffeomorphAt_of_bijective_mfderiv_complex`: the inverse
  function theorem on complex manifolds.
* `FurtherTheory.LagrangianFloer.isOpenEmbedding_classOf`: the chart embeds in the variety.
-/

open Set Filter Topology Function FarTopology.SkeinFloer Manifold
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.LagrangianFloer

universe u

/-- The model of the complex manifolds of dimension `6 n`. -/
noncomputable abbrev 𝓙 (n : ℕ) :
    ModelWithCorners ℂ (Coord (n * 3) × Coord (n * 3)) (Coord (n * 3) × Coord (n * 3)) :=
  𝓘(ℂ, Coord (n * 3) × Coord (n * 3))

/-- The principal inverse square root of a number with positive real part has positive real
part. -/
theorem re_cpow_neg_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (-(1 / 2) : ℂ)).re := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log z * (-(1 / 2) : ℂ)).im = -(z.arg / 2) := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [him]
  constructor <;> linarith [Real.pi_pos]

/-- **The slice meets a class once**: only `1` and `-1` carry a last pair of the slice to another
one by conjugation. -/
theorem eq_one_or_eq_neg_one_of_slice {C C' : Matrix (Fin 2) (Fin 2) ℂ} (hd : C.det = 1)
    (hC : C ∈ sliceDomain) (hd' : C'.det = 1) (hC' : C' ∈ sliceDomain) {A : SL(2, ℂ)}
    (h₁ : sliceFst C' = A.1 * sliceFst C * (A⁻¹).1)
    (h₂ : sliceSnd C' = A.1 * sliceSnd C * (A⁻¹).1) : A = 1 ∨ A = -1 := by
  have hA₁ : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hA₂ : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  -- the second matrices are equal
  have htr : sliceFactor C' * sliceSlope C' = sliceFactor C * sliceSlope C := by
    have h := congrArg Matrix.trace h₂
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA₂, Matrix.one_mul] at h
    simp [sliceSnd, pairSnd, Matrix.trace_fin_two] at h
    linear_combination h / 2
  have hf : sliceFactor C' = sliceFactor C := by
    have h : sliceFactor C' ^ 2 = sliceFactor C ^ 2 := by
      linear_combination sliceFactor_sq hC' - sliceFactor_sq hC - (sliceFactor C' * sliceSlope C' +
        sliceFactor C * sliceSlope C) * htr
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun h => ?_
    have h1 := re_cpow_neg_half_pos hC'.2.1
    have h2 := re_cpow_neg_half_pos hC.2.1
    have h3 := congrArg Complex.re h
    rw [Complex.neg_re] at h3
    change 0 < (sliceFactor C').re at h1
    change 0 < (sliceFactor C).re at h2
    linarith
  have hf0 : sliceFactor C ≠ 0 := fun h => by simpa [h] using sliceFactor_sq hC
  have hr : sliceSlope C' = sliceSlope C := mul_left_cancel₀ hf0 (by rw [← htr, hf])
  have hB : sliceSnd C' = sliceSnd C := by rw [sliceSnd, sliceSnd, hf, hr]
  -- the matrix commutes with the second matrix, so with `J`
  have hAB : A.1 * sliceSnd C = sliceSnd C * A.1 := by
    conv_rhs => rw [← hB, h₂, Matrix.mul_assoc, hA₂, Matrix.mul_one]
  have hJ : A.1 * pairSnd = pairSnd * A.1 := by
    have h : sliceFactor C • (A.1 * pairSnd) = sliceFactor C • (pairSnd * A.1) := by
      simpa [sliceSnd, smul_add, Matrix.mul_add, Matrix.add_mul, smul_smul] using hAB
    exact smul_right_injective _ hf0 h
  have hent : A.1 1 1 = A.1 0 0 ∧ A.1 1 0 = -A.1 0 1 := by
    have h1 := congrFun (congrFun hJ 0) 1
    have h2 := congrFun (congrFun hJ 0) 0
    simp [pairSnd, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  -- the intertwiner is multiplied on both sides
  have hT : torusTarget C' = A.1 * torusTarget C * (A⁻¹).1 := by
    let F : SL(2, ℂ) := ⟨sliceFst C, det_sliceFst hC⟩
    let B : SL(2, ℂ) := ⟨sliceSnd C, det_sliceSnd hC⟩
    let F' : SL(2, ℂ) := ⟨sliceFst C', det_sliceFst hC'⟩
    let B' : SL(2, ℂ) := ⟨sliceSnd C', det_sliceSnd hC'⟩
    have hF' : F' = A * F * A⁻¹ := Subtype.ext h₁
    have hB' : B' = A * B * A⁻¹ := Subtype.ext h₂
    have h : (F * (B * (F⁻¹ * B⁻¹))).1 = torusTarget C := by
      simpa [commutatorLetters] using prod_commutatorLetters_slice hd hC
    have h' : (F' * (B' * (F'⁻¹ * B'⁻¹))).1 = torusTarget C' := by
      simpa [commutatorLetters] using prod_commutatorLetters_slice hd' hC'
    rw [← h, ← h', hF', hB']
    exact congrArg Subtype.val (show _ = A * (F * (B * (F⁻¹ * B⁻¹))) * A⁻¹ by group)
  set P := -(pairFst * pairSnd) with hP
  have hPA : (A⁻¹).1 * P = P * A.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hP, pairFst, pairSnd, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, hent.1, hent.2, mul_comm Complex.I]
  have hS : sliceIntertwiner C' = A.1 * sliceIntertwiner C * A.1 := by
    have hX : torusTarget C' * sliceSnd C' - (sliceFactor C' * sliceSlope C') • 1 =
        A.1 * (torusTarget C * sliceSnd C - (sliceFactor C * sliceSlope C) • 1) * (A⁻¹).1 := by
      rw [hT, h₂, htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hA₁]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (A⁻¹).1 A.1, hA₂, Matrix.mul_one]
    have hY : P * (sliceFactor C • pairSnd) = A.1 * (P * (sliceFactor C • pairSnd)) * A.1 := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc P,
        ← hJ, ← Matrix.mul_assoc P, ← hPA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA₁,
        Matrix.one_mul]
    rw [sliceIntertwiner, sliceIntertwiner, ← hP, hX, hf, Matrix.mul_assoc _ (A⁻¹).1, hPA,
      Matrix.mul_add, Matrix.add_mul, ← hY]
    simp only [Matrix.mul_assoc]
  have hF : sliceFst C' = A.1 * sliceFst C * A.1 := by
    have hdet : (sliceIntertwiner C').det = (sliceIntertwiner C).det := by
      rw [hS, Matrix.det_mul, Matrix.det_mul, A.2, one_mul, mul_one]
    rw [sliceFst, sliceFst, hdet, hS, Matrix.mul_smul, Matrix.smul_mul]
  -- so the matrix is its own inverse
  have hinv : A.1 = (A⁻¹).1 := by
    let F : SL(2, ℂ) := ⟨sliceFst C, det_sliceFst hC⟩
    have h : A * F * A = A * F * A⁻¹ := Subtype.ext (hF.symm.trans h₁)
    exact congrArg (fun B : SL(2, ℂ) => B.1) (mul_left_cancel h)
  have h01 : A.1 0 1 = 0 := by
    have h := congrFun (congrFun hinv 0) 1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h
    exact self_eq_neg.1 h
  have hsq : A.1 0 0 ^ 2 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two, hent.1, h01] at h
    linear_combination h
  refine (sq_eq_one_iff.1 hsq).imp (fun h => ?_) fun h => ?_ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hent.1, hent.2, h01, h]

/-- **The inverse function theorem on complex manifolds**: a holomorphic map with bijective
derivative at a point is a local biholomorphism there. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv_complex {E F M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ω N] {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x)
    (h : Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x := by
  let φ := chartAt E x
  let ψ := chartAt F (f x)
  let g : E → F := ψ ∘ f ∘ φ.symm
  have hx : φ.symm (φ x) = x := φ.left_inv (mem_chart_source E x)
  have hg : AnalyticAt ℂ g (φ x) := by
    have h1 := (contMDiffAt_iff.1 hf).2
    exact ContDiffAt.analyticAt (by simpa [contDiffWithinAt_univ] using h1)
  have hd : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x = fderiv ℂ g (φ x) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    rfl
  rw [hd] at h
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ g (φ x)) (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2)
  have hs : φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) ∈ 𝓝 (φ x) := by
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source (mem_chart_source E x))) ?_
    refine (φ.symm.continuousAt (φ.map_source (mem_chart_source E x))).preimage_mem_nhds ?_
    rw [hx]
    exact hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source F (f x)))
  obtain ⟨e, he, hes, heg, hea, hea', -⟩ := exists_biholomorphism hg (i := L)
    hg.differentiableAt.hasFDerivAt hs
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω φ x :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn φ contMDiffOn_chart contMDiffOn_chart_symm
      (mem_chart_source E x)
  have h2 : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω e (φ x) :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn e
      (fun y hy => (hea y hy).contDiffAt.contMDiffAt.contMDiffWithinAt)
      (fun y hy => (hea' y hy).contDiffAt.contMDiffAt.contMDiffWithinAt) he
  have h3 : IsLocalDiffeomorphAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω ψ.symm (e (φ x)) :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn ψ.symm contMDiffOn_chart_symm contMDiffOn_chart
      (by simp [heg, g, hx, ψ])
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((h1.comp 𝓘(ℂ, F) F h2).comp 𝓘(ℂ, F) N h3) ?_
  filter_upwards [φ.open_source.mem_nhds (mem_chart_source E x),
    hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source F (f x)))]
    with y hy hy'
  simp [heg, g, φ.left_inv hy, ψ.left_inv hy']

/-- The representative is analytic where the slice is defined. -/
theorem analyticAt_stabilise {n : ℕ} {x : SurfaceTuple n} (hx : commutatorProduct x ∈ sliceDomain) :
    AnalyticAt ℂ stabilise x := by
  refine AnalyticAt.pi fun s => AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  have hs := analyticAt_slice (analyticAt_commutatorProduct x) hx a b
  rcases s with i | i <;> induction i using Fin.lastCases with
  | last =>
    simp only [stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    first | exact hs.1 | exact hs.2
  | cast k =>
    simp only [stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
    exact analyticAt_matrixAt _ a b x

section

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) N]
  [IsManifold (𝓙 n) ω N] {ι : N → SurfaceTuple n}
  (hι : IsSmoothEmbedding (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ω ι) (hr : range ι = twistedNeighbourhood n)

omit [IsManifold (𝓙 n) ω N] in
include hι hr in
/-- The tangent vectors of the chart have traceless translates. -/
theorem trace_letterVariation_mfderiv (x : N) (v : TangentSpace (𝓙 n) x) (s : Fin n ⊕ Fin n) :
    (letterVariation (ι x) (mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x v) s).trace = 0 := by
  set D := mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x with hD
  have hD' : HasFDerivAt (ι ∘ (chartAt (Coord (n * 3) × Coord (n * 3)) x).symm) D
      (chartAt (Coord (n * 3) × Coord (n * 3)) x x) := by
    have h := (hι.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    exact HasFDerivWithinAt.hasFDerivAt (f := ι ∘ _) h univ_mem
  have h := trace_adjugate_mul_eq_zero hD' (Eventually.of_forall fun z =>
    (hr ▸ mem_range_self _ : ι _ ∈ twistedNeighbourhood n).1) v s
  rw [Function.comp_apply, (chartAt _ x).left_inv (mem_chart_source _ x)] at h
  exact (Matrix.trace_mul_comm _ _).trans h

include hι hr in
/-- Every vector with traceless translates is tangent to the chart. -/
theorem exists_mfderiv_eq (x : N) {w : SurfaceTuple n}
    (hw : ∀ s, (letterVariation (ι x) w s).trace = 0) :
    ∃ v : TangentSpace (𝓙 n) x, mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x v = w := by
  have hdet : ∀ s, (Matrix.of (ι x s)).det = 1 := (hr ▸ mem_range_self x :
    ι x ∈ twistedNeighbourhood n).1
  set D := mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x with hD
  have hback : ∀ v, leftTangent (ι x) (leftCoord (ι x) (D v)) = D v := fun v =>
    leftTangent_leftCoord hdet fun s => (Matrix.trace_mul_comm _ _).trans
      (trace_letterVariation_mfderiv hι hr x v s)
  let T : Coord (n * 3) × Coord (n * 3) →ₗ[ℂ] Fin n ⊕ Fin n → Fin 3 → ℂ :=
    (leftCoord (ι x)).toLinearMap ∘ₗ D.toLinearMap
  have hT : Injective T := fun v w h => hι.isImmersion.injective_mfderiv (by simp) x
    ((hback v).symm.trans ((congrArg (leftTangent (ι x)) h).trans (hback w)))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; ring)).1 hT (leftCoord (ι x) w)
  refine ⟨v, (hback v).symm.trans ((congrArg (leftTangent (ι x)) hv).trans ?_)⟩
  exact leftTangent_leftCoord hdet fun s => (Matrix.trace_mul_comm _ _).trans (hw s)

variable {π : Type u} [Group π] {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M] [IsManifold (𝓙 n) ω M]
  {σ : (x : M) → TangentSpace (𝓙 n) x [⋀^Fin 2]→L[ℂ] ℂ} {c : TwistedRep e → M}
  (hc : IsTwistedCharacterVariety σ c) {r : N → TwistedRep e}
  (hr' : ∀ x, (r x).matrices = stabilise (ι x))

omit [IsManifold (𝓙 n) ω M] in
include hι hr hc hr' in
/-- The classes of the representatives are holomorphic, and the form of the variety pulls back to
the form of the chart. -/
theorem contMDiffAt_classOf (x : N) :
    ContMDiffAt (𝓙 n) (𝓙 n) ω (c ∘ r) x ∧ ∀ v w : TangentSpace (𝓙 n) x,
      σ (c (r x)) ![mfderiv (𝓙 n) (𝓙 n) (c ∘ r) x v, mfderiv (𝓙 n) (𝓙 n) (c ∘ r) x w] =
        twistedSurfaceForm stabilise (ι x) (mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x v)
          (mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x w) := by
  let L : Coord (n * 3 + n * 3) ≃L[ℂ] Coord (n * 3) × Coord (n * 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set φ := chartAt (Coord (n * 3) × Coord (n * 3)) x with hφ
  have hx : φ.symm (L (L.symm (φ x))) = x := by
    rw [L.apply_symm_apply]
    exact φ.left_inv (mem_chart_source _ x)
  have hxt : L (L.symm (φ x)) ∈ φ.target := by
    rw [L.apply_symm_apply]
    exact φ.map_source (mem_chart_source _ x)
  have hφ₁ : ContMDiffOn (𝓙 n) (𝓙 n) ω φ φ.source := contMDiffOn_chart
  have hφ₂ : ContMDiffOn (𝓙 n) (𝓙 n) ω φ.symm φ.target := contMDiffOn_chart_symm
  clear_value φ
  generalize L.symm (φ x) = t at hx hxt
  subst hx
  -- a holomorphic parametrisation near the point
  set γ : Coord (n * 3 + n * 3) → N := φ.symm ∘ L with hγ
  have hγl : IsLocalDiffeomorphAt 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) ω γ t :=
    (isLocalDiffeomorphAt_of_symm_contMDiffOn L.toHomeomorph.toOpenPartialHomeomorph
      L.contDiff.contMDiff.contMDiffOn L.symm.contDiff.contMDiff.contMDiffOn
      (mem_univ t)).comp _ N (isLocalDiffeomorphAt_of_symm_contMDiffOn φ.symm hφ₂ hφ₁ hxt)
  change ContMDiffAt _ _ _ _ (γ t) ∧ _
  have hmem : ι (γ t) ∈ twistedNeighbourhood n := hr ▸ mem_range_self _
  have hιγ : ContMDiffAt 𝓘(ℂ, Coord (n * 3 + n * 3)) 𝓘(ℂ, SurfaceTuple n) ω (ι ∘ γ) t :=
    hι.contMDiff.contMDiffAt.comp t hγl.contMDiffAt
  have hst : AnalyticAt ℂ stabilise (ι (γ t)) := analyticAt_stabilise hmem.2
  have hmat : (fun t => (r (γ t)).matrices) = stabilise ∘ ι ∘ γ := funext fun t => hr' _
  obtain ⟨h1, h2⟩ := hc.2.2 _ (r ∘ γ) t
    (hmat ▸ hst.contDiffAt.comp t (contMDiffAt_iff_contDiffAt.1 hιγ))
  have hf : ContMDiffAt (𝓙 n) (𝓙 n) ω (c ∘ r) (γ t) := by
    refine ContMDiffAt.congr_of_eventuallyEq (h1.comp_of_eq hγl.localInverse_contMDiffAt
      (hγl.localInverse_left_inv hγl.localInverse_mem_target)) ?_
    filter_upwards [hγl.localInverse_eventuallyEq_right] with y hy
    exact congrArg (c ∘ r) hy.symm
  refine ⟨hf, fun v w => ?_⟩
  have hγm : MDifferentiableAt 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) γ t :=
    hγl.mdifferentiableAt (by simp)
  have hsurj : ∀ v : TangentSpace (𝓙 n) (γ t), ∃ u,
      mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) γ t u = v := fun v =>
    ⟨(hγl.mfderivToContinuousLinearEquiv (by simp)).symm v,
      (hγl.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply v⟩
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  have h3 : ∀ u, mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) (fun t => c ((r ∘ γ) t)) t u =
      mfderiv (𝓙 n) (𝓙 n) (c ∘ r) (γ t)
        (mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) γ t u) := fun u =>
    mfderiv_comp_apply t (hf.mdifferentiableAt (by simp)) hγm u
  have h4 : ∀ u, fderiv ℂ (fun t => ((r ∘ γ) t).matrices) t u = fderiv ℂ stabilise (ι (γ t))
      (mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι (γ t)
        (mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) γ t u)) := fun u => by
    have h5 : fderiv ℂ (ι ∘ γ) t u = mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι (γ t)
        (mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) γ t u) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply t (hι.contMDiff.mdifferentiableAt (by simp)) hγm u
    rw [← h5, show (fun t => ((r ∘ γ) t).matrices) = stabilise ∘ ι ∘ γ from hmat,
      fderiv_comp t hst.differentiableAt
        (mdifferentiableAt_iff_differentiableAt.1 (hιγ.mdifferentiableAt (by simp)))]
    rfl
  have h5 := h2 v w
  rw [h3, h3] at h5
  refine h5.trans ((congrArg₂ (fun a b => twistedCharacterForm (n + 1) (r (γ t)).matrices a b)
    (h4 v) (h4 w)).trans ?_)
  rw [hr']
  rfl

omit [TopologicalSpace N] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) N] [IsManifold (𝓙 n) ω N]
  [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M] [IsManifold (𝓙 n) ω M] in
include hr hr' in
/-- Different points of the chart have representatives which are not conjugate. -/
theorem eq_of_conj (hι : Injective ι) {x y : N} {A : SL(2, ℂ)}
    (hA : ∀ γ, (r y).1 γ = A * (r x).1 γ * A⁻¹) : x = y := by
  have hmem : ∀ x, ι x ∈ twistedNeighbourhood n := fun x => hr ▸ mem_range_self x
  have hs : ∀ s, Matrix.of (stabilise (ι y) s) =
      A.1 * Matrix.of (stabilise (ι x) s) * (A⁻¹).1 := fun s => by
    rw [← hr', ← hr']
    exact congrArg Subtype.val (hA (e (.of s)))
  have h1 := hs (Sum.inl (Fin.last n))
  have h2 := hs (Sum.inr (Fin.last n))
  simp only [stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Equiv.apply_symm_apply] at h1 h2
  have hA' := eq_one_or_eq_neg_one_of_slice (det_commutatorProduct (hmem x)) (hmem x).2
    (det_commutatorProduct (hmem y)) (hmem y).2 h1 h2
  have hst : ∀ s, stabilise (ι y) s = stabilise (ι x) s := fun s => Matrix.of.injective (by
    rw [hs s]
    rcases hA' with rfl | rfl <;> simp)
  refine hι (funext fun s => ?_)
  rcases s with i | i
  · simpa [stabilise] using (hst (Sum.inl i.castSucc)).symm
  · simpa [stabilise] using (hst (Sum.inr i.castSucc)).symm

end

/-- **The explicit chart embeds in the twisted character variety**: the classes of the
representatives are an open part of every model of the variety, with its symplectic form. -/
theorem isOpenEmbedding_classOf {π : Type u} [Group π] {n : ℕ}
    {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
    {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    {c : TwistedRep e → M} (hc : IsTwistedCharacterVariety σ c)
    [TopologicalSpace N] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) N]
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω N] {ι : N → SurfaceTuple n}
    (hι : IsSmoothEmbedding 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, SurfaceTuple n) ω ι)
    (hr : range ι = twistedNeighbourhood n) {r : N → TwistedRep e}
    (hr' : ∀ x, (r x).matrices = stabilise (ι x)) :
    IsOpenEmbedding (c ∘ r) ∧
      IsLocalDiffeomorph 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω
        (c ∘ r) ∧
      ∀ (x : N) (v w : TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x),
        σ (c (r x)) ![mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
            𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (c ∘ r) x v,
          mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
            𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (c ∘ r) x w] =
        twistedSurfaceForm stabilise (ι x)
          (mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, SurfaceTuple n) ι x v)
          (mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, SurfaceTuple n) ι x w) := by
  have hf := contMDiffAt_classOf hι hr hc hr'
  have hl : IsLocalDiffeomorph (𝓙 n) (𝓙 n) ω (c ∘ r) := fun x => by
    set D := mfderiv (𝓙 n) (𝓙 n) (c ∘ r) x with hD
    have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
      refine (injective_iff_map_eq_zero (mfderiv (𝓙 n) 𝓘(ℂ, SurfaceTuple n) ι x)).1
        (hι.isImmersion.injective_mfderiv (by simp) x) v ?_
      refine twistedSurfaceForm_separatingLeft (hr ▸ mem_range_self x)
        (trace_letterVariation_mfderiv hι hr x v) fun w hw => ?_
      obtain ⟨w, rfl⟩ := exists_mfderiv_eq hι hr x hw
      exact ((hf x).2 v w).symm.trans ((σ (c (r x))).map_coord_zero 0 hv)
    let D' : Coord (n * 3) × Coord (n * 3) →ₗ[ℂ] Coord (n * 3) × Coord (n * 3) := D.toLinearMap
    exact isLocalDiffeomorphAt_of_bijective_mfderiv_complex (hf x).1
      ⟨hinj, LinearMap.injective_iff_surjective (f := D').1 hinj⟩
  exact ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun x y h => ((hc.2.1 _ _).1 h).elim fun A hA =>
      eq_of_conj hr hr' hι.isEmbedding.injective hA) hl.isOpenMap, hl, fun x => (hf x).2⟩

end FurtherTheory.LagrangianFloer
