/-
Contact forms whose Reeb directions are vertical in slabs of given charts.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SlideForm
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChart

/-!
# Slabs in which the Reeb directions are vertical

Let `l` be a contact form on a three-manifold that is positive on a field `X` and whose Reeb
directions lie in given cones about `X`.  In finitely many charts in which `X` is vertical there are
slabs such that `l` can be changed to a form of the same kind whose Reeb directions are those of `X`
in all slabs.  In one chart a slide does this, which presses the slab together.  The slabs of other
charts only become a little thinner.

## Main definitions

* `FurtherProofs.TautFoliation.IsSteepForm`: the contact forms in question.

## Main results

* `FurtherProofs.TautFoliation.exists_isContactForm_vertical`
-/

open Set Filter Topology
open scoped ContDiff Manifold
open GaugeAnalysis.ContactExistence FurtherProofs.TautFoliation.Slide

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {o : Manifold.Orientation (𝓡 3) M}
  {α l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E}
  {X : M → EuclideanSpace ℝ (Fin 3)} {c k : ℝ} {φ : OpenPartialHomeomorph M Space3}
  {C D : Set Space3} {s : Space3 → ℝ} {x : M} {y : Space3}

/-- A contact form that is positive on a field and whose Reeb directions lie in the interior of the
cones. -/
structure IsSteepForm (o : Manifold.Orientation (𝓡 3) M) (X : M → EuclideanSpace ℝ (Fin 3))
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (e : M → E) (c : ℝ)
    (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isContactForm : Manifold3.IsContactForm o l
  pos : ∀ x, 0 < l x ![X x]
  lt : ∀ x, ∀ v ∈ reebAt l x, c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) < α x ![v]

/-- At the point `x` the vector of the field `X` lies in the kernel of `dl`. -/
private abbrev IsVerticalAt (X : M → EuclideanSpace ℝ (Fin 3))
    (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) : Prop :=
  ∀ w, Manifold.extDeriv (𝓡 3) l x ![X x, w] = 0

section Chart

variable (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
include hφ

omit [IsManifold (𝓡 3) ∞ M] in
theorem mdifferentiable_of_mem_maximalAtlas : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem mfderiv_mfderiv_symm (hy : y ∈ φ.target) (v : Space3) :
    mfderiv (𝓡 3) (𝓡 3) φ (φ.symm y) (mfderiv (𝓡 3) (𝓡 3) φ.symm y v) = v :=
  DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas hφ).comp_symm_deriv hy) v

omit [IsManifold (𝓡 3) ∞ M] in
theorem exists_eq_mfderiv_symm (hy : y ∈ φ.target) (v : TangentSpace (𝓡 3) (φ.symm y)) :
    ∃ u : Space3, v = mfderiv (𝓡 3) (𝓡 3) φ.symm y u := by
  refine ⟨mfderiv (𝓡 3) (𝓡 3) φ (φ.symm y) v, ?_⟩
  have h := DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas hφ).symm_comp_deriv
    (φ.map_target hy)) v
  rw [φ.right_inv hy] at h
  exact h.symm

/-- A contact form is not zero on the kernel of its exterior derivative. -/
theorem covectorIn_dualVector_ne_zero (hy : y ∈ φ.target) (hl : Manifold3.IsContactForm o l) :
    covectorIn φ l y (dualVector (formIn φ (Manifold.extDeriv (𝓡 3) l) y)) ≠ 0 := by
  rw [← contactVolume_apply_chart]
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    ((mdifferentiable_of_mem_maximalAtlas hφ).symm.mfderiv hy).toLinearEquiv
  have hB : ∀ i, B i = mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i) := fun i =>
    (Module.Basis.map_apply _ _ i).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm y) (by
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rfl))
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o (φ.symm y)
  intro h1
  have h2 := DFunLike.congr_fun ((contactVolume l (φ.symm y)).toAlternatingMap.eq_smul_basis_det B)
    (frame b₀)
  have h3 : (contactVolume l (φ.symm y)).toAlternatingMap B = 0 := (congrArg
    (contactVolume l (φ.symm y)) (funext hB)).trans h1
  rw [AlternatingMap.smul_apply, h3, zero_smul] at h2
  exact (hl.2 (φ.symm y) b₀ h₀).ne' h2

end Chart

/-- The exterior derivative on vectors that come from a chart. -/
theorem extDeriv_apply_chart (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (y v w : Space3) : Manifold.extDeriv (𝓡 3) l (φ.symm y)
      ![mfderiv (𝓡 3) (𝓡 3) φ.symm y v, mfderiv (𝓡 3) (𝓡 3) φ.symm y w] =
        formIn φ (Manifold.extDeriv (𝓡 3) l) y ![v, w] := by
  refine congrArg (Manifold.extDeriv (𝓡 3) l (φ.symm y)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-! ### The cones in a chart -/

omit [IsManifold (𝓡 3) ∞ M] in
variable (α e c φ) in
/-- The interior of the cones, in a chart. -/
def chartCone : Set (Space3 × Space3) :=
  {q | c * ‖fderiv ℝ (e ∘ φ.symm) q.1 q.2‖ < covectorIn φ α q.1 q.2}

omit [IsManifold (𝓡 3) ∞ M] in
theorem mem_chartCone (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hy : y ∈ φ.target) {v : Space3} :
    (y, v) ∈ chartCone α e c φ ↔ c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e (φ.symm y)
      (mfderiv (𝓡 3) (𝓡 3) φ.symm y v)) < α (φ.symm y) ![mfderiv (𝓡 3) (𝓡 3) φ.symm y v] := by
  have h := mfderiv_comp y ((he.mdifferentiable (by simp)) (φ.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas hφ hy).mdifferentiableAt (by simp))
  rw [← covectorIn_apply, chartCone, mem_ofPred_eq, ← mfderiv_eq_fderiv]
  exact Eq.to_iff (congrArg (fun w => c * norm (E := E) w < covectorIn φ α y v)
    (DFunLike.congr_fun h v))

omit [IsManifold (𝓡 3) ∞ M] in
theorem smul_mem_chartCone {v : Space3} {a : ℝ} (ha : 0 < a) (hv : (y, v) ∈ chartCone α e c φ) :
    (y, a • v) ∈ chartCone α e c φ := by
  have hv' : c * ‖fderiv ℝ (e ∘ φ.symm) y v‖ < covectorIn φ α y v := hv
  change c * ‖fderiv ℝ (e ∘ φ.symm) y (a • v)‖ < covectorIn φ α y (a • v)
  have h : covectorIn φ α y (a • v) = a * covectorIn φ α y v := by simp
  rw [map_smul, h, norm_smul, Real.norm_of_nonneg ha.le]
  nlinarith [mul_lt_mul_of_pos_left hv' ha]

omit [IsManifold (𝓡 3) ∞ M] in
theorem convex_chartCone (hc : 0 ≤ c) (y : Space3) : Convex ℝ {v | (y, v) ∈ chartCone α e c φ} := by
  intro v hv w hw s t hs ht hst
  have hv' : c * ‖fderiv ℝ (e ∘ φ.symm) y v‖ < covectorIn φ α y v := hv
  have hw' : c * ‖fderiv ℝ (e ∘ φ.symm) y w‖ < covectorIn φ α y w := hw
  change c * ‖fderiv ℝ (e ∘ φ.symm) y (s • v + t • w)‖ < covectorIn φ α y (s • v + t • w)
  have h1 : ‖fderiv ℝ (e ∘ φ.symm) y (s • v + t • w)‖ ≤
      s * ‖fderiv ℝ (e ∘ φ.symm) y v‖ + t * ‖fderiv ℝ (e ∘ φ.symm) y w‖ := by
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have h2 : covectorIn φ α y (s • v + t • w) =
    s * covectorIn φ α y v + t * covectorIn φ α y w := by simp
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    subst hst
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hv' hs, mul_le_mul_of_nonneg_left hw'.le ht]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field in a chart in which it is vertical. -/
theorem field_eq (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hX : ∀ x ∈ φ.source, mfderiv (𝓡 3) (𝓡 3) φ x (X x) = EuclideanSpace.single 2 k)
    (hy : y ∈ φ.target) : X (φ.symm y) = mfderiv (𝓡 3) (𝓡 3) φ.symm y (k • unit 2) := by
  obtain ⟨u, hu⟩ := exists_eq_mfderiv_symm hφ hy (X (φ.symm y))
  have h1 := hX _ (φ.map_target hy)
  have h2 : EuclideanSpace.single 2 k = k • unit 2 := by
    ext i
    simp
  rw [hu, mfderiv_mfderiv_symm hφ hy, h2] at h1
  rw [hu, h1]

/-! ### One slide -/

section Step

variable (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c)
  (hXα : ∀ x, c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (X x)) < α x ![X x])
  (hφ : IsSteepChart X α e c φ) (hl : IsSteepForm o X α e c l)
include he hφ

include hα hc hXα in
theorem isConeField_chartCone (hC : C ⊆ φ.target) : IsConeField C (chartCone α e c φ) := by
  have hφa := hφ.mem_maximalAtlas
  refine ⟨fun y hy v hv => ?_, convex_chartCone hc.le, fun y v a ha => smul_mem_chartCone ha,
    fun y hy => ?_⟩
  · have h1 : ContinuousAt (fderiv ℝ (e ∘ φ.symm)) y :=
      ((he.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas hφa
        (hC hy))).contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun q : Space3 × Space3 => c * ‖fderiv ℝ (e ∘ φ.symm) q.1 q.2‖)
        (y, v) := continuousAt_const.mul ((ContinuousAt.comp (f := Prod.fst) (x := (y, v)) h1
      continuousAt_fst).clm_apply continuousAt_snd).norm
    exact h2.eventually_lt ((ContinuousAt.comp (f := Prod.fst) (x := (y, v)) (contDiffAt_covectorIn
      hα hφa (hC hy)).continuousAt continuousAt_fst).clm_apply continuousAt_snd) hv
  · obtain ⟨k, hk, hX⟩ := hφ.exists_vertical
    have h1 : (y, k • unit 2) ∈ chartCone α e c φ := by
      rw [mem_chartCone he hφa (hC hy), ← field_eq hφa hX (hC hy)]
      exact hXα _
    have h2 := smul_mem_chartCone (inv_pos.2 hk) h1
    rwa [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at h2

include hl in
/-- The Reeb direction in a chart lies in the cone and points upwards. -/
theorem dualVector_mem_chartCone (hy : y ∈ φ.target) {q : Space3} {r : ℝ}
    (hq : q = dualVector (formIn φ (Manifold.extDeriv (𝓡 3) l) y)) (hr : r = covectorIn φ l y q) :
    (y, r • q) ∈ chartCone α e c φ ∧ 0 < r * q 2 := by
  have hφa := hφ.mem_maximalAtlas
  have h0 : r ≠ 0 := by
    rw [hr, hq]
    exact covectorIn_dualVector_ne_zero hφa hy hl.isContactForm
  have h1 : mfderiv (𝓡 3) (𝓡 3) φ.symm y (r • q) ∈ reebAt l (φ.symm y) := by
    refine ⟨?_, fun w => ?_⟩
    · rw [← covectorIn_apply, map_smul, ← hr]
      exact mul_self_pos.2 h0
    · obtain ⟨u, rfl⟩ := exists_eq_mfderiv_symm hφa hy w
      rw [extDeriv_apply_chart, apply_two, ← hq]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have h2 := hl.lt _ _ h1
  have h3 := hφ.steep _ (φ.map_target hy) _ (show _ ∈ coneAt α e c _ from h2.le) _ rfl
  rw [mfderiv_mfderiv_symm hφa hy] at h3
  simp only [PiLp.smul_apply, smul_eq_mul] at h3
  refine ⟨(mem_chartCone he hφa hy).2 h2, ?_⟩
  by_contra! h4
  have h5 : r • q = 0 := by
    have h6 : r * q 0 = 0 := abs_nonpos_iff.1 (by linarith [h3.1])
    have h7 : r * q 1 = 0 := abs_nonpos_iff.1 (by linarith [h3.2])
    have h8 : r * q 2 = 0 :=
      le_antisymm h4 ((mul_nonneg (by norm_num) (abs_nonneg _)).trans h3.1)
    ext i
    fin_cases i
    exacts [h6, h7, h8]
  have h6 := congrArg (covectorIn φ l y) h5
  rw [map_smul, ← hr, map_zero] at h6
  exact h0 (mul_self_eq_zero.1 h6)

/-- After the slide the form is positive on the field, and its Reeb direction lies in the cone. -/
def KeepsCone (φ : OpenPartialHomeomorph M Space3)
    (α l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (e : M → E) (c : ℝ) (s : Space3 → ℝ)
    (y : Space3) : Prop :=
  0 < covectorIn φ (slideForm φ l s) y (unit 2) ∧
    ∀ r, r = covectorIn φ l y (dualVector (formIn φ (Manifold.extDeriv (𝓡 3) l) y)) →
      ∀ q, q = dualVector (formIn φ (Manifold.extDeriv (𝓡 3) (slideForm φ l s)) y) →
        0 < r * covectorIn φ (slideForm φ l s) y q ∧ (y, r • q) ∈ chartCone α e c φ

variable [T2Space M]

include hα hc hXα hl in
/-- There are slides that press a neighbourhood of `D` together, keep the Reeb directions in the
cones, and do not move the compact set `K` out of the open set `O`. -/
theorem exists_isSlide {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hD : IsCompact D) (hDφ : D ⊆ φ.target) {a : ℝ} (ha : ∀ y ∈ D, y 2 = a) :
    ∃ C s, IsSlide φ C s ∧ (∀ y ∈ C, KeepsCone φ α l e c s y) ∧
      (∀ y ∈ C, φ.symm y ∈ K → φ.symm (y + s y • unit 2) ∈ O) ∧
        ∀ᶠ y in 𝓝ˢ D, fderiv ℝ s y = -height := by
  obtain ⟨C, hC, hCφ, hs⟩ := exists_slide height hD φ.open_target hDφ ha
  have hφa := hφ.mem_maximalAtlas
  have hls := hl.isContactForm.1
  obtain ⟨k, hk, hX⟩ := hφ.exists_vertical
  have h1 := eventually_slide (L := covectorIn φ l) (Ω := formIn φ (Manifold.extDeriv (𝓡 3) l))
    φ.open_target hC hCφ
    (fun y hy => (contDiffAt_covectorIn hls hφa (hCφ hy)).of_le (by simp))
    (fun y hy => (contDiffAt_formIn hls.extDeriv hφa (hCφ hy)).continuousAt)
    (isConeField_chartCone he hα hc hXα hφ hCφ) (fun y hy => by
      have h1 := hl.pos (φ.symm y)
      rw [field_eq hφa hX (hCφ hy), ← covectorIn_apply, map_smul, smul_eq_mul] at h1
      exact pos_of_mul_pos_right h1 hk.le)
    (fun y hy => (dualVector_mem_chartCone he hφ hl (hCφ hy) rfl rfl).2)
    (fun y hy => (dualVector_mem_chartCone he hφ hl (hCφ hy) rfl rfl).1)
  have hCK : IsCompact (C ∩ φ.symm ⁻¹' K) := hC.of_isClosed_subset
    ((φ.continuousOn_symm.mono hCφ).preimage_isClosed_of_isClosed hC.isClosed hK.isClosed)
      inter_subset_left
  have h2 : ∀ᶠ q : ℝ × (Space3 →L[ℝ] ℝ) in 𝓝 0, ∀ y ∈ C ∩ φ.symm ⁻¹' K,
      φ.symm (y + q.1 • unit 2) ∈ O := by
    refine hCK.eventually_forall_of_forall_eventually fun y hy => ?_
    have h1 : Continuous fun z : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 => z.2 + z.1.1 • unit 2 := by
      fun_prop
    have h2 := h1.tendsto ((0 : ℝ × (Space3 →L[ℝ] ℝ)), y)
    simp only [Prod.fst_zero, zero_smul, add_zero] at h2
    exact h2.eventually ((φ.continuousAt_symm (hCφ hy.1)).eventually (hO.mem_nhds (hKO hy.2)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨s, hss, hsC, hs1, hsD⟩ := hs ε hε
  have hq : ∀ y, ∃ κ ∈ Icc (0 : ℝ) 1, dist (s y, fderiv ℝ s y + κ • height)
      (0 : ℝ × (Space3 →L[ℝ] ℝ)) < ε := fun y => by
    obtain ⟨h1, κ, hκ, h2⟩ := hs1 y
    exact ⟨κ, hκ, by rw [dist_zero_right, Prod.norm_def]; exact max_lt h1 h2⟩
  have hslide : IsSlide φ C s := ⟨hss, hC, hCφ, hsC, fun y hy => by
    by_cases hyC : y ∈ C
    · obtain ⟨κ, hκ, h1⟩ := hq y
      exact ((hball h1).1 y hyC κ hκ _ rfl).1
    · rwa [hsC y hyC, zero_smul, add_zero]⟩
  refine ⟨C, s, hslide, fun y hy => ?_, fun y hy hyK => ?_, hsD⟩
  · obtain ⟨κ, hκ, h1⟩ := hq y
    have h2 := ((hball h1).1 y hy κ hκ _ (add_sub_cancel_right _ _).symm).2
    rw [KeepsCone, hslide.covectorIn_slideForm hφa hls (hCφ hy),
      hslide.formIn_extDeriv_slideForm hφa hls (hCφ hy)]
    exact ⟨h2.1, fun r hr q hq => hr ▸ h2.2 q hq⟩
  · obtain ⟨κ, hκ, h1⟩ := hq y
    exact (hball h1).2 y ⟨hy, hyK⟩

variable (hs : IsSlide φ C s)
include hs

include hl in
theorem isSteepForm_slideForm (hk : ∀ y ∈ C, KeepsCone φ α l e c s y) :
    IsSteepForm o X α e c (slideForm φ l s) := by
  have hφa := hφ.mem_maximalAtlas
  have hls := hl.isContactForm.1
  refine ⟨⟨hs.isSmoothForm_slideForm hφa hls, fun x => ?_⟩, fun x => ?_, fun x v hv => ?_⟩ <;>
    by_cases hx : x ∈ φ.symm '' C
  · obtain ⟨y, hy, rfl⟩ := hx
    refine isPositiveAt_of_mul_pos (hl.isContactForm.2 _)
      (v := fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i)) ?_
    change 0 < (contactVolume l (φ.symm y) fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i)) *
      contactVolume (slideForm φ l s) (φ.symm y) fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i)
    rw [contactVolume_apply_chart, contactVolume_apply_chart]
    exact ((hk y hy).2 _ rfl _ rfl).1
  · intro B hB
    have h1 := hs.slideForm_of_notMem hφa hls hx
    have h2 : contactVolume (slideForm φ l s) x = contactVolume l x :=
      congrArg₂ (fun (a : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (b : Space3 [⋀^Fin 2]→L[ℝ] ℝ) =>
        Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b) h1.1 h1.2
    exact (hl.isContactForm.2 x B hB).trans_eq (DFunLike.congr_fun h2 (frame B)).symm
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨k, hk0, hX⟩ := hφ.exists_vertical
    rw [field_eq hφa hX (hs.subset_target hy), ← covectorIn_apply, map_smul]
    exact mul_pos hk0 (hk y hy).1
  · rw [(hs.slideForm_of_notMem hφa hls hx).1]
    exact hl.pos x
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨u, rfl⟩ := exists_eq_mfderiv_symm hφa (hs.subset_target hy) v
    obtain ⟨r, hr⟩ : ∃ r, r = covectorIn φ l y (dualVector (formIn φ
      (Manifold.extDeriv (𝓡 3) l) y)) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = dualVector (formIn φ (Manifold.extDeriv (𝓡 3)
      (slideForm φ l s)) y) := ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := (hk y hy).2 r hr q hq
    obtain ⟨h3, h4⟩ := hv
    have hq0 : q ≠ 0 := fun h => by simp [h] at h1
    obtain ⟨a, ha⟩ := exists_eq_smul_dualVector (hq ▸ hq0) (v := u) fun w => by
      rw [← extDeriv_apply_chart]
      exact h4 _
    rw [← hq] at ha
    rw [← covectorIn_apply, ha, map_smul, smul_eq_mul] at h3
    have h5 : 0 < a * r := by
      by_contra! h
      nlinarith [mul_pos h1 h3, sq_nonneg (covectorIn φ (slideForm φ l s) y q)]
    have h6 := smul_mem_chartCone (div_pos_iff.2 (pos_and_pos_or_neg_and_neg_of_mul_pos h5)) h2
    have h7 : r ≠ 0 := fun h => by simp [h] at h1
    rw [smul_smul, div_mul_cancel₀ _ h7, ← ha] at h6
    exact (mem_chartCone he hφa (hs.subset_target hy)).1 h6
  · have h1 := hs.slideForm_of_notMem hφa hls hx
    refine hl.lt x v ⟨h1.1 ▸ hv.1, fun w => ?_⟩
    rw [← h1.2]
    exact hv.2 w

omit he

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slide carries the field to a multiple of itself. -/
theorem mfderiv_slideMap_field {k : ℝ}
    (hX : ∀ x ∈ φ.source, mfderiv (𝓡 3) (𝓡 3) φ x (X x) = EuclideanSpace.single 2 k)
    (hx : x ∈ φ.source) : mfderiv (𝓡 3) (𝓡 3) (slideMap φ s) x (X x) =
      (1 + fderiv ℝ s (φ x) (unit 2)) • X (slideMap φ s x) := by
  have hφa := hφ.mem_maximalAtlas
  have hy := φ.map_source hx
  have h1 := hs.mfderiv_slideMap hφa hy (k • unit 2)
  rw [← field_eq hφa hX hy, φ.left_inv hx, slideDeriv_smul_unit] at h1
  rw [h1, slideMap, if_pos hx, field_eq hφa hX (hs.mem_target _ hy), mul_comm, mul_smul]
  exact map_smul (mfderiv (𝓡 3) (𝓡 3) φ.symm _) _ _

include hl in
theorem isVerticalAt_slideForm {a : ℝ}
    (ha : mfderiv (𝓡 3) (𝓡 3) (slideMap φ s) x (X x) = a • X (slideMap φ s x))
    (h : a = 0 ∨ IsVerticalAt X l (slideMap φ s x)) : IsVerticalAt X (slideForm φ l s) x := by
  intro w
  have h1 : Manifold.extDeriv (𝓡 3) (slideForm φ l s) x ![X x, w] =
      (Manifold.extDeriv (𝓡 3) l (slideMap φ s x)).toAlternatingMap (Matrix.vecCons
        (a • X (slideMap φ s x)) ![mfderiv (𝓡 3) (𝓡 3) (slideMap φ s) x w]) := by
    rw [hs.extDeriv_slideForm hφ.mem_maximalAtlas hl.isContactForm.1, ← ha]
    refine congrArg (Manifold.extDeriv (𝓡 3) l (slideMap φ s x)) (funext fun i => ?_)
    fin_cases i <;> rfl
  refine h1.trans (((Manifold.extDeriv (𝓡 3) l (slideMap φ s x)).toAlternatingMap.map_vecCons_smul
    _ a _).trans ?_)
  rcases h with rfl | h
  · exact zero_smul ℝ _
  · exact (congrArg (a • ·) (h _)).trans (smul_zero a)

end Step

variable [T2Space M]

/-- One compact set at constant height in one chart is treated, and a given compact set is kept. -/
theorem exists_isSteepForm_step (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c)
    (hXα : ∀ x, c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (X x)) < α x ![X x])
    (hφ : IsSteepChart X α e c φ) (hl : IsSteepForm o X α e c l) {K : Set M} (hK : IsCompact K)
    (hKl : ∀ᶠ x in 𝓝ˢ K, IsVerticalAt X l x) (hD : IsCompact D) (hDφ : D ⊆ φ.target) {a : ℝ}
    (ha : ∀ y ∈ D, y 2 = a) :
    ∃ l', IsSteepForm o X α e c l' ∧ ∀ᶠ x in 𝓝ˢ (K ∪ φ.symm '' D), IsVerticalAt X l' x := by
  obtain ⟨O, hO, hKO, hOl⟩ := mem_nhdsSet_iff_exists.1 hKl
  obtain ⟨C, s, hs, h1, h2, h3⟩ := exists_isSlide he hα hc hXα hφ hl hK hO hKO hD hDφ ha
  obtain ⟨k, -, hX⟩ := hφ.exists_vertical
  refine ⟨slideForm φ l s, isSteepForm_slideForm he hφ hl hs h1, ?_⟩
  rw [nhdsSet_union, eventually_sup]
  constructor
  · refine eventually_of_mem ((hO.preimage (hs.contMDiff_slideMap
      hφ.mem_maximalAtlas).continuous).mem_nhdsSet.2 fun x hx => ?_) fun x hx => ?_
    · by_cases hxC : x ∈ φ.symm '' C
      · obtain ⟨y, hy, rfl⟩ := hxC
        rw [mem_preimage, slideMap_symm s (hs.subset_target hy)]
        exact h2 y hy hx
      · rw [mem_preimage, hs.slideMap_of_notMem hxC]
        exact hKO hx
    · by_cases hxs : x ∈ φ.source
      · exact isVerticalAt_slideForm hφ hl hs (mfderiv_slideMap_field hφ hs hX hxs) (.inr (hOl hx))
      · have hxC : x ∉ φ.symm '' C := fun ⟨y, hy, h⟩ =>
          hxs (h ▸ φ.map_target (hs.subset_target hy))
        refine isVerticalAt_slideForm (a := 1) hφ hl hs ?_ (.inr (hOl hx))
        rw [one_smul, hs.slideMap_of_notMem hxC]
        exact hs.mfderiv_slideMap_of_notMem hxC (X x)
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h4 : Tendsto φ (𝓝 (φ.symm y)) (𝓝 y) := by
      have := φ.continuousAt (φ.map_target (hDφ hy))
      rwa [ContinuousAt, φ.right_inv (hDφ hy)] at this
    filter_upwards [h4.eventually (eventually_nhdsSet_iff_forall.1 h3 y hy),
      φ.open_source.mem_nhds (φ.map_target (hDφ hy))] with x hx hxs
    exact isVerticalAt_slideForm hφ hl hs (mfderiv_slideMap_field hφ hs hX hxs)
      (.inl (by simp [hx]))

/-- A square across the vertical direction. -/
private def square (a : ℝ) : Set Space3 := {y | |y 0| ≤ 2 ∧ |y 1| ≤ 2 ∧ y 2 = a}

private theorem isCompact_square (a : ℝ) : IsCompact (square a) := by
  have h1 : IsCompact (univ.pi ![Icc (-2) 2, Icc (-2) 2, {a}]) := isCompact_univ_pi fun i => by
    fin_cases i
    exacts [isCompact_Icc, isCompact_Icc, isCompact_singleton]
  convert h1.image (PiLp.continuous_toLp 2 _)
  ext y
  refine ⟨fun h => ⟨y.ofLp, fun i _ => ?_, rfl⟩, ?_⟩
  · fin_cases i
    exacts [abs_le.1 h.1, abs_le.1 h.2.1, h.2.2]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨abs_le.2 (hz 0 trivial), abs_le.2 (hz 1 trivial), hz 2 trivial⟩

/-- The squares at given heights in given charts are treated one after the other. -/
theorem exists_isSteepForm_list (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c)
    (hXα : ∀ x, c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (X x)) < α x ![X x])
    (hl : IsSteepForm o X α e c l) {n : ℕ} {φ : Fin n → OpenPartialHomeomorph M Space3}
    (hφ : ∀ i, IsSteepChart X α e c (φ i)) (L : List (Fin n × ℝ)) (hL : ∀ j ∈ L, |j.2| ≤ 4) :
    ∃ l', IsSteepForm o X α e c l' ∧ ∀ j ∈ L, ∀ᶠ x in 𝓝ˢ ((φ j.1).symm '' square j.2),
      IsVerticalAt X l' x := by
  have hsq : ∀ i (a : ℝ), |a| ≤ 4 → square a ⊆ (φ i).target := fun i a ha y hy =>
    (hφ i).subset_target ⟨hy.1.trans (by norm_num), hy.2.1.trans (by norm_num), hy.2.2 ▸ ha⟩
  induction L with
  | nil => exact ⟨l, hl, by simp⟩
  | cons j L ih =>
    obtain ⟨l₁, h1, h2⟩ := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    have hK : IsCompact (⋃ j ∈ L.toFinset, (φ j.1).symm '' square j.2) :=
      L.toFinset.isCompact_biUnion fun j hj => (isCompact_square _).image_of_continuousOn
        ((φ j.1).continuousOn_symm.mono (hsq _ _ (hL j (List.mem_cons_of_mem _
          (List.mem_toFinset.1 hj)))))
    obtain ⟨l₂, h3, h4⟩ := exists_isSteepForm_step he hα hc hXα (hφ j.1) h1 hK
      (eventually_nhdsSet_iff_forall.2 fun x hx => by
        obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
        exact eventually_nhdsSet_iff_forall.1 (h2 j (List.mem_toFinset.1 hj)) x hx)
      (isCompact_square j.2) (hsq _ _ (hL j List.mem_cons_self)) fun y hy => hy.2.2
    refine ⟨l₂, h3, fun j' hj' => h4.filter_mono (nhdsSet_mono ?_)⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact subset_union_right
    · exact (subset_iUnion₂ (s := fun (j : Fin n × ℝ) (_ : j ∈ L.toFinset) =>
        (φ j.1).symm '' square j.2) j' (List.mem_toFinset.2 hj')).trans subset_union_left

/-- **Slabs with vertical Reeb directions.**  A contact form that is positive on the field `X` and
whose Reeb directions lie in the cones can be changed to one of the same kind, for which `X` spans
the Reeb directions in two slabs of each of finitely many steep charts. -/
theorem exists_isContactForm_vertical {c' : ℝ} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c) (hcc : c < c')
    (hXα : ∀ x, X x ≠ 0 ∧ X x ∈ coneAt α e c' x) (hl : Manifold3.IsContactForm o l)
    (hXl : ∀ x, 0 < l x ![X x]) (hlα : ∀ x, reebAt l x ⊆ coneAt α e c' x) {n : ℕ}
    {φ : Fin n → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : ∀ i, IsSteepChart X α e c (φ i)) :
    ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold3.IsContactForm o l' ∧
      (∀ x, 0 < l' x ![X x]) ∧ (∀ x, reebAt l' x ⊆ coneAt α e c x) ∧
      ∀ i, ∃ a b : ℝ, 2 < a ∧ a < b ∧ b < 3 ∧ ∀ x ∈ (φ i).source, |φ i x 0| < 2 →
        |φ i x 1| < 2 → |φ i x 2| ∈ Ioo a b → ∀ w, Manifold.extDeriv (𝓡 3) l' x ![X x, w] = 0 := by
  have hlt : ∀ x (v : TangentSpace (𝓡 3) x), v ≠ 0 → v ∈ coneAt α e c' x →
      c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) < α x ![v] := fun x v hv h => by
    refine (mul_lt_mul_of_pos_right hcc (norm_pos_iff.2 fun h0 => hv (hi x ?_))).trans_le h
    exact h0.trans (map_zero _).symm
  have hl0 : IsSteepForm o X α e c l := ⟨hl, hXl, fun x v hv => hlt x v (fun h => by
    have := hv.1
    rw [h] at this
    exact this.ne' ((l x).map_coord_zero 0 rfl)) (hlα x hv)⟩
  obtain ⟨l', h1, h2⟩ := exists_isSteepForm_list he hα hc (fun x => hlt x _ (hXα x).1 (hXα x).2)
    hl0 hφ ((List.finRange n).flatMap fun i => [(i, 5 / 2), (i, -(5 / 2))]) (by
      intro j hj
      obtain ⟨i, -, hj⟩ := List.mem_flatMap.1 hj
      rcases List.mem_pair.1 hj with rfl | rfl <;> norm_num [abs_le])
  refine ⟨l', h1.isContactForm, h1.pos, fun x v hv => (h1.lt x v hv).le, fun i => ?_⟩
  have key (a : ℝ) (ha : |a| ≤ 4) (h : ∀ᶠ x in 𝓝ˢ ((φ i).symm '' square a), IsVerticalAt X l' x) :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ square a, IsVerticalAt X l' ((φ i).symm (y + t • unit 2)) := by
    refine (isCompact_square a).eventually_forall_of_forall_eventually fun y hy => ?_
    have h3 : Continuous fun z : ℝ × Space3 => z.2 + z.1 • unit 2 := by fun_prop
    have h4 := h3.tendsto ((0 : ℝ), y)
    simp only [zero_smul, add_zero] at h4
    have hyt : y ∈ (φ i).target := (hφ i).subset_target
      ⟨hy.1.trans (by norm_num), hy.2.1.trans (by norm_num), hy.2.2 ▸ ha⟩
    exact h4.eventually (((φ i).continuousAt_symm hyt).eventually
      (eventually_nhdsSet_iff_forall.1 h _ ⟨y, hy, rfl⟩))
  have hmem (a : ℝ) (h : (i, a) = (i, (5 / 2 : ℝ)) ∨ (i, a) = (i, -(5 / 2 : ℝ))) :=
    h2 (i, a) (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_pair.2 h⟩)
  obtain ⟨h, hh, hball⟩ := Metric.eventually_nhds_iff.1 ((key (5 / 2) (by norm_num [abs_le])
    (hmem _ (.inl rfl))).and (key (-(5 / 2)) (by norm_num [abs_le]) (hmem _ (.inr rfl))))
  refine ⟨5 / 2 - min h (1 / 4), 5 / 2 + min h (1 / 4), ?_, ?_, ?_, fun x hx h0 h1 h3 => ?_⟩
  · linarith [min_le_right h (1 / 4)]
  · linarith [show 0 < min h (1 / 4) by positivity]
  · linarith [min_le_right h (1 / 4)]
  have hsq (a : ℝ) : φ i x - (φ i x 2 - a) • unit 2 ∈ square a :=
    ⟨by simpa using h0.le, by simpa using h1.le, by simp⟩
  have h4 := min_le_left h (1 / 4)
  rcases le_total 0 (φ i x 2) with h5 | h5
  · rw [abs_of_nonneg h5] at h3
    have h6 := (hball (y := φ i x 2 - 5 / 2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩)).1 _ (hsq _)
    rwa [sub_add_cancel, (φ i).left_inv hx] at h6
  · rw [abs_of_nonpos h5] at h3
    have h6 := (hball (y := φ i x 2 - -(5 / 2)) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [h3.2], by linarith [h3.1]⟩)).2 _ (hsq _)
    rwa [sub_add_cancel, (φ i).left_inv hx] at h6

end FurtherProofs.TautFoliation
