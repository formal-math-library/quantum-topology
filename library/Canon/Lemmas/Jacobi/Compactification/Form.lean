/-
Top-degree forms made of direction forms on a manifold with corners.
-/
import Canon.Lemmas.Jacobi.Compactification.Slice
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Manifold.DifferentialForm
import Mathlib.Topology.Instances.Matrix

/-!
# Products of direction forms on a manifold with corners

Maps to space that are near every point restrictions of smooth maps without zeros give a smooth
form of top degree, the antisymmetrised product of the solid angle forms at their values on their
derivatives.  Along a map into the manifold it is the same product on the derivatives of the
composites.

## Main results

* `Jacobi.Compactification.exists_smoothForm`
* `Jacobi.Compactification.cornerDeriv_mfderiv`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space pairForm pairForm_apply)

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H} {n : ℕ}

/-- The determinant of coordinate space. -/
def coordinateVolume (n : ℕ) : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ where
  toMultilinearMap := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det.toMultilinearMap
  cont := by
    change Continuous fun v => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    exact (EuclideanSpace.proj i).continuous.comp (continuous_apply j)
  map_eq_zero_of_eq' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det.map_eq_zero_of_eq'

/-- The antisymmetrised product as a multiple of the determinant. -/
def topForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (idx : H ≃ Fin n)
    (y : H → Space) (L : H → EuclideanSpace ℝ (Fin n) →L[ℝ] Space) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  pairForm hp hT y (fun h => (L h : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Space))
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∘ idx) • coordinateVolume n

theorem topForm_apply (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (idx : H ≃ Fin n)
    (y : H → Space) (L : H → EuclideanSpace ℝ (Fin n) →L[ℝ] Space)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    topForm hp hT idx y L v =
      pairForm hp hT y (fun h => (L h : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Space)) (v ∘ idx) := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  conv_rhs => rw [(pairForm hp hT y _).eq_smul_basis_det (b.reindex idx.symm)]
  rw [AlternatingMap.smul_apply, Module.Basis.det_reindex]
  have hb : (⇑(b.reindex idx.symm) : H → EuclideanSpace ℝ (Fin n)) = b ∘ idx := by
    funext a
    simp
  rw [hb, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
  (S : ∀ z : C, CornerSlice n C (z : V)) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of a map on the manifold, as a map of the model space. -/
def cornerDeriv (F : C → W) (z : C) : EuclideanSpace ℝ (Fin n) →L[ℝ] W :=
  letI := cornerChartedSpace S
  mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, W) F z

/-- The change of coordinates followed by the parametrisation is the parametrisation. -/
theorem fderiv_comp_tangentCoordChange (x₀ x : C) (hx : (x : V) ∈ (S x₀).O) :
    letI := cornerChartedSpace S
    letI := isManifold_cornerChartedSpace S
    (fderiv ℝ (S x).e ((S x).g x)).comp
        (tangentCoordChange (modelWithCornersEuclideanQuadrant n) x₀ x x) =
      fderiv ℝ (S x₀).e ((S x₀).g x) := by
  let := cornerChartedSpace S
  have := isManifold_cornerChartedSpace S
  set I := modelWithCornersEuclideanQuadrant n
  obtain ⟨hU₀, hpos₀⟩ := (S x₀).g_mem x ⟨x.2, hx⟩
  obtain ⟨hU, -⟩ := (S x).g_mem x ⟨x.2, (S x).mem_O⟩
  have hsrc : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source := by
    simp only [extChartAt_source]
    exact ⟨hx, (S x).mem_O⟩
  have hD := hasFDerivWithinAt_tangentCoordChange (I := I) hsrc
  rw [extChartAt_corner_apply S x₀ hx] at hD
  have he : (S x₀).e ((S x₀).g x) = x := (S x₀).e_g x ⟨x.2, hx⟩
  have hcomp : HasFDerivWithinAt ((S x).e ∘ (extChartAt I x ∘ (extChartAt I x₀).symm))
      ((fderiv ℝ (S x).e ((S x).g x)).comp (tangentCoordChange I x₀ x x)) (range I)
      ((S x₀).g x) := by
    refine HasFDerivAt.comp_hasFDerivWithinAt _ ?_ hD
    rw [Function.comp_apply, ← extChartAt_corner_apply S x₀ hx,
      (extChartAt I x₀).left_inv hsrc.1, extChartAt_corner_apply S x (S x).mem_O]
    exact (((S x).contDiffOn_e.contDiffAt ((S x).isOpen_U.mem_nhds hU)).differentiableAt
      (by simp)).hasFDerivAt
  have hself : HasFDerivWithinAt (S x₀).e (fderiv ℝ (S x₀).e ((S x₀).g x)) (range I)
      ((S x₀).g x) :=
    (((S x₀).contDiffOn_e.contDiffAt ((S x₀).isOpen_U.mem_nhds hU₀)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have heq : ∀ y ∈ (S x₀).U ∩ (S x₀).e ⁻¹' (S x).O, y ∈ range I →
      (S x₀).e y = ((S x).e ∘ (extChartAt I x ∘ (extChartAt I x₀).symm)) y := by
    intro y hy hyr
    have hs : (((extChartAt I x₀).symm y : C) : V) = (S x₀).e y :=
      coe_extChartAt_corner_symm S x₀ hy.1 (mem_range_model_iff.1 hyr)
    have hO : (((extChartAt I x₀).symm y : C) : V) ∈ (S x).O := hs ▸ hy.2
    rw [Function.comp_apply, Function.comp_apply, extChartAt_corner_apply S x hO,
      (S x).e_g _ ⟨Subtype.coe_prop _, hO⟩, hs]
  have hmem : (S x₀).U ∩ (S x₀).e ⁻¹' (S x).O ∈ 𝓝 ((S x₀).g x) :=
    ((S x₀).contDiffOn_e.continuousOn.isOpen_inter_preimage (S x₀).isOpen_U
      (S x).isOpen_O).mem_nhds ⟨hU₀, by rw [mem_preimage, he]; exact (S x).mem_O⟩
  exact (I.uniqueDiffOn _ (mem_range_model_iff.2 hpos₀)).eq (hcomp.congr_of_eventuallyEq
    (eventually_of_mem (inter_mem_nhdsWithin _ hmem) fun y hy => heq y hy.2 hy.1)
    (heq _ (mem_of_mem_nhds hmem) (mem_range_model_iff.2 hpos₀))) hself

/-- **The form of a family of maps without zeros is smooth.** -/
theorem exists_smoothForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (idx : H ≃ Fin n) (F : H → C → Space)
    (hF : ∀ h (z : C), ∃ O : Set V, IsOpen O ∧ (z : V) ∈ O ∧ ∃ G : V → Space,
      ContDiffOn ℝ ∞ G O ∧ ∀ z' : C, (z' : V) ∈ O → F h z' = G z')
    (h0 : ∀ h z, F h z ≠ 0) (c : ℝ) :
    letI := cornerChartedSpace S
    letI := isManifold_cornerChartedSpace S
    ∃ Ω : (z : C) →
        TangentSpace (modelWithCornersEuclideanQuadrant n) z [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm (modelWithCornersEuclideanQuadrant n) Ω ∧
        ∀ (z : C) (w : Fin n → EuclideanSpace ℝ (Fin n)), Ω z w =
          c * pairForm hp hT (fun h => F h z)
            (fun h => (cornerDeriv S (F h) z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Space))
            (w ∘ idx) := by
  let := cornerChartedSpace S
  have := isManifold_cornerChartedSpace S
  set I := modelWithCornersEuclideanQuadrant n
  let Ω : (z : C) → TangentSpace I z [⋀^Fin n]→L[ℝ] ℝ := fun z =>
    show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from
      c • topForm hp hT idx (fun h => F h z) (fun h => cornerDeriv S (F h) z)
  have hΩ : ∀ (z : C) (w : Fin n → EuclideanSpace ℝ (Fin n)), Ω z w =
      c * pairForm hp hT (fun h => F h z)
        (fun h => (cornerDeriv S (F h) z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Space)) (w ∘ idx) :=
    fun z w => congrArg (c * ·) (topForm_apply hp hT idx _ _ w)
  refine ⟨Ω, fun x₀ => ?_, hΩ⟩
  intro y hy
  have hpos : ∀ i, 0 ≤ y i := mem_range_model_iff.1 (extChartAt_target_subset_range x₀ hy)
  have hyU : ∀ y' ∈ (extChartAt I x₀).target, y' ∈ (S x₀).U := by
    intro y' hy'
    rw [extChartAt_target] at hy'
    obtain ⟨h1, x, rfl⟩ := hy'
    rw [mem_preimage, I.left_inv] at h1
    exact h1
  set x := (extChartAt I x₀).symm y with hx
  have hxy : ((x : C) : V) = (S x₀).e y := coe_extChartAt_corner_symm S x₀ (hyU y hy) hpos
  choose O hO hxO G hG hFG using fun h => hF h x
  set U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ h, (S x₀).U ∩ (S x₀).e ⁻¹' O h
  have hUo : IsOpen U := isOpen_iInter_of_finite fun h =>
    (S x₀).contDiffOn_e.continuousOn.isOpen_inter_preimage (S x₀).isOpen_U (hO h)
  have hyU' : y ∈ U := mem_iInter.2 fun h =>
    ⟨hyU y hy, by rw [mem_preimage, ← hxy]; exact hxO h⟩
  have hf : ∀ h, ContDiffOn ℝ ∞ (G h ∘ (S x₀).e) U := fun h =>
    ((hG h).comp ((S x₀).contDiffOn_e.mono fun u hu => (mem_iInter.1 hu h).1))
      fun u hu => (mem_iInter.1 hu h).2
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ := fun u =>
    c • topForm hp hT idx (fun h => G h ((S x₀).e u)) (fun h => fderiv ℝ (G h ∘ (S x₀).e) u)
  have hne : ∀ h, G h ((S x₀).e y) ≠ 0 := fun h => by
    rw [← hxy, ← hFG h x (hxO h)]
    exact h0 h x
  have hfs : ContDiffAt ℝ ∞ f y := by
    suffices hs : ContDiffAt ℝ ∞ (fun u => pairForm hp hT (fun h => G h ((S x₀).e u))
        (fun h => (fderiv ℝ (G h ∘ (S x₀).e) u : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Space))
        (b ∘ idx)) y from
      (hs.smul (contDiffAt_const (c := coordinateVolume n))).const_smul c
    simp only [pairForm_apply, Convergence.solidAngleForm_apply]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun h _ => ?_)
    have hy' : ContDiffAt ℝ ∞ (fun u => G h ((S x₀).e u)) y :=
      (hf h).contDiffAt (hUo.mem_nhds hyU')
    have hd : ∀ v, ContDiffAt ℝ ∞ (fun u => fderiv ℝ (G h ∘ (S x₀).e) u v) y := fun v =>
      (ContDiffAt.fderiv_right hy' (by simp)).clm_apply contDiffAt_const
    refine (ContDiffAt.inv (contDiffAt_const.mul ((hy'.norm ℝ (hne h)).pow 3)) ?_).mul ?_
    · exact mul_ne_zero (by positivity) (pow_ne_zero _ (norm_ne_zero_iff.2 (hne h)))
    · refine (spaceVolume.toContinuousMultilinearMap.contDiff.contDiffAt).comp y
        (contDiffAt_pi.2 fun i => ?_)
      fin_cases i
      · simpa using hy'
      · simpa using hd _
      · simpa using hd _
  have heq : ∀ u ∈ (extChartAt I x₀).target ∩ U, formInChartB I x₀ Ω u = f u := by
    intro u ⟨hu, huU⟩
    have hpu := mem_range_model_iff.1 (extChartAt_target_subset_range x₀ hu)
    set z := (extChartAt I x₀).symm u with hz
    have hzu : ((z : C) : V) = (S x₀).e u := coe_extChartAt_corner_symm S x₀ (hyU u hu) hpu
    have hzO : (z : V) ∈ (S x₀).O := hzu.symm ▸ ((S x₀).e_mem u (hyU u hu) hpu).1.2
    have hgz : (S x₀).g z = u := by rw [hzu]; exact ((S x₀).e_mem u (hyU u hu) hpu).2
    ext v
    change Ω z (fun i => tangentCoordChange I x₀ z z (v i)) = _
    simp only [f, hΩ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, topForm_apply,
      pairForm_apply]
    refine congrArg (c * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
      (Finset.prod_congr rfl fun h _ => ?_))
    have hzh : (z : V) ∈ O h := hzu.symm ▸ (mem_iInter.1 huU h).2
    have hval : F h z = G h ((S x₀).e u) := by rw [hFG h z hzh, hzu]
    have hchain : fderiv ℝ (G h ∘ (S x₀).e) u =
        (fderiv ℝ (G h) z).comp (fderiv ℝ (S x₀).e u) := by
      rw [fderiv_comp u ?_ ?_, hzu]
      · rw [← hzu]
        exact ((hG h).contDiffAt ((hO h).mem_nhds hzh)).differentiableAt (by simp)
      · exact ((S x₀).contDiffOn_e.contDiffAt
          ((S x₀).isOpen_U.mem_nhds (hyU u hu))).differentiableAt (by simp)
    have happ : ∀ w, cornerDeriv S (F h) z (tangentCoordChange I x₀ z z w) =
        fderiv ℝ (G h ∘ (S x₀).e) u w := fun w => by
      have h1 : cornerDeriv S (F h) z =
          (fderiv ℝ (G h) z).comp (fderiv ℝ (S z).e ((S z).g z)) :=
        mfderiv_corner_eq S z (hO h) hzh (hG h) (hFG h)
      have h2 := DFunLike.congr_fun (fderiv_comp_tangentCoordChange S x₀ z hzO) w
      rw [hgz] at h2
      rw [h1, hchain]
      exact congrArg (fderiv ℝ (G h) z) h2
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, happ, hval]
  exact hfs.contDiffWithinAt.congr_of_eventuallyEq
    (eventually_of_mem (inter_mem_nhdsWithin _ (hUo.mem_nhds hyU')) heq) (heq y ⟨hy, hyU'⟩)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A map into the manifold which is differentiable into the space is differentiable. -/
theorem mdifferentiableAt_corner_of_val {f : X → C} {Φ : X → V} {c : X}
    (h : ∀ᶠ u in 𝓝 c, (f u : V) = Φ u) (hΦ : DifferentiableAt ℝ Φ c) :
    letI := cornerChartedSpace S
    MDifferentiableAt 𝓘(ℝ, X) (modelWithCornersEuclideanQuadrant n) f c := by
  let := cornerChartedSpace S
  have hcont : ContinuousAt f c :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (hΦ.continuousAt.congr_of_eventuallyEq h)
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  have hO : ∀ᶠ u in 𝓝 c, (f u : V) ∈ (S (f c)).O :=
    (continuous_subtype_val.continuousAt.comp hcont).preimage_mem_nhds
      ((S (f c)).isOpen_O.mem_nhds (S (f c)).mem_O)
  have hd : DifferentiableAt ℝ ((S (f c)).g ∘ Φ) c := by
    refine DifferentiableAt.comp c ?_ hΦ
    rw [← h.self_of_nhds]
    exact ((S (f c)).contDiffOn_g.contDiffAt
      ((S (f c)).isOpen_O.mem_nhds (S (f c)).mem_O)).differentiableAt (by simp)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
    differentiableWithinAt_univ]
  refine hd.congr_of_eventuallyEq ((h.and hO).mono fun u hu => ?_)
  simp only [Function.comp_apply]
  rw [extChartAt_corner_apply S (f c) hu.2, hu.1]

/-- The derivative of a composite into space. -/
theorem cornerDeriv_mfderiv {F : C → W}
    (hF : letI := cornerChartedSpace S
      ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, W) ∞ F)
    {f : X → C} {Φ : X → V} {P : X → W} {c : X} (h : ∀ᶠ u in 𝓝 c, (f u : V) = Φ u)
    (hΦ : DifferentiableAt ℝ Φ c) (hP : ∀ᶠ u in 𝓝 c, F (f u) = P u) (v : X) :
    letI := cornerChartedSpace S
    cornerDeriv S F (f c) (mfderiv 𝓘(ℝ, X) (modelWithCornersEuclideanQuadrant n) f c v) =
      fderiv ℝ P c v := by
  let := cornerChartedSpace S
  have hcomp := mfderiv_comp c ((hF (f c)).mdifferentiableAt (by simp))
    (mdifferentiableAt_corner_of_val S h hΦ)
  have heq := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, X)) (I' := 𝓘(ℝ, W))
    (show F ∘ f =ᶠ[𝓝 c] P from hP)
  have h1 := DFunLike.congr_fun (hcomp.symm.trans (heq.trans mfderiv_eq_fderiv)) v
  exact h1

end Jacobi.Compactification
