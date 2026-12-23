/-
The sheet map of a vertical sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SutureWinding
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension

/-!
# The sheet map of a vertical sheet

A smooth function to the circle on `R₊` that is regular at its value one gives a sheet map of the
product that is constant along the fibres.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isSheet_vertical`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open Manifold (halfLineMk mfderiv_comp_eq_zero_iff)
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {O : Set M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}
  {g : X → ℂ}

/-- Beyond the collapsed interval the motion of the line is strictly increasing. -/
private theorem deriv_flattenPos_pos {t : ℝ} (ht : 3 < t) : 0 < deriv flattenPos t := by
  have h1 : flattenPos =ᶠ[𝓝 t] fun s => s * Real.smoothTransition ((s - 3) / 3) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [flattenPos, Real.smoothTransition.zero_of_nonpos (x := (-s - 3) / 3) (by linarith),
      add_zero]
  have h2 : HasDerivAt (fun s : ℝ => (s - 3) / 3) (1 / 3) t :=
    ((hasDerivAt_id' t).sub_const 3).div_const 3
  have h3 := (hasDerivAt_id' t).mul (((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) ((t - 3) / 3)).hasDerivAt.comp t h2)
  rw [h1.deriv_eq, show (fun s => s * Real.smoothTransition ((s - 3) / 3)) = (fun s => s) *
    Real.smoothTransition ∘ (fun s => (s - 3) / 3) from rfl, h3.deriv]
  have h4 : 0 ≤ deriv Real.smoothTransition ((t - 3) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h5 : 0 < Real.smoothTransition ((t - 3) / 3) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have : 0 < t := by linarith
  simp only [Function.comp, one_mul]
  positivity

/-- Near a point off the bands the boundary does not move. -/
private theorem flatten_eventuallyEq {y : (𝓡∂ 3).boundary M}
    (hy : ¬ ∃ i, y ∈ range (γ.collarToBoundary i)) : flatten γ =ᶠ[𝓝 y] id := by
  have hmem : y ∈ (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-6) 6))ᶜ := fun h => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    exact hy ⟨i, p, hp⟩
  filter_upwards [(γ.isClosed_collarPart 6).isOpen_compl.mem_nhds hmem] with u hu
  refine γ.collarLift_eq_self fun i z t h => flattenPos_of_ge (not_lt.1 fun ht => hu ?_)
  exact mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, (abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩, h⟩

/-- The motion of the boundary is smooth. -/
theorem contMDiff_flatten : ContMDiff (𝓡 2) (𝓡 2) ∞ (flatten γ) := fun y => by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    refine (γ.isLocalDiffeomorph_collarToBoundary i (z, t)).contMDiffAt_comp_iff.1 ?_
    exact (((γ.contMDiff_collarToBoundary i).comp (contMDiff_fst.prodMk
      (contDiff_flattenPos.contMDiff.comp contMDiff_snd))) (z, t)).congr_of_eventuallyEq
        (.of_forall fun p => γ.collarLift_apply _ i p.1 p.2)
  · exact contMDiffAt_id.congr_of_eventuallyEq (flatten_eventuallyEq hy)

/-- The boundary is immersed in a copy. -/
private theorem injective_mfderiv_boundary (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (y : (𝓡∂ 3).boundary M) :
    Injective (mfderiv (𝓡 2) (𝓡 3) (fun u : (𝓡∂ 3).boundary M => e u) y) := by
  have h1 : HasMFDerivAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
      (fun u : (𝓡∂ 3).boundary M => (halfLineMk 0, u)) y
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (hasMFDerivAt_const _ y).prodMk (hasMFDerivAt_id y)
  have h2 := hE.isLocalDiffeomorph (halfLineMk 0, y)
  have h3 := ((hc.contMDiff (c (halfLineMk 0, y))).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1)
  rw [show (fun u : (𝓡∂ 3).boundary M => e u) = e ∘ c ∘ fun u => (halfLineMk 0, u) from
    funext fun u => congrArg e (hE.collar_zero u).symm, h3.mfderiv]
  exact (hc.injective_mfderiv _).comp ((h2.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    fun a b h => congrArg Prod.snd h)

/-- A function with zero differential, with zero as another coordinate. -/
private theorem hasMFDerivAt_zero_prodMk {F H Y V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace Y]
    [ChartedSpace H Y] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {y : Y}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f y) (h : mfderiv I 𝓘(ℝ, V) f y = 0) :
    HasMFDerivAt I 𝓘(ℝ, ℝ × V) (fun u => ((0 : ℝ), f u)) y 0 := by
  have h1 := hf.hasMFDerivAt
  rw [h] at h1
  exact ((ContinuousLinearMap.inr ℝ ℝ V).hasMFDerivAt.comp y h1).congr_mfderiv
    (ContinuousLinearMap.comp_zero _)

omit [IsManifold (𝓡 3) ∞ X] in
/-- A function that is regular along a map on which others are constant is transversal to them. -/
private theorem surjective_prodMk_of_comp {F H Y U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace Y]
    [ChartedSpace H Y] [NormedAddCommGroup U] [NormedSpace ℝ U] {k : Y → X} {y : Y} {G : X → U}
    {a : X → ℝ} (hk : MDifferentiableAt I (𝓡 3) k y) (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, U) G (k y))
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a (k y))
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, U) G (k y))) {u : U} (hu : ∀ v, G (k v) = u)
    (h : mfderiv I 𝓘(ℝ, ℝ) (fun v => a (k v)) y ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, U × ℝ) (fun x => (G x, a x)) (k y)) := by
  obtain ⟨w, hw⟩ : ∃ w, mfderiv I 𝓘(ℝ, ℝ) (fun v => a (k v)) y w ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] U := mfderiv (𝓡 3) 𝓘(ℝ, U) G (k y)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a (k y)
  let v : EuclideanSpace ℝ (Fin 3) := mfderiv I (𝓡 3) k y w
  have hv : A v = 0 := by
    have h1 := (hG.hasMFDerivAt.comp y hk.hasMFDerivAt).mfderiv
    rw [show G ∘ k = fun _ => u from funext hu] at h1
    exact DFunLike.congr_fun (h1.symm.trans (hasMFDerivAt_const u y).mfderiv) w
  have hB : B v ≠ 0 := fun h1 => hw ((DFunLike.congr_fun
    (ha.hasMFDerivAt.comp y hk.hasMFDerivAt).mfderiv w).trans h1)
  have hAB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, U × ℝ) (fun x => (G x, a x)) (k y) (A.prod B) :=
    ⟨hG.hasMFDerivAt.1.prodMk ha.hasMFDerivAt.1, hG.hasMFDerivAt.2.prodMk ha.hasMFDerivAt.2⟩
  rw [hAB.mfderiv]
  rintro ⟨p, q⟩
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), A x = p := hs p
  refine ⟨x + ((q - B x) / B v) • v, Prod.ext ?_ ?_⟩
  · show A (x + ((q - B x) / B v) • v) = p
    rw [map_add, map_smul, hv, smul_zero, add_zero, hx]
  · show B (x + ((q - B x) / B v) • v) = q
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hB, add_sub_cancel]

/-- Where the function is transversal to the edge, it is regular along the edge. -/
private theorem mfderiv_boundary_ne_zero (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) {y : (𝓡∂ 3).boundary M}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (P.height x, (g x).im)) (e y))) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u : (𝓡∂ 3).boundary M => (g (e u)).im) y ≠ 0 := fun h0 => by
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : (𝓡∂ 3).boundary M => e u :=
    hc.contMDiff.comp contMDiff_boundary_subtypeVal
  have hgi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (g x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hg
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (P.height x, (g x).im)) (e y)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun u : (𝓡∂ 3).boundary M => e u) y
  have hD : Injective D := injective_mfderiv_boundary hc hE y
  have hLD : L.comp D = 0 := by
    have h1 := mfderiv_comp y
      (((P.isCompactSide.contMDiff.prodMk_space hgi) (e y)).mdifferentiableAt (by simp))
      ((hj y).mdifferentiableAt (by simp))
    have h2 := hasMFDerivAt_zero_prodMk ((hgi.comp hj) y |>.mdifferentiableAt (by simp)) h0
    rw [show (fun x => (P.height x, (g x).im)) ∘ (fun u : (𝓡∂ 3).boundary M => e u) =
      fun u : (𝓡∂ 3).boundary M => ((0 : ℝ), (g (e u)).im) from funext fun u => Prod.ext
        (hc.image_boundary.subset (mem_image_of_mem e u.2)) rfl] at h1
    exact h1.symm.trans h2.mfderiv
  have h1 : LinearMap.range D.toLinearMap ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hLD v
  have h2 := Submodule.finrank_mono h1
  have h3 := L.toLinearMap.finrank_range_add_finrank_ker
  rw [show L.toLinearMap.range = ⊤ from LinearMap.range_eq_top.2 h, finrank_top] at h3
  rw [LinearMap.finrank_range_of_inj hD] at h2
  simp only [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self] at h2 h3
  omega

/-- Where the function is transversal to the sutures, it is regular along them. -/
private theorem mfderiv_suture_ne_zero (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) {i : Fin γ.numAnnuli}
    {z : Circle} (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun x => (P.height x, P.sign x, (g x).im)) (e (γ.collarToBoundary i (z, 0))))) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun w : Circle => (g (e (γ.collarToBoundary i (w, 0)))).im) z ≠ 0 :=
  fun h0 => by
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : (𝓡∂ 3).boundary M => e u :=
    hc.contMDiff.comp contMDiff_boundary_subtypeVal
  have hgi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (g x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hg
  have hk : ContMDiff (𝓡 1) (𝓡 3) ∞ fun w : Circle => e (γ.collarToBoundary i (w, 0)) :=
    hj.comp ((γ.contMDiff_collarToBoundary i).comp (contMDiff_id.prodMk contMDiff_const))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun x => (P.height x, P.sign x, (g x).im)) (e (γ.collarToBoundary i (z, 0)))
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 1) (𝓡 3) (fun w : Circle => e (γ.collarToBoundary i (w, 0))) z
  have hD : Injective D := by
    have h1 := ((hj (γ.collarToBoundary i (z, 0))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (((γ.isLocalDiffeomorph_collarToBoundary i (z, 0)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z ((hasMFDerivAt_id z).prodMk
          (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) z)))
    have h2 := (injective_mfderiv_boundary hc hE (γ.collarToBoundary i (z, 0))).comp
      ((((γ.isLocalDiffeomorph_collarToBoundary i (z, 0)).mfderivToContinuousLinearEquiv
        (by simp)).injective).comp fun (a b : EuclideanSpace ℝ (Fin 1))
          (h : (a, (0 : ℝ)) = (b, 0)) => congrArg Prod.fst h)
    have h3 : D = _ := h1.mfderiv
    rw [h3]
    exact h2
  have hL : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).2 h
  obtain ⟨δ, -, hA, -⟩ := hc.exists_width
  have hLD : L.comp D = 0 := by
    have h1 := mfderiv_comp z (((P.isCompactSide.contMDiff.prodMk_space
      (P.contMDiff_sign.prodMk_space hgi)) (e (γ.collarToBoundary i (z, 0)))).mdifferentiableAt
        (by simp)) ((hk z).mdifferentiableAt (by simp))
    have h2 := hasMFDerivAt_zero_prodMk ((hgi.comp hk) z |>.mdifferentiableAt (by simp)) h0
    have h3 := hasMFDerivAt_zero_prodMk h2.mdifferentiableAt h2.mfderiv
    rw [show (fun x => (P.height x, P.sign x, (g x).im)) ∘
      (fun w : Circle => e (γ.collarToBoundary i (w, 0))) =
      fun w => ((0 : ℝ), (0 : ℝ), (g (e (γ.collarToBoundary i (w, 0)))).im) from
        funext fun w => Prod.ext (hc.image_boundary.subset (mem_image_of_mem e (Subtype.prop _)))
          (Prod.ext ((hA i w 0 (by norm_num)).trans (mul_zero δ)) rfl)] at h1
    exact h1.symm.trans h3.mfderiv
  have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := hD (hL (by
    rw [map_zero, map_zero]
    exact DFunLike.congr_fun hLD _))
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h1

/-- The function with the bands collapsed is regular at its value one on `R₊`. -/
private theorem mfderiv_comp_flatten_ne_zero (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hgt : ∀ x ∈ P.rPlus, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (g y).im)) x))
    (hgs : ∀ x ∈ P.sutures, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (g y).im)) x))
    {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus) (h1 : g (e (flatten γ y)) = 1) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u => (g (e (flatten γ u))).im) y ≠ 0 := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun u : (𝓡∂ 3).boundary M => (g (e u)).im :=
    Complex.imCLM.contDiff.contMDiff.comp
      (hg.comp (hc.contMDiff.comp contMDiff_boundary_subtypeVal))
  have hfl := hf.comp (contMDiff_flatten (γ := γ))
  have hedge : ∀ u : (𝓡∂ 3).boundary M, P.height (e u) = 0 := fun u =>
    hc.image_boundary.subset (mem_image_of_mem e u.2)
  obtain ⟨δ, ⟨hδ, -⟩, hA, hP, -⟩ := hc.exists_width
  by_cases hy' : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy'
    have hci := γ.isLocalDiffeomorph_collarToBoundary i
    have ht := (γ.collarToBoundary_mem_rPlus_iff i z t).1 hy
    rw [flatten, γ.collarLift_apply] at h1
    rcases le_or_gt t 3 with h3 | h3
    · rw [flattenPos_of_le (abs_le.2 ⟨by linarith, h3⟩)] at h1
      refine fun h0 => mfderiv_suture_ne_zero hc hE hg
        (hgs _ ⟨hedge _, (hA i z 0 (by norm_num)).trans (mul_zero δ)⟩ h1) ?_
      have h2 := ((hfl (γ.collarToBoundary i (z, t))).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((fun u : (𝓡∂ 3).boundary M => (g (e u)).im) ∘ flatten γ)
        (γ.collarToBoundary i (z, t)) = 0 from h0] at h2
      have h4 := h2.comp z (((γ.contMDiff_collarToBoundary i).comp (contMDiff_id.prodMk
        (contMDiff_const (c := t))) z).mdifferentiableAt (by simp)).hasMFDerivAt
      exact (h4.congr_of_eventuallyEq (.of_forall fun w => by
        show _ = (g (e (flatten γ (γ.collarToBoundary i (w, t))))).im
        rw [flatten, γ.collarLift_apply, flattenPos_of_le (abs_le.2 ⟨by linarith, h3⟩)])
          ).mfderiv.trans (ContinuousLinearMap.zero_comp _)
    · have h2 := (mfderiv_comp_eq_zero_iff ((hci (z, t)).mdifferentiableAt (by simp))
        ((hci (z, t)).mfderivToContinuousLinearEquiv (by simp)).surjective
        ((hfl _).mdifferentiableAt (by simp))
        (f' := fun p => (g (e (γ.collarToBoundary i (p.1, flattenPos p.2)))).im)
        (.of_forall fun p => by
          show (g (e (flatten γ (γ.collarToBoundary i p)))).im = _
          rw [flatten, γ.collarLift_apply]))
      have hpd : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
          (fun p : Circle × ℝ => (p.1, flattenPos p.2)) (z, t)
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).prod
            ((ContinuousLinearMap.toSpanSingleton ℝ (deriv flattenPos t)).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ))) :=
        (hasMFDerivAt_fst (z, t)).prodMk (HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ)) (z, t)
          (hasMFDerivAt_iff_hasFDerivAt.2 ((contDiff_flattenPos.differentiable (by simp)
            t).hasDerivAt.hasFDerivAt)) (hasMFDerivAt_snd (z, t)))
      have hcd := (hci (z, flattenPos t)).mdifferentiableAt (by simp)
      have h4 := (mfderiv_comp_eq_zero_iff (x := (z, t))
        (Φ := fun p : Circle × ℝ => γ.collarToBoundary i (p.1, flattenPos p.2))
        (MDifferentiableAt.comp (z, t) hcd hpd.mdifferentiableAt) (by
          have h5 := (hcd.hasMFDerivAt.comp (z, t) hpd).mfderiv
          have h6 : Surjective fun q : EuclideanSpace ℝ (Fin 1) × ℝ =>
              (q.1, q.2 * deriv flattenPos t) := fun q =>
            ⟨(q.1, q.2 / deriv flattenPos t), by
              simp [div_mul_cancel₀ _ (deriv_flattenPos_pos h3).ne']⟩
          intro v
          obtain ⟨q, hq⟩ := (((hci (z, flattenPos t)).mfderivToContinuousLinearEquiv
            (by simp)).surjective.comp h6) v
          exact ⟨q, (DFunLike.congr_fun h5 q).trans hq⟩)
        (f := fun u : (𝓡∂ 3).boundary M => (g (e u)).im)
        ((hf _).mdifferentiableAt (by simp))
        (f' := fun p => (g (e (γ.collarToBoundary i (p.1, flattenPos p.2)))).im)
        (.of_forall fun p => rfl))
      refine h2.not.1 (h4.not.2 (mfderiv_boundary_ne_zero hc hE hg (hgt _ ⟨hedge _, ?_⟩ h1)))
      refine (sign_collar_nonneg_iff hc i z _).2 ?_
      rw [show (0 : ℝ) = flattenPos 0 from (flattenPos_of_le (by norm_num)).symm]
      exact monotone_flattenPos (by linarith)
  · have h2 := flatten_eventuallyEq hy'
    rw [h2.eq_of_nhds] at h1
    have h3 : (fun u => (g (e (flatten γ u))).im) =ᶠ[𝓝 y] fun u => (g (e u)).im :=
      h2.mono fun u hu => by simp only [hu, id]
    rw [h3.mfderiv_eq]
    exact mfderiv_boundary_ne_zero hc hE hg (hgt _ ⟨hedge _, hδ.le.trans (hP _ hy)⟩ h1)

/-- The motion of the boundary keeps the positive side. -/
private theorem mem_rPlus_flatten (hc : γ.IsSideCopy o₀ P.height P.sign e)
    {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus) : e (flatten γ y) ∈ P.rPlus := by
  refine ⟨hc.image_boundary.subset (mem_image_of_mem e (flatten γ y).2), ?_⟩
  by_cases hy' : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy'
    have ht := (γ.collarToBoundary_mem_rPlus_iff i z t).1 hy
    rw [flatten, γ.collarLift_apply]
    refine (sign_collar_nonneg_iff hc i z _).2 ?_
    rw [show (0 : ℝ) = flattenPos 0 from (flattenPos_of_le (by norm_num)).symm]
    exact monotone_flattenPos (by linarith)
  · obtain ⟨δ, ⟨hδ, -⟩, -, hP, -⟩ := hc.exists_width
    rw [(flatten_eventuallyEq hy').eq_of_nhds]
    exact hδ.le.trans (hP _ hy)

/-- Every suture point lies on the middle circle of a band. -/
private theorem exists_suture (hc : γ.IsSideCopy o₀ P.height P.sign e) {x : X}
    (hx : x ∈ P.sutures) : ∃ i z, e (γ.collarToBoundary i (z, 0)) = x := by
  obtain ⟨δ, hδ, hA, -⟩ := hc.exists_width
  obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx.1
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 (hc.mem_annuli_of_sign_eq_zero hq hx.2)
  obtain rfl : t = 0 := (mul_eq_zero.1 ((hA i z t ht).symm.trans hx.2)).resolve_left hδ.1.ne'
  exact ⟨i, z, rfl⟩

variable [T2Space X] [SigmaCompactSpace X]

/-- A function of the boundary that rests across the bands gives one of the ambient manifold that is
constant along the fibres. -/
private theorem exists_extension (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) {G : (𝓡∂ 3).boundary M → ℂ} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ G)
    (hGt : ∀ i z t, |t| < 5 / 2 →
      G (γ.collarToBoundary i (z, t)) = G (γ.collarToBoundary i (z, 0))) :
    ∃ α : X → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α ∧ ∀ q, α (e q) = G (γ.rPlusToBoundary (E q).1) := by
  have h := hE.contMDiff_comp_proj hc.tori_eq hG hGt
  have key : ∀ A : ℂ →L[ℝ] ℝ, ∃ U : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U ∧
      ∀ q, U (e q) = A (G (γ.rPlusToBoundary (E q).1)) := fun A =>
    FurtherProofs.PropertyP.exists_contMDiff_apply_eq (E := EuclideanSpace ℝ (Fin 3)) (by simp)
      hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv (A.contDiff.contMDiff.comp h)
  obtain ⟨U, hU, hUe⟩ := key Complex.reCLM
  obtain ⟨V, hV, hVe⟩ := key Complex.imCLM
  exact ⟨fun x => ⟨U x, V x⟩, Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (hU.prodMk_space hV), fun q => Complex.ext (hUe q) (hVe q)⟩

omit [T2Space X] [SigmaCompactSpace X] [IsManifold (𝓡 3) ∞ X] in
/-- The direction is smooth off zero. -/
private theorem contMDiffAt_circleExp_arg {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun v => Circle.exp v.arg) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun v => (v / w).arg) w := by
    refine ContDiffAt.contMDiffAt ?_
    have h2 : ContDiffAt ℝ ∞ Complex.log (w / w) := (Complex.contDiffAt_log (by
      rw [div_self hw]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
    exact (Complex.imCLM.contDiff.contDiffAt.comp w (ContDiffAt.comp w (f := fun v => v / w) h2
      (contDiffAt_id.div_const w))).congr_of_eventuallyEq (.of_forall fun v =>
        (Complex.log_im _).symm)
  refine ((contMDiff_mul_right (I := 𝓡 1) (a := Circle.exp w.arg)).contMDiffAt.comp w
    (contMDiff_circleExp.contMDiffAt.comp w h1)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  show Circle.exp v.arg = Circle.exp (v / w).arg * Circle.exp w.arg
  rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe,
    ← Real.Angle.toCircle_add, ← Complex.arg_mul_coe_angle (div_ne_zero hv hw) hw,
    div_mul_cancel₀ v hw]

/-- A map that rests across the annuli is straight. -/
private theorem exists_isStraight_of_band (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) {α : X → ℂ} (hα : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1,
      α (e (γ.collarToBoundary i (z, t))) = α (e (γ.collarToBoundary i (z, 0)))) :
    ∃ δ, P.IsStraight α δ := by
  -- the circles of the sutures in the plane
  let f : Fin γ.numAnnuli → Circle × ℝ → ℂ := fun i p =>
    Real.smoothTransition (4 - p.2 ^ 2 / 4) • (3 * (i : ℂ) + p.1)
  let G : (𝓡∂ 3).boundary M → ℂ := fun y => ∑ i, extend (γ.collarToBoundary i) (f i) 0 y
  have hGe : ∀ i z t, |t| ≤ 3 → G (γ.collarToBoundary i (z, t)) = 3 * (i : ℂ) + z := by
    intro i z t ht
    refine (Finset.sum_eq_single (f := fun j => extend (γ.collarToBoundary j) (f j) 0
      (γ.collarToBoundary i (z, t))) i (fun j _ hj => extend_apply' _ _ _ fun ⟨p, hp⟩ =>
        hj (γ.eq_of_collarToBoundary_eq hp).1) fun h => absurd (Finset.mem_univ i) h).trans ?_
    rw [(γ.injective_collarToBoundary i).extend_apply]
    show Real.smoothTransition (4 - t ^ 2 / 4) • (3 * (i : ℂ) + z) = _
    rw [Real.smoothTransition.one_of_one_le (by
      nlinarith [sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2]), one_smul]
  have hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ G := by
    refine contMDiff_finsetSum fun i _ => Manifold.contMDiff_extend_zero
      (γ.isLocalDiffeomorph_collarToBoundary i) (γ.injective_collarToBoundary i) ?_
      (isCompact_univ.prod (isCompact_Icc (a := (-4 : ℝ)) (b := 4))) fun p hp => ?_
    · have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
      exact ContMDiff.smul (Real.smoothTransition.contDiff.contMDiff.comp ((contDiff_const.sub
        ((contDiff_id.pow 2).div_const 4)).contMDiff.comp contMDiff_snd))
        (contMDiff_const.add (contMDiff_coe_sphere.comp contMDiff_fst))
    · have h : 4 < |p.2| := not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩
      show Real.smoothTransition (4 - p.2 ^ 2 / 4) • _ = _
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs p.2]), zero_smul]
  obtain ⟨W, hW, hWe⟩ := exists_extension hc hE hG fun i z t ht => by
    rw [hGe i z t (by linarith), hGe i z 0 (by norm_num)]
  have hWb : ∀ i z, W (e (γ.collarToBoundary i (z, 0))) = 3 * (i : ℂ) + z := fun i z => by
    rw [hWe, hE.proj_boundary, γ.cornerProj_band 0 i z (by norm_num), cornerPos_zero, hGe]
    norm_num
  obtain ⟨δ, hδ, hA, hP, hm⟩ := hc.exists_width
  let U : Fin γ.numAnnuli → Set X := fun i => {x | ‖W x - 3 * (i : ℂ)‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)}
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_Ioo.preimage (hW.continuous.sub continuous_const).norm
  have hUU : ∀ {i j x}, x ∈ U i → x ∈ U j → i = j := fun {i j x} hi hj => by
    have h1 : ‖(3 : ℂ) * ((i : ℤ) - (j : ℤ) : ℤ)‖ < 3 := by
      have := norm_sub_le (W x - 3 * (j : ℂ)) (W x - 3 * (i : ℂ))
      rw [show (3 : ℂ) * ((i : ℤ) - (j : ℤ) : ℤ) = W x - 3 * (j : ℂ) - (W x - 3 * (i : ℂ)) by
        push_cast; ring]
      linarith [hi.2, hj.2]
    rw [norm_mul, Complex.norm_intCast, Complex.norm_ofNat] at h1
    have h2 : |((i : ℤ) - (j : ℤ) : ℤ)| < 1 := by
      exact_mod_cast (show |(((i : ℤ) - (j : ℤ) : ℤ) : ℝ)| < 1 by linarith)
    have h3 := Int.abs_lt_one_iff.1 h2
    exact Fin.ext (by omega)
  let κ : Fin γ.numAnnuli → X × ℝ → X := fun i p =>
    e (γ.collarToBoundary i (Circle.exp (W p.1 - 3 * (i : ℂ)).arg, p.2 / δ))
  classical
  let k : X × ℝ → X := fun p => if h : ∃ i, p.1 ∈ U i then κ h.choose p else p.1
  have hk : ∀ {i p}, p.1 ∈ U i → k p = κ i p := fun {i p} hp => by
    have h : ∃ i, p.1 ∈ U i := ⟨i, hp⟩
    rw [show k p = κ h.choose p from dif_pos h, hUU h.choose_spec hp]
  have hke : ∀ i z t, e (γ.collarToBoundary i (z, 0)) ∈ U i ∧
      k (e (γ.collarToBoundary i (z, 0)), t) = e (γ.collarToBoundary i (z, t / δ)) := by
    intro i z t
    have h1 : e (γ.collarToBoundary i (z, 0)) ∈ U i := by
      show ‖W (e (γ.collarToBoundary i (z, 0))) - 3 * (i : ℂ)‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      rw [hWb, add_sub_cancel_left, Circle.norm_coe]
      norm_num
    refine ⟨h1, ?_⟩
    rw [hk h1]
    show e (γ.collarToBoundary i (Circle.exp (W (e (γ.collarToBoundary i (z, 0))) -
      3 * (i : ℂ)).arg, t / δ)) = _
    rw [hWb, add_sub_cancel_left, Circle.exp_arg]
  have hsign : ∀ i z, ∀ t ∈ Icc (-(δ / 2)) (δ / 2), t / δ ∈ Icc (-1 : ℝ) 1 ∧
      P.sign (e (γ.collarToBoundary i (z, t / δ))) = t := fun i z t ht => by
    have h1 : t / δ ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hδ.1, div_le_iff₀ hδ.1]
      constructor <;> linarith [ht.1, ht.2, hδ.1]
    exact ⟨h1, (hA i z _ h1).trans (mul_div_cancel₀ t hδ.1.ne')⟩
  refine ⟨δ / 2, by linarith [hδ.1], by linarith [hδ.2], ⋃ i, U i, k, isOpen_iUnion hU, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, z, rfl⟩ := exists_suture hc hx
    exact mem_iUnion.2 ⟨i, (hke i z 0).1⟩
  · rintro ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hne : W x - 3 * (i : ℂ) ≠ 0 := fun h => by
      have h1 := hi.1
      rw [h, norm_zero] at h1
      norm_num at h1
    have h1 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
        (fun p : X × ℝ => Circle.exp (W p.1 - 3 * (i : ℂ)).arg) (x, t) :=
      ContMDiffAt.comp (x, t) (f := fun p : X × ℝ => W p.1 - 3 * (i : ℂ))
        (contMDiffAt_circleExp_arg hne) ((hW.comp contMDiff_fst).sub contMDiff_const _)
    have h2 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (κ i) (x, t) :=
      ContMDiffAt.comp (x, t) (g := fun p => e (γ.collarToBoundary i p)) ((hc.contMDiff.comp
        (contMDiff_boundary_subtypeVal.comp (γ.contMDiff_collarToBoundary i))) _)
        (h1.prodMk ((contDiff_id.div_const δ).contMDiff.comp contMDiff_snd _))
    exact (h2.congr_of_eventuallyEq (mem_of_superset
      (((hU i).preimage continuous_fst).mem_nhds hi) fun p hp => hk hp)).contMDiffWithinAt
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, z, rfl⟩ := exists_suture hc hx
    rw [(hke i z t).2]
    exact ⟨hc.image_boundary.subset (mem_image_of_mem e (Subtype.prop _)),
      (congrArg abs (hsign i z t ht).2).trans_le (abs_le.2 ht)⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ h
    obtain ⟨i, z, rfl⟩ := exists_suture hc hx
    obtain ⟨i', z', rfl⟩ := exists_suture hc hx'
    rw [(hke i z t).2, (hke i' z' t').2] at h
    obtain ⟨rfl, h1⟩ := γ.eq_of_collarToBoundary_eq (Subtype.ext (hc.isEmbedding.injective h))
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h1
    rw [(div_left_inj' hδ.1.ne').1 h2]
  · rintro x ⟨hx, hs⟩
    obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx
    have hs' := abs_le.1 hs
    rcases γ.boundary_eq.subset hq with ((h1 | h1) | h1) | h1
    · linarith [hP _ h1, hδ.1]
    · linarith [hm _ h1, hδ.1]
    · exact absurd h1 (hc.tori_eq ▸ notMem_empty _)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h1
      rw [hA i z t (Ioo_subset_Icc_self ht)] at hs'
      refine ⟨(e (γ.collarToBoundary i (z, 0)), δ * t), ⟨⟨hc.image_boundary.subset
        (mem_image_of_mem e (Subtype.prop _)), (hA i z 0 (by norm_num)).trans (mul_zero δ)⟩,
          hs'⟩, ?_⟩
      rw [(hke i z _).2, mul_div_cancel_left₀ t hδ.1.ne']
      rfl
  · intro x hx t ht
    obtain ⟨i, z, rfl⟩ := exists_suture hc hx
    rw [(hke i z t).2]
    exact ⟨(hsign i z t ht).2, hα i z _ (hsign i z t ht).1⟩

/-- **The vertical sheet map.**  A function that is transversal at its value one on `R₊` gives a
straight sheet map with the same values on the sutures that is constant along the fibres of a
product. -/
theorem exists_isSheet_vertical (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hf : P.filled = ∅) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ x ∈ P.rPlus, ‖g x‖ = 1)
    (hgt : ∀ x ∈ P.rPlus, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (g y).im)) x))
    (hgs : ∀ x ∈ P.sutures, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (g y).im)) x)) :
    ∃ (α : X → ℂ) (δ : ℝ), P.IsSheet α ∧ P.IsStraight α δ ∧ EqOn α g P.sutures ∧
      ∀ q, α (e q) = g (e (vertical γ E q)) := by
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : (𝓡∂ 3).boundary M => e u :=
    hc.contMDiff.comp contMDiff_boundary_subtypeVal
  have hGs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun u => g (e (flatten γ u)) :=
    hg.comp (hj.comp contMDiff_flatten)
  have hGt : ∀ i z t, |t| < 5 / 2 → g (e (flatten γ (γ.collarToBoundary i (z, t)))) =
      g (e (flatten γ (γ.collarToBoundary i (z, 0)))) := fun i z t ht => by
    rw [flatten, γ.collarLift_apply, γ.collarLift_apply, flattenPos_of_le (by linarith),
      flattenPos_of_le (by norm_num)]
  obtain ⟨α, hα, hαe⟩ := exists_extension hc hE hGs hGt
  have hband : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, α (e (γ.collarToBoundary i (z, t))) =
      g (e (γ.collarToBoundary i (z, 0))) := fun i z t ht => by
    have ht' := abs_le.2 ht
    rw [hαe, hE.proj_boundary, γ.cornerProj_band 0 i z (ht'.trans_lt (by norm_num)), flatten,
      γ.collarLift_apply, cornerPos_zero, max_eq_right ht', flattenPos_of_le (by norm_num)]
  have hαi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (α x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hα
  have hGi : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun u => (g (e (flatten γ u))).im :=
    Complex.imCLM.contDiff.contMDiff.comp hGs
  obtain ⟨δ, -, hA, -⟩ := hc.exists_width
  have hheight : ∀ x, P.height x = 0 → ∃ y : (𝓡∂ 3).boundary M, e y = x := fun x hx => by
    obtain ⟨q, hq, h⟩ := hc.image_boundary.superset hx
    exact ⟨⟨q, hq⟩, h⟩
  have hedge : ∀ u : (𝓡∂ 3).boundary M, P.height (e u) = 0 := fun u =>
    hc.image_boundary.subset (mem_image_of_mem e u.2)
  have hsheet : P.IsSheet α := by
    refine ⟨hα, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
      fun x hx => absurd hx (hf ▸ notMem_empty x)⟩
    · obtain ⟨q, rfl⟩ := hc.range_eq.superset hx
      rw [hαe]
      exact hg1 _ (mem_rPlus_flatten hc (E q).1.2)
    · obtain ⟨q, rfl⟩ := hc.range_eq.superset hx
      intro h0
      refine hE.mfderiv_comp_proj_ne_zero hc.tori_eq hGi (fun i z t ht => congrArg Complex.im
        (hGt i z t ht)) (mfderiv_comp_flatten_ne_zero hc hE hg hgt hgs (E q).1.2
          ((hαe q).symm.trans h1)) ?_
      have h2 := ((hαi (e q)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [h0] at h2
      exact ((h2.comp q ((hc.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt
        ).congr_of_eventuallyEq (.of_forall fun p => congrArg Complex.im (hαe p).symm)
          ).mfderiv.trans (ContinuousLinearMap.zero_comp _)
    · obtain ⟨y, rfl⟩ := hheight x hx
      refine surjective_prodMk_of_comp (k := fun u : (𝓡∂ 3).boundary M => e u) (y := y)
        ((hj y).mdifferentiableAt (by simp))
        ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
        ((hαi _).mdifferentiableAt (by simp)) ?_ hedge ?_
      · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e y)
        exact LinearMap.surjective (f := L.toLinearMap) fun h =>
          P.isCompactSide.regular _ hx (ContinuousLinearMap.ext fun w => LinearMap.congr_fun h w)
      · have h2 := hE.mfderiv_comp_proj_boundary_ne_zero hc.tori_eq hGi
          (fun i z t ht => congrArg Complex.im (hGt i z t ht)) (mfderiv_comp_flatten_ne_zero hc hE
            hg hgt hgs (E y).1.2 ((hαe y).symm.trans h1))
        rwa [show (fun u : (𝓡∂ 3).boundary M => (g (e (flatten γ (γ.rPlusToBoundary
          (E u).1)))).im) = fun u : (𝓡∂ 3).boundary M => (α (e u)).im from funext fun u =>
            congrArg Complex.im (hαe u).symm] at h2
    · obtain ⟨i, z, rfl⟩ := exists_suture hc ⟨hx, hs⟩
      have hk : ContMDiff (𝓡 1) (𝓡 3) ∞ fun w : Circle => e (γ.collarToBoundary i (w, 0)) :=
        hj.comp ((γ.contMDiff_collarToBoundary i).comp (contMDiff_id.prodMk contMDiff_const))
      have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun x => (P.height x, P.sign x) :=
        P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
      have h2 := surjective_prodMk_of_comp (k := fun w : Circle => e (γ.collarToBoundary i (w, 0)))
        (y := z) ((hk z).mdifferentiableAt (by simp)) ((hG _).mdifferentiableAt (by simp))
        ((hαi _).mdifferentiableAt (by simp))
        (P.transverse _ hx (by rw [hs, abs_zero]; exact zero_le_one)) (u := (0, 0))
        (fun w => Prod.ext (hedge _) ((hA i w 0 (by norm_num)).trans (mul_zero δ))) (by
          rw [show (fun w : Circle => (α (e (γ.collarToBoundary i (w, 0)))).im) =
            fun w => (g (e (γ.collarToBoundary i (w, 0)))).im from funext fun w =>
              congrArg Complex.im (hband i w 0 (by norm_num))]
          exact mfderiv_suture_ne_zero hc hE hg (hgs _ ⟨hx, hs⟩
            ((hband i z 0 (by norm_num)).symm.trans h1)))
      have h4 := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).hasMFDerivAt.comp
        (e (γ.collarToBoundary i (z, 0))) (((hG.prodMk_space hαi) _).mdifferentiableAt
          (by simp)).hasMFDerivAt
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ => Surjective L)
        h4.mfderiv).mpr ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).surjective.comp h2)
  obtain ⟨δ', hδ'⟩ := exists_isStraight_of_band hc hE (α := α) fun i z t ht =>
    (hband i z t ht).trans (hband i z 0 (by norm_num)).symm
  refine ⟨α, δ', hsheet, hδ', fun x hx => ?_, hαe⟩
  obtain ⟨i, z, rfl⟩ := exists_suture hc hx
  exact hband i z 0 (by norm_num)

end FurtherTheorems.ZeroSurgery

end
