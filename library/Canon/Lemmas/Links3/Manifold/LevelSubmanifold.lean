import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic

/-!
# Subsets with local equations

A subset of the interior of a manifold that is near each of its points the zero set of a smooth
function with surjective differential is a submanifold without boundary.  Its tangent spaces are the
kernels of these differentials.

## Main results

* `Published3.exists_isEmbeddedSubmanifold_of_equations`: such a subset is a submanifold.
* `Published3.range_mfderiv_subtypeVal_eq_ker`: its tangent spaces.
-/

open Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace Published3

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {k : ℕ}

/-- A subset has slice data at an interior point where it is the zero set of a smooth function with
surjective differential. -/
theorem nonempty_sliceAt_of_equation [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hk : finrank ℝ E = k + finrank ℝ F) {f : M → F} {x : M} (hi : I.IsInteriorPoint x)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, F) ∞ f y ∧ (y ∈ S ↔ f y = 0))
    (hd : Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    Nonempty (Manifold.SliceAt I (EuclideanSpace ℝ (Fin k)) S x) := by
  obtain ⟨U₁, hU₁, hU₁o, hxU₁⟩ := eventually_nhds_iff.1 hf
  let φ := extChartAt I x
  let U₀ : Set M := (chartAt H x).source ∩ U₁
  have hU₀o : IsOpen U₀ := (chartAt H x).open_source.inter hU₁o
  have hxU₀ : x ∈ U₀ := ⟨mem_chart_source H x, hxU₁⟩
  have hfs : ContMDiffOn I 𝓘(ℝ, F) ∞ f U₀ := fun y hy => (hU₁ y hy.2).1.contMDiffWithinAt
  obtain ⟨dφ, hdφ⟩ : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x :=
    isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  let df : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have hdf : HasMFDerivAt I 𝓘(ℝ, F) f x df :=
    ((hfs.contMDiffAt (hU₀o.mem_nhds hxU₀)).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨π₀, T, hT⟩ := open Manifold in exists_continuousLinearEquiv_prod_of_surjective (n := k) hk
    (G' := df.comp (dφ.symm : E →L[ℝ] E)) (hd.comp dφ.symm.surjective)
  let π : M → EuclideanSpace ℝ (Fin k) := fun z => π₀ (φ z)
  have hπs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ π U₀ :=
    π₀.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := x)).mono fun z hz => hz.1)
  have hdπ : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) π x
      (π₀.comp (mfderiv I 𝓘(ℝ, E) φ x)) :=
    HasMFDerivAt.comp x π₀.hasMFDerivAt
      (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
  have hbij : Bijective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × F) (fun z => (π z, f z)) x) := by
    have h : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × F) (fun z => (π z, f z)) x
        ((π₀.comp (mfderiv I 𝓘(ℝ, E) φ x)).prod df) := ⟨hdπ.1.prodMk hdf.1, hdπ.2.prodMk hdf.2⟩
    rw [h.mfderiv, ← hdφ]
    have h1 : ((π₀.comp (dφ : E →L[ℝ] E)).prod df : E → EuclideanSpace ℝ (Fin k) × F) =
        fun v => T (dφ v) := by
      funext v
      refine (?_ : _ = (π₀.prod (df.comp (dφ.symm : E →L[ℝ] E))) (dφ v)).trans
        (DFunLike.congr_fun hT (dφ v)).symm
      simp
    exact h1 ▸ T.bijective.comp dφ.bijective
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hi
    (eventually_of_mem (hU₀o.mem_nhds hxU₀)
      fun z hz => (hπs.prodMk_space hfs).contMDiffAt (hU₀o.mem_nhds hz)) hbij
  let U : Set M := Φ.source ∩ U₀
  have hUo : IsOpen U := Φ.open_source.inter hU₀o
  let V : Set (EuclideanSpace ℝ (Fin k)) := {v | (v, 0) ∈ Φ.target ∩ Φ.invFun ⁻¹' U}
  have hVo : IsOpen V := (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target
    hUo).preimage (continuous_id.prodMk continuous_const)
  refine ⟨{
    U := U
    V := V
    proj := π
    param := fun v => Φ.invFun (v, 0)
    isOpen_U := hUo
    isOpen_V := hVo
    mem_U := ⟨hxΦ, hxU₀⟩
    contMDiffOn_proj := hπs.mono inter_subset_right
    contMDiffOn_param := Φ.contMDiffOn_invFun.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) fun v hv => hv.1
    proj_param := fun v hv => ?_
    param_proj := ?_ }⟩
  · have h1 := (hΦ (Φ.map_target' hv.1)).trans (Φ.right_inv' hv.1)
    exact ⟨⟨(hU₁ _ hv.2.2.2).2.2 congr(Prod.snd $h1), hv.2⟩, congr(Prod.fst $h1)⟩
  · rintro z ⟨hz, hzU⟩
    have h1 : Φ.toFun z = (π z, 0) :=
      (hΦ hzU.1).symm.trans (Prod.ext rfl ((hU₁ z hzU.2.2).2.1 hz))
    have h2 : Φ.invFun (π z, 0) = z := by
      rw [← h1]
      exact Φ.left_inv' hzU.1
    refine ⟨⟨h1 ▸ Φ.map_source' hzU.1, ?_⟩, h2⟩
    rwa [mem_preimage, h2]

/-- **Subsets with local equations are submanifolds**: they have a smooth structure without boundary
for which the inclusion is an embedding. -/
theorem exists_isEmbeddedSubmanifold_of_equations [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hk : finrank ℝ E = k + finrank ℝ F) (hi : S ⊆ I.interior M)
    (h : ∀ x ∈ S, ∃ f : M → F, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, F) ∞ f y ∧ (y ∈ S ↔ f y = 0)) ∧
      Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) S) (_ : IsManifold (𝓡 k) ∞ S),
      Manifold.IsEmbeddedSubmanifold (𝓡 k) I (Subtype.val : S → M) := by
  choose f hf hd using h
  have d (p : S) := (nonempty_sliceAt_of_equation hk (hi p.2) (hf p p.2) (hd p p.2)).some
  let _ := Manifold.sliceChartedSpace d
  have := Manifold.isManifold_slice d
  exact ⟨_, this, .subtypeVal, Manifold.contMDiff_slice_val d,
    Manifold.injective_mfderiv_slice_val d⟩

section TangentSpace

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S] [IsManifold IS ∞ S] {f : M → F} {x : S}

/-- The differential of a function that vanishes on a submanifold vanishes on its tangent spaces. -/
theorem range_mfderiv_subtypeVal_le_ker
    (hS : Manifold.IsEmbeddedSubmanifold IS I (Subtype.val : S → M))
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (h : ∀ᶠ y in 𝓝 (x : M), y ∈ S → f y = 0) :
    LinearMap.range (show ES →L[ℝ] E from mfderiv IS I (Subtype.val : S → M) x).toLinearMap ≤
      LinearMap.ker (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f x).toLinearMap := by
  rintro _ ⟨v, rfl⟩
  have h1 : f ∘ (Subtype.val : S → M) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_subtype_val.continuousAt.eventually h).mono fun y hy => hy y.2
  have h2 := mfderiv_comp x hf ((hS.contMDiff x).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_const] at h2
  exact congr($h2 v).symm

/-- **The tangent spaces of a level set** are the kernels of the differentials. -/
theorem range_mfderiv_subtypeVal_eq_ker [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hk : finrank ℝ E = finrank ℝ ES + finrank ℝ F)
    (hS : Manifold.IsEmbeddedSubmanifold IS I (Subtype.val : S → M))
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (h : ∀ᶠ y in 𝓝 (x : M), y ∈ S → f y = 0)
    (hd : Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    LinearMap.range (show ES →L[ℝ] E from mfderiv IS I (Subtype.val : S → M) x).toLinearMap =
      LinearMap.ker (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f x).toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq (range_mfderiv_subtypeVal_le_ker hS hf h)
    ((LinearMap.finrank_range_of_inj (hS.injective_mfderiv x)).trans ?_)
  let D : E →ₗ[ℝ] F := (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f x).toLinearMap
  have h0 : LinearMap.range D = ⊤ := LinearMap.range_eq_top.2 hd
  have h1 := D.finrank_range_add_finrank_ker
  rw [h0, finrank_top, hk, add_comm] at h1
  exact (add_right_cancel h1).symm

end TangentSpace

end Published3
