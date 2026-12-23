/-
A regular fibre of a smooth map of manifolds has slices, hence is a smooth manifold.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmersiveLevelSet

/-!
# Regular fibres

For a smooth map `f : M → N` of manifolds without boundary, the fibre over a value at which the
differential is surjective all along the fibre has slice data with model space
`EuclideanSpace ℝ (Fin k)`, where `k + dim N = dim M`; its tangent spaces are the kernels of the
differential of `f`.

## Main statements

* `Manifold.nonempty_sliceAt_fibre`: slice data at a point of a regular fibre.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-- A surjective linear map `G'` from a space of dimension `n + dim F` onto `F` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × F`. -/
private theorem exists_continuousLinearEquiv_prod_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} (hE : finrank ℝ E = n + finrank ℝ F)
    {G' : E →L[ℝ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) = π.prod G' := by
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] F) with hK
  have hKn : finrank ℝ K = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    exact Nat.add_left_cancel (h1.trans (Nat.add_comm _ _))
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × F := π₀.prod (G' : E →ₗ[ℝ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n) × F) := by
    rw [hE, finrank_prod, finrank_euclideanSpace_fin]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N} {k : ℕ}

/-- A point at which the differential of `f` is surjective has slice data for the fibre of `f`
through it. -/
theorem nonempty_sliceAt_fibre (hk : finrank ℝ E = k + finrank ℝ E') {x : M} {y : N}
    (hfx : f x = y) (hf : ContMDiff I J ∞ f) (hs : Function.Surjective (mfderiv I J f x)) :
    Nonempty (SliceAt I (EuclideanSpace ℝ (Fin k)) (f ⁻¹' {y}) x) := by
  subst hfx
  set ψ := extChartAt J (f x) with hψ
  set φ := extChartAt I x with hφ
  set U₀ : Set M := (chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source with hU₀
  have hU₀o : IsOpen U₀ :=
    (chartAt H x).open_source.inter ((chartAt H' (f x)).open_source.preimage hf.continuous)
  have hxU₀ : x ∈ U₀ := ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩
  set g : M → E' := fun z => ψ (f z) with hg
  have hgs : ContMDiffOn I 𝓘(ℝ, E') ∞ g U₀ :=
    (contMDiffOn_extChartAt (x := f x)).comp hf.contMDiffOn fun z hz => hz.2
  have hψd : MDifferentiableAt J 𝓘(ℝ, E') ψ (f x) := mdifferentiableAt_extChartAt
      (mem_chart_source H' _)
  have hfd : MDifferentiableAt I J f x := hf.mdifferentiableAt (by simp)
  obtain ⟨dψ, hdψ⟩ := isInvertible_mfderiv_extChartAt (I := J) (mem_extChartAt_source (f x))
  obtain ⟨dφ, hdφ⟩ : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x :=
    isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  let dg : E →L[ℝ] E' := (mfderiv J 𝓘(ℝ, E') ψ (f x)).comp (mfderiv I J f x)
  have hdg : HasMFDerivAt I 𝓘(ℝ, E') g x dg :=
    HasMFDerivAt.comp x hψd.hasMFDerivAt hfd.hasMFDerivAt
  have hdgs : Function.Surjective dg := by
    have h : Function.Surjective (mfderiv J 𝓘(ℝ, E') ψ (f x)) := by
      rw [← hdψ]; exact dψ.surjective
    exact h.comp hs
  obtain ⟨π₀, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := k) hk
    (G' := dg.comp (dφ.symm : E →L[ℝ] E)) (hdgs.comp dφ.symm.surjective)
  set π : M → EuclideanSpace ℝ (Fin k) := fun z => π₀ (φ z) with hπ
  have hπs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ π U₀ :=
    π₀.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := x)).mono fun z hz => hz.1)
  set Ψ : M → EuclideanSpace ℝ (Fin k) × E' := fun z => (π z, g z) with hΨ
  have hΨs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E') ∞ Ψ U₀ := hπs.prodMk_space hgs
  have hdπ : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) π x
      (π₀.comp (mfderiv I 𝓘(ℝ, E) φ x)) :=
    HasMFDerivAt.comp x π₀.hasMFDerivAt
      (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
  have hdΨ : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E') Ψ x
      ((π₀.comp (dφ : E →L[ℝ] E)).prod dg) := by
    have h := (⟨hdπ.1.prodMk hdg.1, hdπ.2.prodMk hdg.2⟩ :
      HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E') Ψ x
        ((π₀.comp (mfderiv I 𝓘(ℝ, E) φ x)).prod dg))
    rwa [← hdφ] at h
  have hbij : Function.Bijective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E') Ψ x) := by
    rw [hdΨ.mfderiv]
    have h : ((π₀.comp (dφ : E →L[ℝ] E)).prod dg : E → EuclideanSpace ℝ (Fin k) × E') =
        fun v => T (dφ v) := by
      funext v
      refine (?_ : _ = (π₀.prod (dg.comp (dφ.symm : E →L[ℝ] E))) (dφ v)).trans
        (DFunLike.congr_fun hT (dφ v)).symm
      simp
    exact h ▸ T.bijective.comp dφ.bijective
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU₀o.mem_nhds hxU₀)
      fun z hz => hΨs.contMDiffAt (hU₀o.mem_nhds hz)) hbij
  set U : Set M := Φ.source ∩ U₀ with hU
  have hUo : IsOpen U := Φ.open_source.inter hU₀o
  set c : E' := g x with hc
  set V : Set (EuclideanSpace ℝ (Fin k)) :=
    (fun v => (v, c)) ⁻¹' (Φ.target ∩ Φ.invFun ⁻¹' U) with hV
  have hinc : Continuous fun v : EuclideanSpace ℝ (Fin k) => (v, c) :=
    continuous_id.prodMk continuous_const
  have hVo : IsOpen V :=
    (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hUo).preimage hinc
  refine ⟨{
    U := U
    V := V
    proj := π
    param := fun v => Φ.invFun (v, c)
    isOpen_U := hUo
    isOpen_V := hVo
    mem_U := ⟨hxΦ, hxU₀⟩
    contMDiffOn_proj := hπs.mono inter_subset_right
    contMDiffOn_param := Φ.contMDiffOn_invFun.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) fun v hv => hv.1
    proj_param := ?_
    param_proj := ?_ }⟩
  · intro v hv
    have h1 : Ψ (Φ.invFun (v, c)) = (v, c) :=
      (hΦ (Φ.map_target' hv.1)).trans (Φ.right_inv' hv.1)
    refine ⟨⟨?_, hv.2⟩, congrArg Prod.fst h1⟩
    have h2 : ψ (f (Φ.invFun (v, c))) = ψ (f x) := congrArg Prod.snd h1
    exact ψ.injOn (by rw [hψ, extChartAt_source]; exact hv.2.2.2) (mem_extChartAt_source _) h2
  · rintro z ⟨hz, hzU⟩
    have h1 : Φ.toFun z = (π z, c) := by
      refine (hΦ hzU.1).symm.trans ?_
      show (π z, ψ (f z)) = (π z, ψ (f x))
      rw [show f z = f x from hz]
    have h2 : Φ.invFun (π z, c) = z := by rw [← h1]; exact Φ.left_inv' hzU.1
    have h3 : (π z, c) ∈ Φ.target := h1 ▸ Φ.map_source' hzU.1
    exact ⟨⟨h3, by simp only [mem_preimage, h2]; exact hzU⟩, h2⟩

end FurtherProofs.RationalSurgery.Manifold
