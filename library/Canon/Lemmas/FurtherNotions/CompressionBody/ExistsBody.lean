/-
Compression bodies exist.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.CompressionBody.Basic
import Canon.Lemmas.FurtherNotions.CompressionBody.Existence
import Canon.Lemmas.Surface.EmbeddedCircleBand

/-!
# Existence of compression bodies

Disjoint smoothly embedded circles on a Riemann surface have disjoint tubes, and two-handles can be
attached to the product of the surface and the interval along any disjoint tubes.

## Main results

* `FurtherNotions.exists_isTubeFamily`: tubes exist.
* `FurtherNotions.IsTubeFamily.exists_compressionBody`: so do compression bodies.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

/-- **Tubes exist**, in any neighbourhood of the circles. -/
theorem exists_isTubeFamily {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {ι : Type*} [Finite ι] {δ : ι → Circle → X}
    (hδ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hd : Pairwise fun i k => Disjoint (range (δ i)) (range (δ k))) {O : Set X} (hO : IsOpen O)
    (hδO : ∀ i, range (δ i) ⊆ O) :
    ∃ a : ι → Circle × ℝ → X, IsTubeFamily δ a ∧ ∀ i, range (a i) ⊆ O := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation X
  have h : Pairwise (onFun Disjoint fun i => nhdsSet (range (δ i))) := fun i k hik =>
    separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact
      (isCompact_range (hδ i).contMDiff.continuous) (isCompact_range (hδ k).contMDiff.continuous)
      (hd hik))
  obtain ⟨N, hN, hNd⟩ := h.exists_mem_filter_basis_of_disjoint fun i => hasBasis_nhdsSet _
  choose a ha haN ha0 using fun i =>
    Surface.EmbeddedCircle.exists_annulus_subset Complex.finrank_real_complex o
      ((hN i).1.inter hO) (hδ i) (subset_inter (hN i).2 (hδO i))
  refine ⟨a, ⟨fun i p => ?_, fun i => (ha i).isEmbedding.injective, fun i k hik =>
    (hNd hik).mono ((haN i).trans inter_subset_left) ((haN k).trans inter_subset_left),
    fun i => congrArg range (funext (ha0 i))⟩, fun i => (haN i).trans inter_subset_right⟩
  have hi : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (a i) p) :=
    Manifold.IsImmersionAt.mfderiv_injective (by simp) ((ha i).isImmersion.isImmersionAt p)
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (ha i).contMDiff y)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 hi⟩

/-- **Compression bodies exist.** -/
theorem IsTubeFamily.exists_compressionBody {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {ι : Type} [Finite ι] {δ : ι → Circle → X}
    {a : ι → Circle × ℝ → X} (h : IsTubeFamily δ a) : ∃ C : CompressionBody δ, C.tube = a := by
  have hc : ∀ i, Continuous (a i) := fun i => (h.isLocalDiffeomorph i).contMDiff.continuous
  have hK : topCircles δ = ⋃ i, (fun u => (a i (u, 0), (1 : I))) '' univ := by
    ext ⟨x, t⟩
    simp only [topCircles, mem_ofPred_eq, image_univ, mem_iUnion, mem_range, Prod.mk.injEq,
      ← h.range_core]
    constructor
    · rintro ⟨rfl, i, u, rfl⟩
      exact ⟨i, u, rfl, rfl⟩
    · rintro ⟨i, u, rfl, rfl⟩
      exact ⟨rfl, i, u, rfl⟩
  have hKc : IsClosed (topCircles δ) := by
    rw [hK]
    refine isClosed_iUnion_of_finite fun i => (isCompact_univ.image ?_).isClosed
    exact ((hc i).comp (continuous_id.prodMk continuous_const)).prodMk continuous_const
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hK0 : topCircles δ = ∅ := eq_empty_of_forall_notMem fun p hp => hι.elim hp.2.choose
    exact ⟨{
      carrier := X × I
      tube := a
      isTubeFamily := h
      product := id
      handle := fun i => hι.elim i
      isHandleAttachment := {
        isClosed := hKc
        isLocalDiffeomorphAt := fun x _ =>
          (Diffeomorph.refl productModel (X × I) ∞).isLocalDiffeomorph x
        injOn := injective_id.injOn
        isLocalDiffeomorph := fun i => hι.elim i
        notMem := fun i => hι.elim i
        apply_eq := fun i => hι.elim i
        apply_ne := fun i => hι.elim i
        injective := fun i => hι.elim i
        cover := fun m => Or.inl ⟨m, hK0 ▸ notMem_empty m, rfl⟩ } }, rfl⟩
  · obtain ⟨M, _, _, _, _, j, k, A⟩ := exists_isHandleAttachment hKc
      (q := fun i => attachingMap (a i)) (fun i p hp => h.attachingMap_notMem i hp)
      (fun i p hp => isLocalDiffeomorphAt_attachingMap (h.isLocalDiffeomorph i) hp)
      (fun i k p r hp hr => h.attachingMap_inj hp hr) fun i s x hx => by
        have hT : IsCompact ((fun u => (a i (u, 0), (1 : I))) '' univ) :=
          isCompact_univ.image
            (((hc i).comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
        have hxT : x ∉ (fun u => (a i (u, 0), (1 : I))) '' univ := fun hx' =>
          hx (hK ▸ mem_iUnion.2 ⟨i, hx'⟩)
        obtain ⟨A, V, hA, hV, hxA, hTV, hAV⟩ := SeparatedNhds.of_isCompact_isCompact
          isCompact_singleton hT (disjoint_singleton_left.2 hxT)
        have hev := eventually_attachingMap_mem (hc i) (V := V)
          fun u => hV.mem_nhds (hTV ⟨u, mem_univ _, rfl⟩)
        exact ⟨A, hA.mem_nhds (hxA rfl), {p | ∀ s : I, attachingMap (a i) (p.1, s) ∈ V},
          (continuous_fst.tendsto ((0 : ℂ), s)).eventually hev,
          fun p hp _ h' => disjoint_left.1 hAV h' (hp p.2)⟩
    exact ⟨⟨M, a, h, j, k, A⟩, rfl⟩

end FurtherNotions

end
