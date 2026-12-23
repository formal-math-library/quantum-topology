/-
Frames over a compact set give a parallelization of a neighbourhood.
-/
import Canon.Lemmas.Links2.SpinSign.Parallelization
import Canon.Lemmas.Manifold.BumpEmbedding
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.FrameBundle
import Mathlib.Topology.TietzeExtension

/-!
# Parallelizable neighbourhoods

Let positively oriented frames be given over a compact connected set of interior points of an
oriented 3-manifold, one at every point, depending continuously on the point.  Then the set has a
connected open neighbourhood with a parallelization.

## Main result

* `Published2.Links.FrameSign.exists_opens_isParallelization`
-/

open Bundle Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A continuous map of the tangent bundle of a 3-manifold to `ℝ³` which is linear on the tangent
spaces is injective on those over an open set. -/
theorem isOpen_setOf_injective {τ : TangentBundle I M → Fin 3 → ℝ} (h : 3 = finrank ℝ E)
    (hc : Continuous τ)
    (ha : ∀ (x : M) (v w : TangentSpace I x), τ ⟨x, v + w⟩ = τ ⟨x, v⟩ + τ ⟨x, w⟩)
    (hs : ∀ (x : M) (c : ℝ) (v : TangentSpace I x), τ ⟨x, c • v⟩ = c • τ ⟨x, v⟩) :
    IsOpen {x : M | ∀ v : TangentSpace I x, τ ⟨x, v⟩ = 0 → v = 0} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  let L (x : M) : TangentSpace I x →ₗ[ℝ] Fin 3 → ℝ :=
    { toFun := fun v => τ ⟨x, v⟩
      map_add' := ha x
      map_smul' := hs x }
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀ with he
  have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E _ _
  -- the map in the trivialization
  let A (z : M) : E →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap (L z ∘ₗ e.symmₗ ℝ z)
  have hA : ContinuousOn A e.baseSet := continuousOn_clm_apply.2 fun c => by
    refine (hc.comp_continuousOn (e.continuousOn_symm.comp (f := fun z => (z, c))
      (by fun_prop) fun z hz => ⟨hz, mem_univ _⟩)).congr fun z hz => ?_
    exact congrArg (fun v => τ ⟨z, v⟩) (e.symmₗ_apply hz c)
  have hn : range ((↑) : (E ≃L[ℝ] (Fin 3 → ℝ)) → E →L[ℝ] (Fin 3 → ℝ)) ∈ 𝓝 (A x₀) := by
    have : FiniteDimensional ℝ (TangentSpace I x₀) := ‹FiniteDimensional ℝ E›
    let B : E ≃L[ℝ] (Fin 3 → ℝ) := ((e.linearEquivAt ℝ x₀ hx₀e).symm.trans
      (LinearEquiv.ofInjectiveOfFinrankEq (L x₀) ((injective_iff_map_eq_zero _).2 hx₀) (by
        rw [finrank_fin_fun]
        exact h.symm))).toContinuousLinearEquiv
    have hB : A x₀ = B := ContinuousLinearMap.ext fun c =>
      congrArg (fun v => τ ⟨x₀, v⟩) (e.symmₗ_apply hx₀e c)
    rw [hB]
    exact B.nhds
  filter_upwards [(hA.continuousAt (e.open_baseSet.mem_nhds hx₀e)).preimage_mem_nhds hn,
    e.open_baseSet.mem_nhds hx₀e] with z hz hze v hv
  obtain ⟨B, hB⟩ := hz
  let l := e.linearEquivAt ℝ z hze
  have h1 : A z (l v) = 0 := by
    refine (congrArg (fun v => τ ⟨z, v⟩) (e.symmₗ_apply hze (l v))).trans ?_
    rw [show e.symm z (l v) = v from l.symm_apply_apply v]
    exact hv
  rw [← hB] at h1
  exact l.map_eq_zero_iff.1 (B.map_eq_zero_iff.1 h1)

/-- A continuous map of the tangent bundle of a 3-manifold to `ℝ³` which is linear on the tangent
spaces, and injective on those over an open set, is a parallelization of this open set. -/
theorem isParallelization_comp_tangentMap {τ : TangentBundle I M → Fin 3 → ℝ} (hc : Continuous τ)
    (ha : ∀ (x : M) (v w : TangentSpace I x), τ ⟨x, v + w⟩ = τ ⟨x, v⟩ + τ ⟨x, w⟩)
    (hs : ∀ (x : M) (c : ℝ) (v : TangentSpace I x), τ ⟨x, c • v⟩ = c • τ ⟨x, v⟩) {V : Opens M}
    (hV : ∀ x ∈ V, ∀ v : TangentSpace I x, τ ⟨x, v⟩ = 0 → v = 0) :
    IsParallelization I (τ ∘ tangentMap I I (Subtype.val : V → M)) := by
  have h1 : ContMDiff I I ∞ (Subtype.val : V → M) := contMDiff_subtype_val
  have h2 : ∀ (x : V) (v : TangentSpace I x), tangentMap I I (Subtype.val : V → M) ⟨x, v⟩ =
      ⟨x, id (α := E) v⟩ := fun x v => by
    rw [tangentMap, mfderiv_opens_subtype_val]
    rfl
  refine ⟨hc.comp (h1.continuous_tangentMap (by simp)), fun x v w => ?_, fun x c v => ?_,
    fun x v hv => ?_⟩
  · simp only [Function.comp_apply, h2]
    exact ha x _ _
  · simp only [Function.comp_apply, h2]
    exact hs x c _
  · rw [Function.comp_apply, h2] at hv
    exact hV x x.2 _ hv

/-- **Parallelizable neighbourhoods.**  In an oriented 3-manifold let `Q` be a compact set of
positively oriented frames at interior points, at most one at every point, whose base points form a
connected set.  This set has a connected open neighbourhood with a parallelization. -/
theorem exists_opens_isParallelization [T2Space M] {o : Manifold.Orientation I M}
    (h : 3 = finrank ℝ E) {Q : Set (OrientedFrameBundle o)} (hQ : IsCompact Q)
    (hinj : InjOn OrientedFrameBundle.proj Q) (hconn : IsConnected (OrientedFrameBundle.proj '' Q))
    (hint : ∀ x ∈ OrientedFrameBundle.proj '' Q, I.IsInteriorPoint x) :
    ∃ (V : Opens M) (τ : TangentBundle I V → Fin 3 → ℝ), OrientedFrameBundle.proj '' Q ⊆ V ∧
      ConnectedSpace V ∧ IsParallelization I τ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  -- an embedding of a neighbourhood in a Euclidean space
  obtain ⟨N, j, U, hj, -, hQU, hsep, himm, -⟩ := exists_bumpMap_of_isCompact
    (hQ.image OrientedFrameBundle.proj.continuous) hint
  let e : (Fin N → E × ℝ) ≃L[ℝ] (Fin (finrank ℝ (Fin N → E × ℝ)) → ℝ) :=
    (finBasis ℝ (Fin N → E × ℝ)).equivFunL
  let D (v : TangentBundle I M) : Fin (finrank ℝ (Fin N → E × ℝ)) → ℝ :=
    e (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j v.1 v.2)
  have hD : Continuous D := e.continuous.comp (continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin N → E × ℝ)).continuous.comp
      (hj.continuous_tangentMap (by simp))))
  have hDinj : ∀ x ∈ U, ∀ v : TangentSpace I x, D ⟨x, v⟩ = 0 → v = 0 := fun x hx v hv =>
    (injective_iff_map_eq_zero _).1 (himm x hx) v (e.map_eq_zero_iff.1 hv)
  have hDa : ∀ (x : M) (v w : TangentSpace I x), D ⟨x, v + w⟩ = D ⟨x, v⟩ + D ⟨x, w⟩ :=
    fun x v w => (congrArg e (map_add _ v w)).trans (map_add e _ _)
  have hDs : ∀ (x : M) (c : ℝ) (v : TangentSpace I x), D ⟨x, c • v⟩ = c • D ⟨x, v⟩ :=
    fun x c v => (congrArg e (map_smul _ c v)).trans (map_smul e c _)
  -- the vectors of the frames in the Euclidean space extend
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have hce : Topology.IsClosedEmbedding fun q : Q => j (OrientedFrameBundle.proj q.1) :=
    (hj.continuous.comp (OrientedFrameBundle.proj.continuous.comp
      continuous_subtype_val)).isClosedEmbedding fun q q' hq => Subtype.ext (hinj q.2 q'.2
        (hsep _ (hQU (mem_image_of_mem _ q'.2)) _ hq))
  let f : C(Q, Fin 3 → Fin (finrank ℝ (Fin N → E × ℝ)) → ℝ) :=
    ⟨fun q k => D (q.1.1.2 (Fin.cast h k)), by fun_prop⟩
  obtain ⟨G, hG⟩ := f.exists_extension' hce
  -- the inner products with these vectors
  let τ (v : TangentBundle I M) : Fin 3 → ℝ := fun k => G (j v.1) k ⬝ᵥ D v
  have hτ : Continuous τ := continuous_pi fun k => Continuous.dotProduct
    ((continuous_apply k).comp (G.continuous.comp (hj.continuous.comp
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))))) hD
  have ha : ∀ (x : M) (v w : TangentSpace I x), τ ⟨x, v + w⟩ = τ ⟨x, v⟩ + τ ⟨x, w⟩ :=
    fun x v w => funext fun k => by simp only [τ, hDa, dotProduct_add, Pi.add_apply]
  have hs : ∀ (x : M) (c : ℝ) (v : TangentSpace I x), τ ⟨x, c • v⟩ = c • τ ⟨x, v⟩ :=
    fun x c v => funext fun k => by simp only [τ, hDs, dotProduct_smul, Pi.smul_apply]
  let W : Set M := {x | ∀ v : TangentSpace I x, τ ⟨x, v⟩ = 0 → v = 0}
  have hQW : OrientedFrameBundle.proj '' Q ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩ v hv
    obtain ⟨b, -, hb⟩ := q.2
    have hGb : ∀ k, G (j (OrientedFrameBundle.proj q)) k =
        D ⟨OrientedFrameBundle.proj q, b (Fin.cast h k)⟩ := fun k =>
      (congrFun (congrFun hG ⟨q, hq⟩) k).trans (congrArg D (hb _))
    let l : TangentSpace I (OrientedFrameBundle.proj q) →ₗ[ℝ] ℝ :=
      { toFun := fun u => D ⟨_, u⟩ ⬝ᵥ D ⟨_, v⟩
        map_add' := fun u u' => by rw [hDa, add_dotProduct]
        map_smul' := fun c u => by rw [hDs, smul_dotProduct, RingHom.id_apply] }
    have hl : l = 0 := b.ext fun i => by
      have h1 := congrFun hv (Fin.cast h.symm i)
      simp only [τ, hGb] at h1
      exact h1
    exact hDinj _ (hQU (mem_image_of_mem _ hq)) v (dotProduct_self_eq_zero.1 (congrArg (· v) hl))
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  refine ⟨⟨connectedComponentIn W x₀, (isOpen_setOf_injective h hτ ha hs).connectedComponentIn⟩,
    _, hconn.isPreconnected.subset_connectedComponentIn hx₀ hQW,
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (hQW hx₀)),
    isParallelization_comp_tangentMap hτ ha hs fun x hx => connectedComponentIn_subset _ _ hx⟩

end Published2.Links.FrameSign
