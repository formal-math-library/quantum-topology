/-
Generic sections of a vector bundle of large rank have no zeros.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Sections in general position

Let `S x : V → W` be linear maps of rank larger than the dimension of the manifold and `b x` vectors
of `W`, both continuously differentiable in the point `x`.  Then `b x + S x v ≠ 0` for all `x`, for
generic `v`.

## Main results

* `FurtherNotions.P1.dense_forall_ne_zero`: the generic `v`.
-/

open scoped Manifold ContDiff Topology
open Module Set

namespace FurtherNotions.P1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {b : M → W} {S : M → V →L[ℝ] W}

/-- Near a point the generic vector gives a section without zeros. -/
theorem exists_dense_forall_ne_zero [SecondCountableTopology M] (hb : ContMDiff I 𝓘(ℝ, W) 1 b)
    (hS : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) 1 S) (x₀ : M)
    (hr : finrank ℝ E < finrank ℝ (LinearMap.range (S x₀ : V →ₗ[ℝ] W))) :
    ∃ N ∈ 𝓝 x₀, Dense {v : V | ∀ x ∈ N, b x + S x v ≠ 0} := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨C, hC⟩ := (LinearMap.ker (S x₀ : V →ₗ[ℝ] W)).exists_isCompl
  obtain ⟨g, hg⟩ := ((S x₀ : V →ₗ[ℝ] W).domRestrict C).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext
      (Submodule.disjoint_def.1 hC.disjoint _ hv v.2))
  set K := LinearMap.ker (S x₀ : V →ₗ[ℝ] W) with hKdef
  let π : V →L[ℝ] K := LinearMap.toContinuousLinearMap (K.projectionOnto C hC)
  let T : W →L[ℝ] V := LinearMap.toContinuousLinearMap (C.subtype ∘ₗ g)
  let Q : M → V →L[ℝ] V := fun x => K.subtypeL.comp π + T.comp (S x)
  have hQ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) 1 Q :=
    contMDiff_const.add ((ContinuousLinearMap.compL ℝ V W V T).contMDiff.comp hS)
  have hQ₀ : Q x₀ = 1 := by
    ext v
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := v))
    have h1 : (K.projectionOnto C hC) (k + c) = ⟨k, hk⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hC ⟨k, hk⟩,
        Submodule.projectionOnto_apply_right hC ⟨c, hc⟩, add_zero]
    have h2 : S x₀ (k + c) = S x₀ c := by rw [map_add, show S x₀ k = 0 from hk, zero_add]
    have h3 : g (S x₀ c) = ⟨c, hc⟩ := LinearMap.congr_fun hg ⟨c, hc⟩
    change ((K.projectionOnto C hC (k + c) : K) : V) + ((g (S x₀ (k + c)) : C) : V) = k + c
    rw [h1, h2, h3]
  have hN : IsOpen {x | IsUnit (Q x)} := Units.isOpen.preimage hQ.continuous
  let f : M × K → V := fun p => Ring.inverse (Q p.1) ((p.2 : V) - T (b p.1))
  have hf : ContMDiffOn (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, V) 1 f ({x | IsUnit (Q x)} ×ˢ univ) := by
    rintro ⟨x, k⟩ ⟨⟨u, hu⟩, -⟩
    have h1 : ContMDiffAt (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, V →L[ℝ] V) 1
        (fun p : M × K => Ring.inverse (Q p.1)) (x, k) := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, V →L[ℝ] V)) (x, k) (g := Ring.inverse) ?_
        (hQ.contMDiffAt.comp _ contMDiffAt_fst)
      exact (hu ▸ contDiffAt_ringInverse ℝ u).contMDiffAt
    exact (h1.clm_apply ((K.subtypeL.contMDiff.comp contMDiff_snd).contMDiffAt.sub
      (T.contMDiff.comp (hb.comp contMDiff_fst)).contMDiffAt)).contMDiffWithinAt
  refine ⟨_, hN.mem_nhds (by simp [hQ₀]), ?_⟩
  refine (Manifold.dense_compl_image_of_contMDiffOn (hN.prod isOpen_univ) hf ?_).mono ?_
  · have h := (S x₀ : V →ₗ[ℝ] W).finrank_range_add_finrank_ker
    rw [← hKdef] at h
    rw [finrank_prod]
    omega
  · intro v hv x hx h0
    refine hv ⟨(x, π v), ⟨hx, mem_univ _⟩, ?_⟩
    have h : (π v : V) - T (b x) = Q x v := by
      rw [eq_neg_of_add_eq_zero_left h0, map_neg, sub_neg_eq_add]
      rfl
    change Ring.inverse (Q x) ((π v : V) - T (b x)) = v
    rw [h]
    exact congrArg (fun A : V →L[ℝ] V => A v) (Ring.inverse_mul_cancel _ hx)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The vectors that give a section without zeros on a compact set are open. -/
theorem isOpen_forall_ne_zero (hb : ContMDiff I 𝓘(ℝ, W) 1 b)
    (hS : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) 1 S) {K : Set M} (hK : IsCompact K) :
    IsOpen {v : V | ∀ x ∈ K, b x + S x v ≠ 0} := by
  refine isOpen_iff_eventually.2 fun v hv =>
    hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : Continuous fun z : V × M => b z.2 + S z.2 z.1 :=
    (hb.continuous.comp continuous_snd).add
      ((hS.continuous.comp continuous_snd).clm_apply continuous_fst)
  exact hc.continuousAt.eventually_ne (hv x hx)

/-- **Sections in general position** have no zeros. -/
theorem dense_forall_ne_zero [SecondCountableTopology M] [RegularSpace M]
    (hb : ContMDiff I 𝓘(ℝ, W) 1 b) (hS : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) 1 S) {K : Set M}
    (hK : IsCompact K)
    (hr : ∀ x ∈ K, finrank ℝ E < finrank ℝ (LinearMap.range (S x : V →ₗ[ℝ] W))) :
    Dense {v : V | ∀ x ∈ K, b x + S x v ≠ 0} := by
  let G : Set M → Set V := fun s => {v | ∀ x ∈ s, b x + S x v ≠ 0}
  have hG : ∀ {s t : Set M}, s ⊆ t → G t ⊆ G s := fun h v hv x hx => hv x (h hx)
  refine Dense.mono interior_subset
    (hK.induction_on (p := fun s => Dense (interior (G s))) ?_ ?_ ?_ ?_)
  · simp [G]
  · exact fun s t hst h => h.mono (interior_mono (hG hst))
  · intro s t hs ht
    refine (hs.inter_of_isOpen_right ht isOpen_interior).mono ?_
    rw [← interior_inter]
    exact interior_mono fun v hv x hx => hx.elim (hv.1 x) (hv.2 x)
  · intro x hx
    obtain ⟨N, hN, hd⟩ := exists_dense_forall_ne_zero hb hS x (hr x hx)
    obtain ⟨N', hN', hc, hsub⟩ := exists_mem_nhds_isClosed_subset hN
    refine ⟨K ∩ N', inter_mem_nhdsWithin _ hN', ?_⟩
    rw [(isOpen_forall_ne_zero hb hS (hK.inter_right hc)).interior_eq]
    exact hd.mono (hG (inter_subset_right.trans hsub))

end FurtherNotions.P1
