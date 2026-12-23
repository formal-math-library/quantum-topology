import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology
import Canon.Lemmas.Topology.CompactlyGeneratedTopology

/-!
# Continuity of compact families of linear isometries

A family of points of an inner product space with parameters in a compact space is continuous for
the colimit topology exactly when it is continuous for the norm and spans a finite-dimensional
subspace. A family of linear isometries with parameters in a compact space is continuous for the
compact-open topology of the colimit topologies exactly when its value at every point is a
continuous family of points. So composition and orthogonal sums of compact families are continuous.

## Main results

* `continuous_colimitTopology_iff`
* `continuous_linearIsometrySpace_iff`
* `continuous_compactlyGenerated_of_t2Space`
-/

universe u v w

open Topology TopologicalSpace CoordinateFree FoundationalLemmas WithLp

namespace AdditionalLemmas

/-- A continuous map from a compact space to a Hausdorff space is continuous for the compactly
generated topology of its target, whatever the universe of its source. -/
theorem continuous_compactlyGenerated_of_t2Space {K : Type v} [TopologicalSpace K] [CompactSpace K]
    {A : Type w} [TopologicalSpace A] [T2Space A] {f : K → A} (hf : Continuous f) :
    Continuous[_, compactlyGenerated.{w} A] f := by
  have : CompactSpace (Set.range f) := isCompact_iff_compactSpace.1 (isCompact_range hf)
  have hr : Continuous (Set.rangeFactorization f) := hf.subtype_mk _
  have hi : Continuous[_, compactlyGenerated.{w} A] (Subtype.val : Set.range f → A) :=
    continuous_compactlyGenerated_of_compactSpace continuous_subtype_val
  have hc := @Continuous.comp _ _ _ _ _ (compactlyGenerated.{w} A) _ _ hi hr
  exact hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {K : Type*} [TopologicalSpace K]

/-- A family of points of a finite-dimensional subspace that is continuous for the norm is
continuous for the colimit topology. -/
theorem continuous_colimitTopology_of_mem {φ : K → F} (hφ : Continuous φ) (V : Submodule ℝ F)
    [FiniteDimensional ℝ V] (hV : ∀ k, φ k ∈ V) : Continuous[_, colimitTopology F] φ := by
  have hr : Continuous fun k => (⟨φ k, hV k⟩ : V) := hφ.subtype_mk hV
  have hc := @Continuous.comp _ _ _ _ _ (colimitTopology F) _ _ (continuous_subspace_val V) hr
  exact hc

/-- A family of points with parameters in a compact space is continuous for the colimit topology
exactly when it is continuous for the norm and spans a finite-dimensional subspace. -/
theorem continuous_colimitTopology_iff [CompactSpace K] {φ : K → F} :
    Continuous[_, colimitTopology F] φ ↔
      Continuous φ ∧ FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) := by
  refine ⟨fun h => ⟨@Continuous.comp _ _ _ _ (colimitTopology F) _ _ _ continuous_id_colimitTopology
    h, ?_⟩, fun ⟨h, hfin⟩ => continuous_colimitTopology_of_mem h _ fun k =>
      Submodule.subset_span (Set.mem_range_self k)⟩
  let := colimitTopology F
  exact finiteDimensional_span_of_isCompact (isCompact_range h)

/-- A family of linear isometries that is continuous for the norm at every point is continuous for
the norm in both arguments. -/
theorem continuous_isometry_apply {H : Type*} [TopologicalSpace H] {φ : H → E →ₗᵢ[ℝ] F}
    (hφ : ∀ x, Continuous fun h => φ h x) {y : H → E} (hy : Continuous y) :
    Continuous fun h => φ h (y h) := by
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h₁ : ∀ᶠ q in 𝓝 p, dist (φ q (y p)) (φ p (y p)) < ε / 2 :=
    Metric.tendsto_nhds.1 ((hφ (y p)).tendsto p) _ (half_pos hε)
  have h₂ : ∀ᶠ q in 𝓝 p, dist (y q) (y p) < ε / 2 :=
    Metric.tendsto_nhds.1 (hy.tendsto p) _ (half_pos hε)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  calc dist (φ q (y q)) (φ p (y p)) ≤ dist (φ q (y q)) (φ q (y p)) + dist (φ q (y p)) (φ p (y p)) :=
        dist_triangle ..
    _ < ε := by rw [(φ q).isometry.dist_eq]; linarith

/-- A family of linear isometries with parameters in a compact space is continuous exactly when
its value at every point is continuous for the colimit topology. -/
theorem continuous_linearIsometrySpace_iff [CompactSpace K] {φ : K → LinearIsometrySpace E F} :
    Continuous φ ↔ ∀ x, Continuous[_, colimitTopology F] fun k => φ k x := by
  constructor
  · intro h x
    have hx : Continuous fun k => (φ k, (⟨x, Submodule.mem_span_singleton_self x⟩ : ℝ ∙ x)) :=
      h.prodMk continuous_const
    exact @Continuous.comp _ _ _ _ _ (colimitTopology F) _ _
      (continuous_linearIsometrySpace_apply (U' := F) (ℝ ∙ x)) hx
  · intro h
    refine continuous_induced_rng.2 ((@ContinuousMap.continuous_compactOpen _ E F _
      (colimitTopology E) (colimitTopology F) _).2 fun C hC O hO => ?_)
    let S : Submodule ℝ E := Submodule.span ℝ C
    have hS : FiniteDimensional ℝ S := finiteDimensional_span_of_isCompact hC
    let b := Module.finBasis ℝ S
    let W : Submodule ℝ F := ⨆ i, Submodule.span ℝ (Set.range fun k => φ k (b i : E))
    have hW : FiniteDimensional ℝ W := by
      have hi (i) : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun k => φ k (b i : E))) :=
        (continuous_colimitTopology_iff.1 (h (b i))).2
      exact Submodule.finiteDimensional_iSup _
    have hmem (k : K) (x : S) : φ k (x : E) ∈ W := by
      have hx : (x : E) = ∑ i, b.repr x i • (b i : E) := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (le_iSup (fun i => Submodule.span ℝ
        (Set.range fun k => φ k (b i : E))) i (Submodule.subset_span ⟨k, rfl⟩))
    have hjoint : Continuous fun p : K × S => φ p.1 (p.2 : E) :=
      continuous_isometry_apply (φ := fun p : K × S => (φ p.1).toLinearIsometry)
        (fun x => (continuous_colimitTopology_iff.1 (h x)).1.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    have hopen : IsOpen ((fun p : K × S => φ p.1 (p.2 : E)) ⁻¹' O) :=
      (@continuous_def _ _ _ (colimitTopology F) _).1
        (continuous_colimitTopology_of_mem hjoint W fun p => hmem p.1 p.2) O hO
    have hCn : IsCompact C := by
      have := @IsCompact.image E E (colimitTopology E) _ C id hC continuous_id_colimitTopology
      rwa [Set.image_id] at this
    have hC' : IsCompact ((Subtype.val : S → E) ⁻¹' C) :=
      S.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hCn
    refine isOpen_iff_mem_nhds.2 fun p hp => Filter.mem_of_superset
      (hC'.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q r => φ q (r : E) ∈ O)
        fun r hr => hopen.mem_nhds (x := (p, r)) (hp hr)) ?_
    intro q hq x hx
    exact hq ⟨x, Submodule.subset_span hx⟩ hx

/-- The space of linear isometries is Hausdorff. -/
instance t2Space_linearIsometrySpace : T2Space (LinearIsometrySpace E F) := by
  refine .of_injective_continuous (f := fun f : LinearIsometrySpace E F => (f : E → F))
    (fun f g h => congrArg LinearIsometrySpace.mk (DFunLike.coe_injective h))
    (continuous_pi fun x => ?_)
  exact (continuous_linearIsometrySpace_apply_norm (U' := F) (ℝ ∙ x)).comp
    (continuous_id.prodMk (continuous_const (y := ⟨x, Submodule.mem_span_singleton_self x⟩)))

/-- A continuous family of linear isometries with parameters in a compact space carries a
continuous family of points to a continuous family of points, for the colimit topologies. -/
theorem continuous_apply_colimitTopology [CompactSpace K] {φ : K → E →ₗᵢ[ℝ] F}
    (hφ : ∀ x, Continuous[_, colimitTopology F] fun k => φ k x) {y : K → E}
    (hy : Continuous[_, colimitTopology E] y) :
    Continuous[_, colimitTopology F] fun k => φ k (y k) := by
  obtain ⟨hy', hV⟩ := continuous_colimitTopology_iff.1 hy
  have hφ' : Continuous fun k => (⟨φ k⟩ : LinearIsometrySpace E F) :=
    continuous_linearIsometrySpace_iff.2 hφ
  have hp : Continuous fun k => ((⟨φ k⟩ : LinearIsometrySpace E F),
      (⟨y k, Submodule.subset_span (Set.mem_range_self k)⟩ : Submodule.span ℝ (Set.range y))) :=
    hφ'.prodMk (hy'.subtype_mk _)
  exact @Continuous.comp _ _ _ _ _ (colimitTopology F) _ _
    (continuous_linearIsometrySpace_apply (U' := F) (Submodule.span ℝ (Set.range y))) hp

/-- A finite family of continuous families of points with parameters in a compact space is a
continuous family of points of the orthogonal sum, for the colimit topologies. -/
theorem continuous_toLp_colimitTopology [CompactSpace K] {n : ℕ} {y : Fin n → K → F}
    (hy : ∀ i, Continuous[_, colimitTopology F] (y i)) :
    Continuous[_, colimitTopology (PiLp 2 fun _ : Fin n => F)]
      fun k => toLp 2 fun i => y i k := by
  have h i := continuous_colimitTopology_iff.1 (hy i)
  have hfin i := (h i).2
  let V (i : Fin n) : Submodule ℝ F := Submodule.span ℝ (Set.range (y i))
  let ι (i : Fin n) : F →ₗ[ℝ] PiLp 2 fun _ : Fin n => F :=
    (WithLp.linearEquiv 2 ℝ (Fin n → F)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => F) i
  have hV : FiniteDimensional ℝ ↥(⨆ i, (V i).map (ι i)) := Submodule.finiteDimensional_iSup _
  refine continuous_colimitTopology_of_mem ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (h i).1)) (⨆ i, (V i).map (ι i)) fun k => ?_
  have hk : toLp 2 (fun i => y i k) = ∑ i, ι i (y i k) := by
    refine PiLp.ext fun j => ?_
    simp [ι, Pi.single_apply]
  rw [hk]
  exact Submodule.sum_mem _ fun i _ => le_iSup (fun i => (V i).map (ι i)) i
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩))

end AdditionalLemmas
