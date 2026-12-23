/-
Compact 3-manifolds in space: orientability, and irreducibility from a connected complement.
-/
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Compact 3-manifolds in space

A compact 3-manifold that maps injectively to `ℂ × ℝ` is orientable, by invariance of domain.  It is
irreducible if the complement of the image is connected: a sphere in it bounds a ball of space, and
the complement, which is unbounded and connected, lies outside.

## Main results

* `FurtherTheory.nonempty_orientation_of_space`.
* `FurtherTheory.isIrreducible_of_space`.
-/

open Set Metric Topology TopManifold Manifold3

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {i : X → ℂ × ℝ}

/-- A compact 3-manifold in space is orientable. -/
theorem nonempty_orientation_of_space (hX : IsTopologicalManifold 3 X) (hi : Continuous i)
    (hinj : Function.Injective i) : Nonempty (Orientation 3 X) := by
  refine CharacteristicPairExamples.nonempty_orientation_of_injective hi hinj ?_
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ⟩ := (hX.2.2 x).resolve_right fun ⟨_, Φ, h, h0⟩ => hx ⟨Φ, h, h0⟩
  have hL : IsTopologicalManifold 3 (EuclideanSpace ℝ (Fin 3)) :=
    ⟨inferInstance, inferInstance, fun y => Or.inl ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩⟩
  have h := (isOpen_image_and_exists_chart_of_injOn hL φ.open_target
    (f := fun v => L (i (φ.symm v))) ((L.continuous.comp hi).comp_continuousOn φ.continuousOn_symm)
    fun a ha b hb e => φ.symm.injOn ha hb (hinj (L.injective e))).1
  refine Filter.mem_of_superset ((h.preimage L.continuous).mem_nhds
    ⟨φ x, φ.map_source hφ, congrArg (fun y => L (i y)) (φ.left_inv hφ)⟩) ?_
  rintro w ⟨v, hv, hvw⟩
  exact ⟨φ.symm v, notMem_boundary_of_mem_source φ (φ.map_target hv), L.injective hvw⟩

/-- A compact space in space with connected complement is irreducible. -/
theorem isIrreducible_of_space (hi : Continuous i) (hinj : Function.Injective i)
    (hc : IsPreconnected (range i)ᶜ) : IsIrreducible X := fun c hc' => by
  obtain ⟨e⟩ := nonempty_homeomorph_complex_prod_real (E := EuclideanSpace ℝ (Fin 3))
    finrank_euclideanSpace_fin
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hK : IsPreconnected (interior (range i))ᶜ := closure_compl (s := range i) ▸ hc.closure
  have hK' : ¬ IsCompact (interior (range i))ᶜ := fun h => by
    have hu : IsCompact (univ : Set (ℂ × ℝ)) := by
      rw [← union_compl_self (interior (range i))]
      exact ((isCompact_range hi).union h).of_isClosed_subset
        (by rw [union_compl_self]; exact isClosed_univ) (union_subset_union_left _ interior_subset)
    exact noncompact_univ (ℂ × ℝ) hu
  exact forall_bicollar_exists_ball_of_homeomorph
    ((hi.isClosedEmbedding hinj).isEmbedding.toHomeomorph).symm
    (fun _ hd => forall_bicollar_exists_ball_subset
      (finrank_euclideanSpace_fin.trans finrank_complex_prod_real.symm)
      (fun _ => ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩) hK hK'
      (forall_bicollar_exists_ball_of_homeomorph e
        fun _ hd' => Schoenflies.exists_ball_of_bicollar hrank hd') _ hd) c hc'

end FurtherTheory
