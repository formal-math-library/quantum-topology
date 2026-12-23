/-
The boundary of the truncation of a cusped hyperbolic 3-manifold at a system of horoballs is the
union of its horospherical tori, each of which is a connected component of it.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.TruncationManifold
import Canon.Lemmas.TopManifold.Boundary

/-!
# The boundary of the truncation at a system of horoballs

Let `S` be a complete hyperbolic structure on `X`.

* `FillingData.boundary_eq_iUnion`: for a finite family of pairwise disjoint cusp charts, the
  boundary of the core at height one is the union of the tori of height one of the cusps.
* `FillingData.eq_connectedComponentIn_boundary`: each of these tori is a connected component of
  that boundary.
* `CuspBasis.IsHoroballSystem.boundary_truncation`: the boundary of the truncation at the cusps
  in `J` of a system of horoball neighbourhoods is the union of the horospherical tori of the
  cusps in `J`.
* `CuspBasis.IsHoroballSystem.exists_eq_connectedComponentIn_boundary`: each of these
  horospherical tori is a connected component of the boundary of the truncation.

The existence of Dehn fillings of the truncation along slope geodesics is
`CuspBasis.IsHoroballSystem.exists_isDehnFilling`.
-/

open Metric Set Topology

noncomputable section

universe u

namespace Hyperbolic

namespace CompleteStructure

namespace FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type}
  (D : S.FillingData ι)

/-- The boundary of the core at height one of a finite family of pairwise disjoint cusps is the
union of the tori of height one of the cusps. -/
theorem boundary_eq_iUnion [Finite ι] {N : Set X} (hN : N = D.core 1) :
    TopManifold.boundary 3 N =
      ⋃ i, (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set N) := by
  subst hN
  refine Subset.antisymm (fun x hx => ?_)
    (iUnion_subset fun i => D.preimage_image_subset_boundary_core i)
  by_contra hcon
  have hx' : ∀ i, x.1 ∉ range (D.chart i).E := by
    rintro i ⟨q, hq⟩
    have hq1 : (q.2.2 : ℝ) = 1 := le_antisymm (D.apply_mem_core_iff.1 (hq ▸ x.2)) q.2.2.2
    exact hcon (mem_iUnion.2 ⟨i, q, hq1, hq⟩)
  obtain ⟨hxc, Φ, hΦ⟩ := D.exists_interiorChart hx'
  exact TopManifold.notMem_boundary_of_mem_source Φ hΦ hx

/-- The torus of height one of a cusp is a connected subset of the core at height one. -/
theorem isConnected_preimage_image {N : Set X} (hN : N = D.core 1) (i : ι) :
    IsConnected (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set N) := by
  subst hN
  have hrange : (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set (D.core 1)) =
      range fun p : Circle × Circle =>
        (⟨(D.chart i).E (p.1, p.2, rayOne), D.apply_mem_core_iff.2 le_rfl⟩ : D.core 1) := by
    ext x
    constructor
    · rintro ⟨⟨u, v, t⟩, ht, hq⟩
      have ht' : t = rayOne := Subtype.ext ht
      subst ht'
      exact ⟨(u, v), Subtype.ext hq⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2, rayOne), rfl, rfl⟩
  rw [hrange]
  exact isConnected_range (Continuous.subtype_mk
    ((D.chart i).isClosedEmbedding.continuous.comp (by fun_prop)) _)

/-- Each torus of height one is a connected component of the boundary of the core at height
one: it is the component, in the boundary, of each of its points. -/
theorem eq_connectedComponentIn_boundary [Finite ι] {N : Set X} (hN : N = D.core 1) (i : ι)
    {x : N} (hx : x ∈ (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set N)) :
    (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set N) =
      connectedComponentIn (TopManifold.boundary 3 N) x := by
  classical
  have hbd := D.boundary_eq_iUnion hN
  set T : ι → Set N := fun k => Subtype.val ⁻¹' ((D.chart k).E '' {q | (q.2.2 : ℝ) = 1})
    with hT
  have hTc : ∀ k, IsClosed (T k) := fun k =>
    (((D.chart k).isClosedEmbedding.isClosedMap _
      (isClosed_eq (by fun_prop) continuous_const)).preimage continuous_subtype_val)
  have hsub : T i ⊆ TopManifold.boundary 3 N := by
    rw [hbd]
    exact subset_iUnion T i
  have hxb : x ∈ TopManifold.boundary 3 N := hsub hx
  refine Subset.antisymm
    ((D.isConnected_preimage_image hN i).isPreconnected.subset_connectedComponentIn hx hsub) ?_
  -- the other tori form a closed set disjoint from this one
  have hOc : IsClosed (⋃ k ∈ {k : ι | k ≠ i}, T k) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => hTc k
  have hpre : IsPreconnected (connectedComponentIn (TopManifold.boundary 3 N) x) :=
    isPreconnected_connectedComponentIn
  have hcov : connectedComponentIn (TopManifold.boundary 3 N) x ⊆
      T i ∪ ⋃ k ∈ {k : ι | k ≠ i}, T k := by
    intro y hy
    have hy' := connectedComponentIn_subset _ _ hy
    rw [hbd] at hy'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)
  intro y hy
  by_contra hyT
  have hyO : y ∈ ⋃ k ∈ {k : ι | k ≠ i}, T k := (hcov hy).resolve_left hyT
  obtain ⟨z, -, hzi, hzO⟩ := (isPreconnected_closed_iff.1 hpre) _ _ (hTc i) hOc hcov
    ⟨x, mem_connectedComponentIn hxb, hx⟩ ⟨y, hy, hyO⟩
  obtain ⟨k, hki, hzk⟩ := mem_iUnion₂.1 hzO
  obtain ⟨q, -, hq⟩ := hzi
  obtain ⟨q', -, hq'⟩ := hzk
  exact hki (D.eq_of_apply_eq (hq'.trans hq.symm)).1

end FillingData

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

namespace CuspBasis.IsHoroballSystem

/-- The boundary of the truncation at a set `J` of cusps of a system of horoball neighbourhoods
is the union of the horospherical tori of the cusps in `J`. -/
theorem boundary_truncation (hg : B.IsHoroballSystem g) (J : Set (Fin k)) :
    TopManifold.boundary 3 (S.truncationAt hg J) =
      ⋃ i : J, (Subtype.val ⁻¹' (S.proj '' horosphere (g i)) : Set (S.truncationAt hg J)) := by
  obtain ⟨chart, h, hE⟩ := hg.exists_charts_forall
  rw [(FillingData.ofCharts chart h J).boundary_eq_iUnion (S.truncation_eq_core h hE J)]
  refine iUnion_congr fun i => ?_
  rw [S.proj_image_horosphere hE i]
  rfl

/-- The horospherical torus of each cusp in `J` is a connected component of the boundary of the
truncation at `J`. -/
theorem exists_eq_connectedComponentIn_boundary (hg : B.IsHoroballSystem g) {J : Set (Fin k)}
    (i : J) :
    ∃ x ∈ TopManifold.boundary 3 (S.truncationAt hg J),
      (Subtype.val ⁻¹' (S.proj '' horosphere (g i)) : Set (S.truncationAt hg J)) =
        connectedComponentIn (TopManifold.boundary 3 (S.truncationAt hg J)) x := by
  obtain ⟨chart, h, hE⟩ := hg.exists_charts_forall
  have hN := S.truncation_eq_core (hg := hg) h hE J
  have hcon := (FillingData.ofCharts chart h J).isConnected_preimage_image hN i
  obtain ⟨x, hx⟩ := hcon.nonempty
  have key := (FillingData.ofCharts chart h J).eq_connectedComponentIn_boundary hN i hx
  have hT : (Subtype.val ⁻¹' (S.proj '' horosphere (g i)) : Set (S.truncationAt hg J)) =
      Subtype.val ⁻¹' (((FillingData.ofCharts chart h J).chart i).E '' {q | (q.2.2 : ℝ) = 1}) := by
    rw [S.proj_image_horosphere hE i]
    rfl
  refine ⟨x, ?_, hT.trans key⟩
  rw [hg.boundary_truncation J]
  exact mem_iUnion.2 ⟨i, hT ▸ hx⟩

end CuspBasis.IsHoroballSystem

end CompleteStructure

end Hyperbolic
