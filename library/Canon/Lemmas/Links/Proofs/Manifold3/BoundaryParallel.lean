import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.BoundaryParallel
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Boundary-parallel surfaces: the two definitions agree

`Canon.IsBoundaryParallel S` and `Manifold3.IsBoundaryParallel S` both say that a surface `S` in a
3-manifold `M` can be pushed into the boundary through an embedded product region `S × [0, 1]`.
The first asks that the region be closed in `M` and that the points of `∂S` stay in `∂M`; the
second asks that the points of `S ∩ ∂M` stay in `∂M`. They agree for every compact properly
embedded surface. For a non-compact one the first is the stronger condition, and an example shows
that it is strictly stronger.

## Main results

* `Published.Links.BoundaryParallel.isBoundaryParallel_iff`: the two notions agree on compact
  properly embedded surfaces.
* `Published.Links.BoundaryParallel.isBoundaryParallel_iff_isClosed_range`: on every properly
  embedded surface the first notion is the second one with a closed product region.
* `Published.Links.BoundaryParallel.exists_isBoundaryParallel_not_other`: a properly embedded
  non-compact surface for which only the second notion holds.
-/

open Set Topology unitInterval
open scoped NNReal

namespace Published.Links.BoundaryParallel

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- On a properly embedded surface, compact or not, `Canon.IsBoundaryParallel` is
`Manifold3.IsBoundaryParallel` with the product region closed in the 3-manifold. Only one property
of a properly embedded surface is used: its boundary consists of its points on the boundary of the
3-manifold. -/
theorem isBoundaryParallel_iff_isClosed_range (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hS : Subtype.val '' Canon.manifoldBoundary 2 S = S ∩ Canon.manifoldBoundary 3 M) :
    Canon.IsBoundaryParallel S ↔
      ∃ h : S × I → M, IsEmbedding h ∧ IsClosed (range h) ∧ (∀ s : S, h (s, 0) = s) ∧
        (∀ s : S, h (s, 1) ∈ TopManifold.boundary 3 M) ∧
        ∀ s : S, (s : M) ∈ TopManifold.boundary 3 M → ∀ t, h (s, t) ∈ TopManifold.boundary 3 M := by
  rw [TopManifold.boundary_eq_other_of_other hM]
  have key : ∀ s : S, (s : M) ∈ Canon.manifoldBoundary 3 M ↔ s ∈ Canon.manifoldBoundary 2 S :=
    fun s => by
      constructor
      · intro hs
        obtain ⟨s', hs', he⟩ := hS.symm.subset ⟨s.2, hs⟩
        rwa [← Subtype.ext he]
      · exact fun hs => (hS.subset ⟨s, hs, rfl⟩).2
  simp only [Canon.IsBoundaryParallel, isClosedEmbedding_iff, and_assoc, key]

/-- A properly embedded surface that satisfies `Canon.IsBoundaryParallel` satisfies
`Manifold3.IsBoundaryParallel`. -/
theorem isBoundaryParallel_of_other (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hS : Canon.IsProperlyEmbeddedSurface S) (h : Canon.IsBoundaryParallel S) :
    Manifold3.IsBoundaryParallel S := by
  obtain ⟨f, hf, -, h'⟩ := (isBoundaryParallel_iff_isClosed_range hM hS.boundary_eq).1 h
  exact ⟨f, hf, h'⟩

/-- **The two notions of a boundary-parallel surface agree**: a compact surface properly embedded
in a 3-manifold satisfies `Canon.IsBoundaryParallel` exactly when it satisfies
`Manifold3.IsBoundaryParallel`. -/
theorem isBoundaryParallel_iff (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hS : Canon.IsProperlyEmbeddedSurface S) (hc : IsCompact S) :
    Canon.IsBoundaryParallel S ↔ Manifold3.IsBoundaryParallel S := by
  refine ⟨isBoundaryParallel_of_other hM hS, fun h => ?_⟩
  obtain ⟨f, hf, h'⟩ := h
  have := hM.t2Space
  have : CompactSpace S := isCompact_iff_compactSpace.1 hc
  exact (isBoundaryParallel_iff_isClosed_range hM hS.boundary_eq).2
    ⟨f, hf, (isCompact_range hf.continuous).isClosed, h'⟩

/-! ### A non-compact surface on which the two notions differ -/

/-- The 3-manifold `[0, ∞) × T²`, whose boundary is the torus at level `0`. -/
abbrev TorusRay : Type := ℝ≥0 × Circle × Circle

/-- The graph over the torus minus the point `1` of the function `1 / dist(·, 1)`, which tends to
infinity at the missing point. -/
def puncturedGraph : Set TorusRay := {p | p.1 * nndist p.2 1 = 1}

/-- The graph lies over the complement of the point `1`. -/
theorem snd_ne_one {p : TorusRay} (hp : p ∈ puncturedGraph) : p.2 ≠ 1 := by
  intro h
  have h' : p.1 * nndist p.2 1 = 1 := hp
  simp [h] at h'

/-- Rescaling the heights of the points of the graph identifies its product with `[0, ∞)` with the
part of `[0, ∞) × T²` off the missing point. -/
noncomputable def rescale : puncturedGraph × ℝ≥0 ≃ₜ {p : TorusRay // p.2 ≠ 1} where
  toFun q := ⟨(q.2 * q.1.1.1, q.1.1.2), snd_ne_one (p := q.1.1) q.1.2⟩
  invFun p := (⟨((nndist p.1.2 1)⁻¹, p.1.2),
    inv_mul_cancel₀ (nndist_eq_zero.not.2 p.2)⟩, p.1.1 * nndist p.1.2 1)
  left_inv := by
    rintro ⟨⟨⟨a, x⟩, hx⟩, b⟩
    have hx' : a * nndist x 1 = 1 := hx
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
    · exact inv_eq_of_mul_eq_one_left hx'
    · change b * a * nndist x 1 = b
      rw [mul_assoc, hx', mul_one]
  right_inv := by
    rintro ⟨⟨a, x⟩, hx⟩
    have h0 : nndist x 1 ≠ 0 := nndist_eq_zero.not.2 hx
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact mul_inv_cancel_right₀ h0 a
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : ∀ p : {p : TorusRay // p.2 ≠ 1}, nndist p.1.2 1 ≠ 0 :=
      fun p => nndist_eq_zero.not.2 p.2
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (Continuous.inv₀ (by fun_prop) h).prodMk (by fun_prop)

/-- The graph projects homeomorphically to the torus minus the point `1`. -/
noncomputable def project : puncturedGraph ≃ₜ {x : Circle × Circle // x ≠ 1} where
  toFun s := ⟨s.1.2, snd_ne_one (p := s.1) s.2⟩
  invFun x := ⟨((nndist x.1 1)⁻¹, x.1), inv_mul_cancel₀ (nndist_eq_zero.not.2 x.2)⟩
  left_inv s := Subtype.ext (Prod.ext (inv_eq_of_mul_eq_one_left s.2) rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : ∀ x : {x : Circle × Circle // x ≠ 1}, nndist x.1 1 ≠ 0 :=
      fun x => nndist_eq_zero.not.2 x.2
    refine Continuous.subtype_mk ?_ _
    exact (Continuous.inv₀ (by fun_prop) h).prodMk (by fun_prop)

/-- Rescaling the heights of the points of the graph embeds its product with `[0, ∞)` in
`[0, ∞) × T²` as an open subset. -/
theorem isOpenEmbedding_rescale :
    IsOpenEmbedding fun q : puncturedGraph × ℝ≥0 => (rescale q : TorusRay) :=
  (isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal.comp
    rescale.isOpenEmbedding

/-- The boundary of the ray is its end point. -/
theorem boundary_ray : TopManifold.boundary 1 ℝ≥0 = {0} := by
  rw [← TopManifold.preimage_boundary Manifold.halfLineHomeomorph, TopManifold.boundary_halfSpace]
  ext t
  change max (t : ℝ) 0 = 0 ↔ t = 0
  simp

/-- `[0, ∞) × T²` is a 3-manifold. -/
theorem isTopologicalManifold_torusRay : TopManifold.IsTopologicalManifold 3 TorusRay :=
  TopManifold.IsTopologicalManifold.prod (k := 1) (m := 2)
    (TopManifold.isTopologicalManifold_halfSpace.of_homeomorph
      Manifold.halfLineHomeomorph.symm) TopManifold.exists_chart_circle_prod_circle

/-- The boundary of `[0, ∞) × T²` is the torus at level `0`. -/
theorem boundary_torusRay : TopManifold.boundary 3 TorusRay = {p | p.1 = 0} := by
  ext ⟨t, x⟩
  refine (TopManifold.mem_boundary_prod_iff (k := 1) (m := 2) (y := t) (x := x)
    ?_ (TopManifold.exists_chart_circle_prod_circle x)).trans ?_
  · exact ⟨Manifold.halfLineHomeomorph.toOpenPartialHomeomorph, mem_univ t⟩
  · rw [boundary_ray]
    rfl

/-- The graph does not meet the boundary of `[0, ∞) × T²`. -/
theorem notMem_boundary_of_mem {p : TorusRay} (hp : p ∈ puncturedGraph) :
    p ∉ TopManifold.boundary 3 TorusRay := by
  rw [boundary_torusRay]
  exact left_ne_zero_of_mul_eq_one hp

/-- The graph is a 2-manifold. -/
theorem isTopologicalManifold_puncturedGraph :
    TopManifold.IsTopologicalManifold 2 puncturedGraph :=
  (TopManifold.isTopologicalManifold_torus.of_isOpen isOpen_ne).of_homeomorph project.symm

/-- The graph has no boundary. -/
theorem boundary_puncturedGraph : TopManifold.boundary 2 puncturedGraph = ∅ := by
  have h : IsOpenEmbedding fun s : puncturedGraph => (project s : Circle × Circle) :=
    isOpen_ne.isOpenEmbedding_subtypeVal.comp project.isOpenEmbedding
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have h' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) h s).2 hs
  rwa [TopManifold.boundary_eq_empty_of_forall_exists_chart
    TopManifold.exists_chart_circle_prod_circle] at h'

/-- The open interval `(-1, 1)` embeds in `[0, ∞)` by `t ↦ 1 + t` as an open subset. -/
theorem isOpenEmbedding_one_add :
    IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Real.toNNReal (1 + t) := by
  have hcoe : ∀ t : Ioo (-1 : ℝ) 1, (Real.toNNReal (1 + t) : ℝ) = 1 + t :=
    fun t => Real.coe_toNNReal _ (by linarith [t.2.1])
  refine ⟨IsEmbedding.of_comp (by fun_prop) NNReal.continuous_coe ?_, ?_⟩
  · rw [show (NNReal.toReal ∘ fun t : Ioo (-1 : ℝ) 1 => Real.toNNReal (1 + t)) =
      fun t : Ioo (-1 : ℝ) 1 => 1 + (t : ℝ) from funext hcoe]
    exact (Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal
  · have h : (range fun t : Ioo (-1 : ℝ) 1 => Real.toNNReal (1 + t)) = Ioo (0 : ℝ≥0) 2 := by
      refine Subset.antisymm ?_ fun a ha => ?_
      · rintro _ ⟨t, rfl⟩
        rw [mem_Ioo, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hcoe]
        exact ⟨by linarith [t.2.1, NNReal.coe_zero], by linarith [t.2.2, NNReal.coe_ofNat 2]⟩
      · rw [mem_Ioo, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at ha
        exact ⟨⟨a - 1, by linarith [ha.1, NNReal.coe_zero],
          by linarith [ha.2, NNReal.coe_ofNat 2]⟩, by simp⟩
    rw [h]
    exact isOpen_Ioo

/-- The graph is a surface properly embedded in `[0, ∞) × T²`. -/
theorem isProperlyEmbeddedSurface_puncturedGraph :
    Canon.IsProperlyEmbeddedSurface puncturedGraph where
  isClosed := isClosed_eq (by fun_prop) continuous_const
  isSurface := isTopologicalManifold_puncturedGraph.toOther
  boundary_eq := by
    rw [← isTopologicalManifold_puncturedGraph.boundary_eq_other, boundary_puncturedGraph,
      ← isTopologicalManifold_torusRay.boundary_eq_other, image_empty, eq_comm,
      ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun _ => notMem_boundary_of_mem
  isLocallyBicollared := fun x => by
    refine ⟨univ, isOpen_univ, mem_univ x,
      fun q => rescale (q.1.1, Real.toNNReal (1 + q.2)), ?_, fun u => ?_⟩
    · exact isOpenEmbedding_rescale.comp
        (isOpen_univ.isOpenEmbedding_subtypeVal.prodMap isOpenEmbedding_one_add)
    · simp [rescale]

/-- The graph can be pushed into the boundary of `[0, ∞) × T²`. -/
theorem isBoundaryParallel_puncturedGraph : Manifold3.IsBoundaryParallel puncturedGraph := by
  refine ⟨fun q => rescale (q.1, toNNReal (σ q.2)), ?_, fun s => ?_, fun s => ?_,
    fun s hs => (notMem_boundary_of_mem s.2 hs).elim⟩
  · have h : IsEmbedding fun t : I => toNNReal (σ t) :=
      (IsEmbedding.of_comp toNNReal_continuous NNReal.continuous_coe IsEmbedding.subtypeVal).comp
        symmHomeomorph.isEmbedding
    exact isOpenEmbedding_rescale.isEmbedding.comp (IsEmbedding.id.prodMap h)
  · simp [rescale]
  · rw [boundary_torusRay]
    simp [rescale]

/-- No closed product region leads from the graph into the boundary of `[0, ∞) × T²`: the
boundary is compact, so the far end of the region, a copy of the graph, would be compact. -/
theorem not_other_isBoundaryParallel_puncturedGraph :
    ¬ Canon.IsBoundaryParallel puncturedGraph := by
  rintro ⟨h, hh, -, h1, -⟩
  have hb : IsCompact (Canon.manifoldBoundary 3 TorusRay) := by
    rw [← isTopologicalManifold_torusRay.boundary_eq_other, boundary_torusRay]
    convert (isCompact_singleton (x := (0 : ℝ≥0))).prod (isCompact_univ (X := Circle × Circle))
    ext p
    simp
  have hc : IsCompact (h ⁻¹' Canon.manifoldBoundary 3 TorusRay) := hh.isCompact_preimage hb
  have hu : IsCompact (univ : Set puncturedGraph) := by
    have h' : IsClosed {q : puncturedGraph × I | q.2 = 1} :=
      isClosed_eq continuous_snd continuous_const
    convert (hc.inter_right h').image continuous_fst
    refine (eq_univ_of_forall fun s => ?_).symm
    exact ⟨(s, 1), ⟨h1 s, rfl⟩, rfl⟩
  have : CompactSpace puncturedGraph := ⟨hu⟩
  have hp : IsCompact {x : Circle × Circle | x ≠ 1} :=
    isCompact_iff_compactSpace.2 project.compactSpace
  have : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self 1⟩
  have huniv : {x : Circle × Circle | x ≠ 1} = univ :=
    IsClopen.eq_univ ⟨hp.isClosed, isOpen_ne⟩ (exists_ne 1)
  exact huniv.symm.subset (mem_univ 1) rfl

/-- **For non-compact surfaces the two notions differ**: some surface properly embedded in a
3-manifold satisfies `Manifold3.IsBoundaryParallel` but not `Canon.IsBoundaryParallel`. -/
theorem exists_isBoundaryParallel_not_other :
    ∃ S : Set TorusRay, Canon.IsTopologicalManifoldWithBoundary 3 TorusRay ∧
      Canon.IsProperlyEmbeddedSurface S ∧ Manifold3.IsBoundaryParallel S ∧
        ¬ Canon.IsBoundaryParallel S :=
  ⟨puncturedGraph, isTopologicalManifold_torusRay.toOther,
    isProperlyEmbeddedSurface_puncturedGraph, isBoundaryParallel_puncturedGraph,
    not_other_isBoundaryParallel_puncturedGraph⟩

end Published.Links.BoundaryParallel
