/-
Cut-open surfaces of a region are unique over the polyhedron.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SurfaceBoundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Mathlib.Topology.ExtendFrom

/-!
# Uniqueness of the cut-open surface

A cut-open surface of a set `D` of disc points is a compact PL surface with a locally injective
PL map that takes the interior bijectively onto `D` and the boundary off the disc points.  Its
interior is homeomorphic to `D`, and the homeomorphism between the interiors of two of them
extends to the boundaries, since a boundary point has small connected interiors around it and the
fibres are finite.

## Main results

* `HandleCalculus.LineField.IsCutSurface.exists_map_over`: two cut-open surfaces of `D` are
  carried onto each other over the polyhedron, boundary to boundary.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace HandleCalculus.LineField

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {V' : Type w} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [DecidableEq V']
  {X D : Set E} {C : SimplicialComplex ℝ V} {f : V → E}
  {C' : SimplicialComplex ℝ V'} {f' : V' → E}

/-- A compact PL surface `C` with a locally injective PL map to `X`, the interior going
bijectively onto `D` and the boundary off the disc points: a cut-open surface of `D`. -/
structure IsCutSurface (X D : Set E) (C : SimplicialComplex ℝ V) (f : V → E) : Prop where
  manifold : C.IsCombinatorialManifoldWithBoundary 2
  isPL : C.IsPLMap fun y => f y
  immersive : ∀ y ∈ C.space, ∃ N ∈ 𝓝[C.space] y, InjOn f N
  interior : BijOn f (C.space \ (C.boundary 2).space) D
  boundary : MapsTo f (C.boundary 2).space (X \ discPoints X)

namespace IsCutSurface

omit [DecidableEq V] in
/-- The boundary of a surface lies in it. -/
theorem boundary_subset : (C.boundary 2).space ⊆ C.space := fun y hy => by
  obtain ⟨r, hr, hyr⟩ := mem_space_iff.1 hy
  exact mem_space_iff.2 ⟨r, hr.1, hyr⟩

/-- A cut-open surface is compact. -/
theorem isCompact_space (h : IsCutSurface X D C f) : IsCompact C.space :=
  h.manifold.1.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Its map is continuous. -/
theorem continuousOn (h : IsCutSurface X D C f) : ContinuousOn f C.space :=
  continuousOn_iff_continuous_domRestrict.2 h.isPL.continuous

/-- A point over a disc point of `D` is interior. -/
theorem notMem_boundary (h : IsCutSurface X D C f) (hD : D ⊆ discPoints X) {y : V}
    (hy : f y ∈ D) : y ∉ (C.boundary 2).space := fun hb => (h.boundary hb).2 (hD hy)

/-- A point over a point outside `D` is on the boundary. -/
theorem mem_boundary (h : IsCutSurface X D C f) {y : V} (hy : y ∈ C.space) (hD : f y ∉ D) :
    y ∈ (C.boundary 2).space :=
  by_contra fun hb => hD (h.interior.mapsTo ⟨hy, hb⟩)

/-- The fibres are finite. -/
theorem finite_fibre (h : IsCutSurface X D C f) (p : E) : (C.space ∩ f ⁻¹' {p}).Finite := by
  choose! N hN hinj using h.immersive
  obtain ⟨t, ht, hcov⟩ := h.isCompact_space.elim_nhdsWithin_subcover N hN
  refine (t.finite_toSet.biUnion (t := fun x => {y | y ∈ N x ∧ f y = p}) fun x hx =>
    Subsingleton.finite fun a ha b hb => hinj x (ht x hx) ha.1 hb.1 (ha.2.trans hb.2.symm)).subset ?_
  rintro y ⟨hy, hyp⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact mem_biUnion hx ⟨hyx, hyp⟩

/-- The inverse of the map on the interior is continuous on `D`. -/
theorem continuousOn_inverse (h : IsCutSurface X D C f) (hD : D ⊆ discPoints X) :
    ContinuousOn (Function.invFunOn f (C.space \ (C.boundary 2).space)) D := by
  intro q hq
  set g := Function.invFunOn f (C.space \ (C.boundary 2).space)
  have hg : ∀ p ∈ D, g p ∈ C.space \ (C.boundary 2).space ∧ f (g p) = p := fun p hp =>
    ⟨Function.invFunOn_mem (h.interior.surjOn hp), Function.invFunOn_eq (h.interior.surjOn hp)⟩
  refine h.isCompact_space.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun p hp => (hg p hp).1.1) fun y hy hcl => ?_
  have hne : (𝓝 y ⊓ map g (𝓝[D] q)).NeBot := hcl
  have hle : map g (𝓝[D] q) ≤ 𝓟 C.space :=
    le_principal_iff.2 (eventually_nhdsWithin_of_forall fun p hp => (hg p hp).1.1)
  have h1 : Tendsto f (𝓝 y ⊓ map g (𝓝[D] q)) (𝓝 (f y)) :=
    (h.continuousOn y hy).mono_left (inf_le_inf_left _ hle)
  have h2 : Tendsto f (map g (𝓝[D] q)) (𝓝 q) := by
    rw [tendsto_map'_iff]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun p hp => (hg p hp).2.symm)
  have hyq : f y = q := tendsto_nhds_unique h1 (h2.mono_left inf_le_right)
  exact h.interior.injOn ⟨hy, h.notMem_boundary hD (hyq ▸ hq)⟩ (hg q hq).1
    (hyq.trans (hg q hq).2.symm)

/-- Every point of the surface is a limit of interior points. -/
theorem subset_closure_interior (h : IsCutSurface X D C f) :
    C.space ⊆ closure (C.space \ (C.boundary 2).space) := fun y hy => by
  by_cases hb : y ∈ (C.boundary 2).space
  exacts [mem_closure_interior h.manifold hb, subset_closure ⟨hy, hb⟩]

/-- The map between interiors has a limit at each point of the surface. -/
theorem exists_limit (h : IsCutSurface X D C f) (h' : IsCutSurface X D C' f')
    (hD : D ⊆ discPoints X) {y : V} (hy : y ∈ C.space) :
    ∃ y' ∈ C'.space, Tendsto (Function.invFunOn f' (C'.space \ (C'.boundary 2).space) ∘ f)
      (𝓝[C.space \ (C.boundary 2).space] y) (𝓝 y') := by
  set g := Function.invFunOn f' (C'.space \ (C'.boundary 2).space)
  set I := C.space \ (C.boundary 2).space
  have hg : ∀ p ∈ D, g p ∈ C'.space \ (C'.boundary 2).space ∧ f' (g p) = p := fun p hp =>
    ⟨Function.invFunOn_mem (h'.interior.surjOn hp), Function.invFunOn_eq (h'.interior.surjOn hp)⟩
  have hcont : ContinuousOn (g ∘ f) I :=
    (h'.continuousOn_inverse hD).comp (h.continuousOn.mono sdiff_subset) h.interior.mapsTo
  by_cases hb : y ∈ (C.boundary 2).space
  swap
  · exact ⟨g (f y), (hg _ (h.interior.mapsTo ⟨hy, hb⟩)).1.1, hcont y ⟨hy, hb⟩⟩
  set F := C'.space ∩ f' ⁻¹' {f y}
  have hF : F.Finite := h'.finite_fibre (f y)
  obtain ⟨O, hO, hdisj⟩ := hF.t2_separation
  -- near the fibre
  set K := C'.space \ ⋃ z ∈ F, O z
  have hK : IsCompact K :=
    h'.isCompact_space.diff (isOpen_biUnion fun z _ => (hO z).2)
  have hKf : IsClosed (f' '' K) :=
    (hK.image_of_continuousOn (h'.continuousOn.mono sdiff_subset)).isClosed
  have hKy : f y ∉ f' '' K := by
    rintro ⟨z, hz, hzy⟩
    exact hz.2 (mem_biUnion (show z ∈ F from ⟨hz.1, hzy⟩) (hO z).1)
  obtain ⟨W, hW, hWV⟩ : ∃ W, IsOpen W ∧ y ∈ W ∧ MapsTo f (C.space ∩ W) (f' '' K)ᶜ := by
    obtain ⟨W, hW, hyW, hsub⟩ := mem_nhdsWithin.1
      (h.continuousOn y hy (hKf.isOpen_compl.mem_nhds hKy))
    exact ⟨W, hW, hyW, fun z hz => hsub ⟨hz.2, hz.1⟩⟩
  obtain ⟨U, hUo, hyU, hUW, hconn⟩ :=
    exists_nhds_isPreconnected_interior h.manifold hb (hW.mem_nhds hWV.1)
  set S := (g ∘ f) '' (I ∩ U)
  have hSconn : IsPreconnected S := hconn.image _ (hcont.mono inter_subset_left)
  have hScov : S ⊆ ⋃ z ∈ F, O z := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    obtain ⟨hm, he⟩ := hg _ (h.interior.mapsTo hz.1)
    exact hWV.2 ⟨hz.1.1, hUW hz.2⟩ ⟨g (f z), ⟨hm.1, hn⟩, he⟩
  obtain ⟨z₀, hz₀⟩ : (I ∩ U).Nonempty := by
    obtain ⟨z, hzU, hzI⟩ := mem_closure_iff.1 (h.subset_closure_interior hy) U hUo hyU
    exact ⟨z, hzI, hzU⟩
  obtain ⟨j, hjF, hj⟩ := mem_iUnion₂.1 (hScov ⟨z₀, hz₀, rfl⟩)
  have hSj : S ⊆ O j := by
    refine hSconn.subset_left_of_subset_union (hO j).2
      (isOpen_biUnion (s := F \ {j}) fun z _ => (hO z).2)
      (disjoint_iUnion₂_right.2 fun z hz => hdisj hjF hz.1 (Ne.symm hz.2)) ?_
      ⟨_, ⟨z₀, hz₀, rfl⟩, hj⟩
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hScov hz)
    by_cases hij : i = j
    exacts [.inl (hij ▸ hzi), .inr (mem_biUnion ⟨hi, hij⟩ hzi)]
  refine ⟨j, hjF.1, h'.isCompact_space.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun z hz => (hg _ (h.interior.mapsTo hz)).1.1)
    fun x hx hcl => ?_⟩
  have hle : map (g ∘ f) (𝓝[I] y) ≤ 𝓟 C'.space :=
    le_principal_iff.2 (eventually_nhdsWithin_of_forall fun z hz =>
      (hg _ (h.interior.mapsTo hz)).1.1)
  have hne : (𝓝 x ⊓ map (g ∘ f) (𝓝[I] y)).NeBot := hcl
  have h1 : Tendsto f' (𝓝 x ⊓ map (g ∘ f) (𝓝[I] y)) (𝓝 (f' x)) :=
    (h'.continuousOn x hx).mono_left (inf_le_inf_left _ hle)
  have h2 : Tendsto f' (map (g ∘ f) (𝓝[I] y)) (𝓝 (f y)) := by
    rw [tendsto_map'_iff]
    exact ((h.continuousOn y hy).mono_left (nhdsWithin_mono y sdiff_subset)).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (hg _ (h.interior.mapsTo hz)).2.symm)
  have hxF : x ∈ F := ⟨hx, tendsto_nhds_unique h1 (h2.mono_left inf_le_right)⟩
  by_contra hxj
  obtain ⟨z, hzO, hzS⟩ := inf_neBot_iff.1 hne ((hO x).2.mem_nhds (hO x).1)
    (image_mem_map (show I ∩ U ∈ 𝓝[I] y from inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hyU))))
  exact disjoint_left.1 (hdisj hxF hjF hxj) hzO (hSj hzS)

/-- The map between interiors extended to the surfaces. -/
def over (C : SimplicialComplex ℝ V) (f : V → E) (C' : SimplicialComplex ℝ V') (f' : V' → E) :
    V → V' :=
  extendFrom (C.space \ (C.boundary 2).space)
    (Function.invFunOn f' (C'.space \ (C'.boundary 2).space) ∘ f)

/-- The extension is continuous, lies over the polyhedron and is the map on the interior. -/
theorem over_spec (h : IsCutSurface X D C f) (h' : IsCutSurface X D C' f')
    (hD : D ⊆ discPoints X) :
    ContinuousOn (over C f C' f') C.space ∧ MapsTo (over C f C' f') C.space C'.space ∧
      EqOn (f' ∘ over C f C' f') f C.space ∧
      MapsTo (over C f C' f') (C.space \ (C.boundary 2).space)
        (C'.space \ (C'.boundary 2).space) := by
  set g := Function.invFunOn f' (C'.space \ (C'.boundary 2).space)
  have hg : ∀ p ∈ D, g p ∈ C'.space \ (C'.boundary 2).space ∧ f' (g p) = p := fun p hp =>
    ⟨Function.invFunOn_mem (h'.interior.surjOn hp), Function.invFunOn_eq (h'.interior.surjOn hp)⟩
  have hc : ContinuousOn (over C f C' f') C.space :=
    continuousOn_extendFrom h.subset_closure_interior fun y hy => by
      obtain ⟨y', -, hy'⟩ := exists_limit h h' hD hy
      exact ⟨y', hy'⟩
  have hin : EqOn (over C f C' f') (g ∘ f) (C.space \ (C.boundary 2).space) := fun y hy =>
    extendFrom_eq (subset_closure hy)
      ((h'.continuousOn_inverse hD).comp (h.continuousOn.mono sdiff_subset) h.interior.mapsTo y hy)
  have hmaps : MapsTo (over C f C' f') C.space C'.space := fun y hy => by
    obtain ⟨y', hy'C, hy'⟩ := exists_limit h h' hD hy
    rw [over, extendFrom_eq (h.subset_closure_interior hy) hy']
    exact hy'C
  refine ⟨hc, hmaps, ?_, fun y hy => hin hy ▸ (hg _ (h.interior.mapsTo hy)).1⟩
  refine EqOn.of_subset_closure (fun y hy => ?_) (h'.continuousOn.comp hc hmaps) h.continuousOn
    sdiff_subset h.subset_closure_interior
  simp only [Function.comp_apply, hin hy, (hg _ (h.interior.mapsTo hy)).2]

/-- Two cut-open surfaces of the same set of disc points are homeomorphic over the polyhedron,
boundary to boundary: there are maps inverse to each other, continuous on the surfaces. -/
theorem exists_map_over (h : IsCutSurface X D C f) (h' : IsCutSurface X D C' f')
    (hD : D ⊆ discPoints X) :
    ∃ (φ : V → V') (ψ : V' → V), ContinuousOn φ C.space ∧ ContinuousOn ψ C'.space ∧
      InvOn ψ φ C.space C'.space ∧ MapsTo φ C.space C'.space ∧ MapsTo ψ C'.space C.space ∧
      EqOn (f' ∘ φ) f C.space ∧
      ∀ y ∈ C.space, y ∈ (C.boundary 2).space ↔ φ y ∈ (C'.boundary 2).space := by
  obtain ⟨hc, hm, he, hi⟩ := over_spec h h' hD
  obtain ⟨hc', hm', he', hi'⟩ := over_spec h' h hD
  have key : ∀ y ∈ C.space \ (C.boundary 2).space,
      over C' f' C f (over C f C' f' y) = y := fun y hy =>
    h.interior.injOn (hi' (hi hy)) hy ((he' (hi hy).1).trans (he hy.1))
  have key' : ∀ y ∈ C'.space \ (C'.boundary 2).space,
      over C f C' f' (over C' f' C f y) = y := fun y hy =>
    h'.interior.injOn (hi (hi' hy)) hy ((he (hi' hy).1).trans (he' hy.1))
  have hl : EqOn (over C' f' C f ∘ over C f C' f') id C.space :=
    EqOn.of_subset_closure key (hc'.comp hc hm) continuousOn_id sdiff_subset
      h.subset_closure_interior
  have hr : EqOn (over C f C' f' ∘ over C' f' C f) id C'.space :=
    EqOn.of_subset_closure key' (hc.comp hc' hm') continuousOn_id sdiff_subset
      h'.subset_closure_interior
  refine ⟨_, _, hc, hc', ⟨hl, hr⟩, hm, hm', he, fun y hy => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · by_contra hn
    have := hi' ⟨hm hy, hn⟩
    rw [show over C' f' C f (over C f C' f' y) = y from hl hy] at this
    exact this.2 hb
  · by_contra hn
    exact (hi ⟨hy, hn⟩).2 hb

end IsCutSurface

end HandleCalculus.LineField

end
