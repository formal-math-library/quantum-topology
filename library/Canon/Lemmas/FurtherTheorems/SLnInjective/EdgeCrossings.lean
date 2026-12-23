/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeWindow

/-!
# Straight crossings of a web with the edges

A web which crosses every interior edge in straight strands at different places of the port is
transverse to the interior edges.

## Main definitions and results

* `FurtherTheorems.SLnInjective.CrossesSide`: a web crosses a side in a number of straight strands.
* `FurtherTheorems.SLnInjective.CrossesSide.ncard_eq`: the number of points on the side.
* `FurtherTheorems.SLnInjective.isTransverse_of_crossesSide`: transversality.
* `FurtherTheorems.SLnInjective.HasInteriorPorts.crossesSide`: webs in standard position.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n}

/-- The web `W` crosses the side `k` of the face `f` in `N` straight strands at different places of
the port. -/
structure CrossesSide (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (W : FramedWeb (𝓡∂ 2) S n)
    (f : F) (k : Fin 3) (N : ℕ) : Prop where
  /-- There is no vertex on the side. -/
  vertices : ∀ p ∈ W.vertices, p.1 ∉ lam.edgeSet (lam.side f k)
  /-- The points on the side. -/
  frames : ∃ (a : Fin N → ℝ) (b : Fin N → Bool), Injective a ∧ (∀ j, |a j| ≤ 1 / 4) ∧
    W.frames ∩ {x | x.1.1 ∈ lam.edgeSet (lam.side f k)} =
      tangentPairMap (thickChart (κ f) (ε f)) ''
        ⋃ j, upRay !₂[0, portPlace k + a j, 0] (dirSign (b j) • !₂[1, 0, 0])

/-- A ray is not empty. -/
theorem upRay_nonempty (p d : EuclideanSpace ℝ (Fin 3)) : (upRay p d).Nonempty :=
  ⟨_, 1, 1, 0, one_pos, one_pos, rfl⟩

namespace CrossesSide

variable {f : F} {k : Fin 3} {N : ℕ} (h : CrossesSide lam κ ε W f k N)
include h

/-- The points of the web on the side. -/
theorem exists_points : ∃ a : Fin N → ℝ, Injective a ∧ (∀ j, |a j| ≤ 1 / 4) ∧
    {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)} =
      range fun j => (κ f !₂[0, portPlace k + a j], ε f k * a j) := by
  obtain ⟨a, b, ha, hk, hf⟩ := h.frames
  refine ⟨a, ha, hk, ?_⟩
  have ht : ∀ j, thickChart (κ f) (ε f) !₂[0, portPlace k + a j, 0] =
      (κ f !₂[0, portPlace k + a j], ε f k * a j) := fun j =>
    Prod.ext rfl ((zero_add _).trans (heightTilt_port_of_le (ε f) k (hk j)))
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    obtain ⟨y, hy, rfl⟩ := hf.subset ⟨hx, hz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact ⟨j, (ht j).symm.trans (congrArg (thickChart (κ f) (ε f)) (fst_of_mem_upRay hj).symm)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := upRay_nonempty !₂[0, portPlace k + a j, 0] (dirSign (b j) • !₂[1, 0, 0])
    have hx := hf.symm.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨j, hy⟩))
    have he : (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f)) y).1 =
        (κ f !₂[0, portPlace k + a j], ε f k * a j) :=
      (congrArg (thickChart (κ f) (ε f)) (fst_of_mem_upRay hy)).trans (ht j)
    exact ⟨⟨_, hx.1, he⟩, (congrArg Prod.fst he).subst (motive := (· ∈ lam.edgeSet _)) hx.2⟩

/-- The number of points on the side. -/
theorem ncard_eq (hk : IsFaceCharts o lam κ) :
    {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard = N := by
  obtain ⟨a, ha, ha', he⟩ := h.exists_points
  have hm : ∀ j, (!₂[0, portPlace k + a j] : EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ |p 1 - portPlace k| < 1 / 2} := fun j =>
    ⟨le_rfl, by simpa using (ha' j).trans_lt (by norm_num)⟩
  rw [he, ← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i j hij
  have h1 := hk.injOn_port f k (hm i) (hm j) (congrArg Prod.fst hij)
  exact ha (add_left_cancel (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1))

/-- Only the points of the web on the side matter. -/
theorem congr (hv : ∀ p ∈ W'.vertices, p.1 ∈ lam.edgeSet (lam.side f k) → p ∈ W.vertices)
    (hf : W'.frames ∩ {x | x.1.1 ∈ lam.edgeSet (lam.side f k)} =
      W.frames ∩ {x | x.1.1 ∈ lam.edgeSet (lam.side f k)}) : CrossesSide lam κ ε W' f k N where
  vertices p hp hpe := h.vertices p (hv p hp hpe) hpe
  frames := hf ▸ h.frames

end CrossesSide

/-- The oriented framed points of a strand which crosses an edge are transverse to it. -/
theorem IsFaceCharts.transverse_of_mem_upRay (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    {d : EuclideanSpace ℝ (Fin 3)} (hd : d 0 ≠ 0) {y : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hy : y ∈ upRay !₂[0, portPlace k + s, 0] d)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x = tangentPairMap (thickChart (κ f) (ε f)) y) :
    ∃ U ∈ 𝓝 x.1.1, ∃ φ : S → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ U ∧
      lam.interiorEdgeSet ∩ U = {z ∈ U | φ z = 0} ∧
      mfderiv (𝓡∂ 2) 𝓘(ℝ) φ x.1.1 (show EuclideanSpace ℝ (Fin 2) × ℝ from x.2.1).1 ≠ 0 ∧
      ∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) x.2.2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from x.2.1) +
          ((0 : EuclideanSpace ℝ (Fin 2)), r)) := by
  subst hx
  obtain ⟨a, b, c, ha, hb', rfl⟩ := hy
  obtain ⟨U, hU, φ, hφ, hAU, hκ⟩ := hk.exists_distance hb
  set P : EuclideanSpace ℝ (Fin 3) := !₂[0, portPlace k + s, 0] with hP
  have hloc : ∀ᶠ q in 𝓝 P, (thickChart (κ f) (ε f) q).1 ∈ U ∧
      φ (thickChart (κ f) (ε f) q).1 = q 0 := by
    have h0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0) P := by fun_prop
    have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1 - portPlace k) P := by fun_prop
    filter_upwards [h0.preimage_mem_nhds (Ioo_mem_nhds (a := -(1 / 2)) (b := 1 / 2)
      (by simp [hP]) (by simp [hP])), h1.preimage_mem_nhds (Ioo_mem_nhds (a := -(1 / 2))
      (b := 1 / 2) (by simpa [hP] using hs.1) (by simpa [hP] using hs.2))] with q hq0 hq1
    exact hκ !₂[q 0, q 1] hq0 hq1
  obtain ⟨hPU, -⟩ := hloc.self_of_nhds
  have hsm : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) !₂[P 0, P 1] := (hk.interior_port f k hb s hs).1
  have hψ := ((contMDiffAt_thickChart (ε := ε f) hsm).mdifferentiableAt (by simp)).hasMFDerivAt
  have hφP := ((hφ.contMDiffAt (hU.mem_nhds hPU)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hφP.comp P ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
    (thickChart (κ f) (ε f) P)).comp P hψ)
  have hproj : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun q : EuclideanSpace ℝ (Fin 3) => q 0) P
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
  have heq := hasMFDerivAt_unique hcomp (hproj.congr_of_eventuallyEq (hloc.mono fun q hq => hq.2))
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (a • d)) heq
  have hne : (a • d : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := mul_ne_zero ha.ne' hd
  refine ⟨U, hU.mem_nhds hPU, φ, hφ, hAU, fun h0 => hne (hval.symm.trans h0), c / a, b, hb', ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f)) P
  have hup : L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (0, 1) := mfderiv_thickChart_up hsm
  show L (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • d) =
    (c / a) • L (a • d) + ((0 : EuclideanSpace ℝ (Fin 2)), b)
  rw [map_add, L.map_smul b, L.map_smul c d, L.map_smul a d, smul_smul,
    div_mul_cancel₀ c ha.ne', add_comm, hup]
  simp

/-- **Webs with straight crossings are transverse to the edges.** -/
theorem isTransverse_of_crossesSide (hk : IsFaceCharts o lam κ) (hε : ∀ f k, ε f k ≠ 0)
    (h : ∀ e, ¬ lam.IsBoundaryEdge e → ∃ f k N, lam.side f k = e ∧ CrossesSide lam κ ε W f k N) :
    W.IsTransverse lam.interiorEdgeSet := by
  refine isTransverse_of_frames lam.disjoint_interiorEdgeSet_boundary (fun p hp hpA => ?_)
    (fun x hx hxA => ?_) fun p hp q hq hpA hqA hpq hz => ?_
  · obtain ⟨⟨e, he⟩, hpe⟩ := mem_iUnion.1 hpA
    obtain ⟨f, k, N, rfl, hf⟩ := h e he
    exact hf.vertices p hp hpe
  · obtain ⟨⟨e, he⟩, hpe⟩ := mem_iUnion.1 hxA
    obtain ⟨f, k, N, rfl, hf⟩ := h e he
    obtain ⟨a, b, -, ha, hfr⟩ := hf.frames
    obtain ⟨y, hy, rfl⟩ := hfr.subset ⟨hx, hpe⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    refine hk.transverse_of_mem_upRay he (abs_lt.1 ((ha j).trans_lt (by norm_num))) ?_ hj rfl
    cases b j <;> simp [dirSign]
  · obtain ⟨⟨e, he⟩, hpe⟩ := mem_iUnion.1 hpA
    have hqe := mem_edgeSet_of_connectedComponentIn he hpe hqA hpq
    obtain ⟨f, k, N, rfl, hf⟩ := h e he
    obtain ⟨a, -, -, hpt⟩ := hf.exists_points
    obtain ⟨i, rfl⟩ := hpt.subset ⟨hp, hpe⟩
    obtain ⟨j, rfl⟩ := hpt.subset ⟨hq, hqe⟩
    dsimp only
    rw [mul_left_cancel₀ (hε f k) hz]

namespace HasInteriorPorts

variable {δ : ℝ} (hk : IsFaceCharts o lam κ) (h : HasInteriorPorts lam κ ε w δ W) {f : F}
  {k : Fin 3} (hb : ¬ lam.IsBoundaryEdge (lam.side f k))
include hk h hb

/-- The points of the web on an interior side are at the port. -/
theorem exists_eq_port {p : S × ℝ} (hp : p ∈ W.carrier) (hpe : p.1 ∈ lam.edgeSet (lam.side f k)) :
    ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), p.1 = κ f !₂[0, portPlace k + s] := by
  obtain ⟨g, l, -, s, hs, he⟩ := h.crossings p hp (mem_iUnion.2 ⟨⟨_, hb⟩, hpe⟩)
  have hs' : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  by_cases hne : (g, l) = (f, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    exact ⟨s, hs, he⟩
  · refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, he.trans ?_⟩
    have hside : lam.side g l = lam.side f k := by_contra fun hne' => disjoint_left.1
      (lam.edgeSet_disjoint hne') (he ▸ hk.apply_mem_edgeSet g l hs') hpe
    have h1 := hk.glued g l f k hne hside 0 (by norm_num) s hs'
    rwa [neg_zero, sub_eq_add_neg] at h1

/-- **A web in standard position crosses the interior edges in straight strands.** -/
theorem crossesSide (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    CrossesSide lam κ ε W f k (w f k).length := by
  have hpic := h.picture f k hb
  have hmem : ∀ p ∈ W.carrier, p.1 ∈ lam.edgeSet (lam.side f k) →
      p ∈ thickChart (κ f) (ε f) '' {p | !₂[p 0, p 1] ∈ portWindow k δ} := by
    intro p hp hpe
    obtain ⟨s, hs, hps⟩ := h.exists_eq_port hk hb hp hpe
    exact ⟨!₂[0, portPlace k + s, p.2 - heightTilt (ε f) (portPlace k + s)],
      ⟨by simpa using hδ, by simpa using abs_lt.2 hs⟩, Prod.ext hps.symm (by simp [thickChart])⟩
  refine ⟨fun p hp hpe => ?_, fun j => strandPos _ j / 4, (w f k).get, fun i j hij =>
    strandPos_injective _ (by linarith [show strandPos _ i / 4 = strandPos _ j / 4 from hij]),
    abs_strandPos_div_le, ?_⟩
  · have h1 := hpic.2.1.subset ⟨hp, hmem p (W.vertices_subset_carrier hp) hpe⟩
    rw [empty_inter, image_empty] at h1
    exact h1
  · ext x
    constructor
    · rintro ⟨hx, hxe⟩
      obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hpic.1.subset ⟨hx, hmem x.1 (mem_image_of_mem _ hx) hxe⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [oriented_upLine] at hj
      obtain ⟨t, ht⟩ := mem_iUnion.1 hj
      have hyW : !₂[y.1 0, y.1 1] ∈ edgeWindow k :=
        Or.inr ⟨lt_trans hyB.1 hδ', lt_trans hyB.2 (by norm_num)⟩
      have h0 : y.1 0 = 0 := ((hk.mem_edgeSet_iff hb hyW).1 hxe).1
      rw [fst_of_mem_upRay ht] at h0
      obtain rfl : t = 0 := h0
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨j, ht⟩)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      have hy1 := fst_of_mem_upRay hj
      have hyB : !₂[y.1 0, y.1 1] ∈ portWindow k δ := by
        rw [hy1]
        exact ⟨by simpa using hδ, by simpa using (abs_strandPos_div_le j).trans_lt (by norm_num)⟩
      refine ⟨(hpic.1.symm.subset ⟨y, ⟨mem_iUnion.2 ⟨j, ?_⟩, hyB⟩, rfl⟩).1, ?_⟩
      · rw [oriented_upLine]
        exact mem_iUnion.2 ⟨0, hj⟩
      · exact (hk.mem_edgeSet_iff hb (Or.inr ⟨lt_trans hyB.1 hδ', lt_trans hyB.2 (by norm_num)⟩)).2
          ⟨by rw [hy1]; rfl, rfl⟩

end HasInteriorPorts

end FurtherTheorems.SLnInjective
