/-
A dual graph with a full twist in one of its ribbons is no dual graph.
-/
import Canon.Lemmas.FurtherNotions.DualGraph.Duality
import Canon.Lemmas.FurtherNotions.DualGraph.FullTwist

/-!
# Dual graphs with a twisted ribbon

A full twist of a ribbon changes neither the curves nor the coupons of a graph in a bordism, but a
dual graph of a triangulation is no longer dual: on the part of the ribbon inside a tetrahedron its
framing is prescribed up to small changes.

## Main results

* `FurtherNotions.DualGraph.exists_not_isDualGraph_twist`: every ribbon of a dual graph has a place
  where a full twist makes it no dual graph.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DefectTQFT

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

/-- The quarters of a tetrahedron that the lines of a dual graph cross are disjoint. -/
theorem isTowardsFace_injective {ε : ℤˣ} {i j : Fin 4} {x : Fin 4 → ℝ} {v v' : ℝ}
    (hx : ∑ i, x i = 1) (hi : SpecialOrbifoldDatum.IsTowardsFace ε i x v)
    (hj : SpecialOrbifoldDatum.IsTowardsFace ε j x v') : i = j := by
  rw [Fin.sum_univ_four] at hx
  obtain ⟨h1, h2, -⟩ := hi
  obtain ⟨h3, h4, -⟩ := hj
  by_contra hij
  fin_cases i <;> fin_cases j <;> simp [Fin.rev] at h1 h2 h3 h4 hij <;> linarith

/-- Coordinates are not negative. -/
theorem coordinates_nonneg {M : Type} [TopologicalSpace M] (T : TriangulationB M) (x : M)
    (v : Fin T.numVertices) : 0 ≤ coordinates T x v := by
  obtain ⟨f, -, hf⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact hf.1.1 v

/-- The coordinates of a point of a tetrahedron add up to one. -/
theorem sum_coordinates {M : Type} [TopologicalSpace M] {T : TriangulationB M} {x : M}
    {s : T.Simplex 3} (hx : x ∈ T.simplex s.1) : ∑ j, coordinates T x (s.vertex j) = 1 := by
  obtain ⟨f, -, hf⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  refine Eq.trans ?_ hf.1.2
  rw [← Finset.sum_image (f := coordinates T x) (s := Finset.univ) (g := s.vertex)
    fun _ _ _ _ e => s.vertex.injective e]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => mem_simplex_iff.1 hx v fun hvs => ?_
  exact hv (by simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hvs)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}

/-- A ribbon of a dual graph crosses a tetrahedron in one of the quarters and is framed there by the
sheets. -/
theorem exists_isFramedBySheets (hG : D.IsDualGraph t G) (h : G.nhd.Nonempty)
    {r : Fin G.diagram.graph.ribbons} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand r u ∈ openCube) {s : t.toTriangulation.Simplex 3}
    (hs : ∀ j, 0 < D.localCoord t G h s j (G.diagram.strand r u)) :
    ∃ i v p, SpecialOrbifoldDatum.IsTowardsFace (t.sign s) i
        (fun j => D.localCoord t G h s j (G.diagram.strand r u)) v ∧
      SpecialOrbifoldDatum.IsFramedBySheets (t.sign s) i p
        (outward (G.diagram.graph.dir r) • SpecialOrbifoldDatum.coordVelocity (D.localCoord t G h s)
          (G.diagram.strand r u) (deriv (G.diagram.strand r) u))
        (SpecialOrbifoldDatum.coordVelocity (D.localCoord t G h s) (G.diagram.strand r u)
          (G.diagram.framing r u)) := by
  obtain ⟨ribbonAt, couponAt, -, -, -, -, -, -, hstar, hline⟩ := hG
  have hm := mem_simplex_of_pos s hs
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (t := ribbonAt r) (s := s) fun v hv => by
    by_contra hn
    exact ((hstar h r u hu hc).1 v hv).ne' (mem_simplex_iff.1 hm v hn)
  obtain ⟨h1, -, h3⟩ := hline h r s i hi u ⟨hu, hc, hm⟩
  exact ⟨i, _, _, h1, h3 fun j _ => hs j⟩

/-- A ribbon of a dual graph has a point inside a tetrahedron. -/
theorem exists_localCoord_pos (hG : D.IsDualGraph t G) (h : G.nhd.Nonempty)
    (r : Fin G.diagram.graph.ribbons) : ∃ u ∈ Ioo (0 : ℝ) 1, ∃ s : t.toTriangulation.Simplex 3,
      ∀ j, 0 < D.localCoord t G h s j (G.diagram.strand r u) := by
  obtain ⟨ribbonAt, couponAt, -, -, -, -, -, -, hstar, hline⟩ := hG
  have hc : ∀ u ∈ Ioo (0 : ℝ) 1, G.diagram.strand r u ∈ openCube := fun u hu =>
    G.diagram.strand_mem_openCube r u (Ioo_subset_Icc_self hu) fun e _ he => by
      cases e <;> simp [level, he] at hu
  have hu : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨-, s, hrs, hs⟩ := hstar h r _ (Ioo_subset_Icc_self hu) (hc _ hu)
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hrs
  -- the coordinate that vanishes on the triangle is not constant along the ribbon
  obtain ⟨u, hu, hus, h0⟩ : ∃ u ∈ Ioo (0 : ℝ) 1,
      G.chart h (G.diagram.strand r u) ∈ t.toTriangulation.simplex s.1 ∧
        D.localCoord t G h s i (G.diagram.strand r u) ≠ 0 := by
    by_contra! hn
    obtain ⟨⟨-, -, hv⟩, -⟩ := hline h r s i hi _ ⟨Ioo_subset_Icc_self hu, hc _ hu, hs⟩
    let P : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand r u ∈ openCube ∧
      G.chart h (G.diagram.strand r u) ∈ t.toTriangulation.simplex s.1}
    have hz : (fun u => D.localCoord t G h s i (G.diagram.strand r u)) =ᶠ[𝓝[P] (1 / 2)]
        fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu.1 hu.2)] with
        v hv hv' using hn v hv' hv.2.2
    have h0 := (hz.derivWithin_eq (hn _ hu hs)).trans (congrFun (derivWithin_fun_const P (0 : ℝ)) _)
    refine hv.ne' ?_
    erw [h0]
    simp
  refine ⟨u, hu, s, fun j => ?_⟩
  obtain rfl | hj := eq_or_ne j i
  · exact lt_of_le_of_ne (coordinates_nonneg _ _ _) h0.symm
  · refine (hstar h r u (Ioo_subset_Icc_self hu) (hc u hu)).1 _ (hi ▸ ?_)
    exact Finset.mem_erase.2 ⟨fun e => hj (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩

/-- No ribbon of a dual graph is an annulus. -/
theorem annular_eq_false (hG : D.IsDualGraph t G) (r : Fin G.diagram.graph.ribbons) :
    G.diagram.graph.annular r = false := by
  have hc : G.diagram.strand r (1 / 2) ∈ openCube :=
    G.diagram.strand_mem_openCube r _ (by norm_num) fun e _ he => by
      cases e <;> norm_num [level] at he
  have hn : G.diagram.strand r (1 / 2) ∈ G.nhd := G.support_subset_nhd
    ⟨Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ (by norm_num)⟩), hc⟩
  obtain ⟨ribbonAt, couponAt, -, -, -, -, hlegs, -, hstar, -⟩ := hG
  obtain ⟨-, s, hs, -⟩ := hstar ⟨_, hn⟩ r _ (by norm_num) hc
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hs
  obtain ⟨top, ht⟩ : ∃ top, i ∈ SpecialOrbifoldDatum.legFaces (t.sign s) top := by
    unfold SpecialOrbifoldDatum.legFaces
    by_cases h : t.sign s = 1 <;> fin_cases i <;> simp [h]
  have h := (hlegs (couponAt.symm s) top).1
  rw [Equiv.apply_symm_apply] at h
  obtain ⟨b, hb, he⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem ht)
  obtain rfl := ribbonAt.injective (he.trans hi)
  by_contra ha
  exact G.diagram.graph.annular_not_leg _ _ _ _ (by simpa using ha) hb

/-- **The framing of a dual graph cannot be turned freely**: every ribbon has a place where a full
twist makes the graph no dual graph. -/
theorem exists_not_isDualGraph_twist (hG : D.IsDualGraph t G) (r : Fin G.diagram.graph.ribbons) :
    ∃ (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) (hr : G.diagram.graph.annular r = false),
      ¬ D.IsDualGraph t { G with
        diagram := twistDiagram G.diagram r hr ha hab hb
        support_subset_nhd := G.support_subset_nhd } := by
  have hc : ∀ u ∈ Ioo (0 : ℝ) 1, G.diagram.strand r u ∈ openCube := fun u hu =>
    G.diagram.strand_mem_openCube r u (Ioo_subset_Icc_self hu) fun e _ he => by
      cases e <;> simp [level, he] at hu
  have hn : ∀ u ∈ Ioo (0 : ℝ) 1, G.diagram.strand r u ∈ G.nhd := fun u hu => G.support_subset_nhd
    ⟨Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ (Ioo_subset_Icc_self hu)⟩), hc u hu⟩
  have h : G.nhd.Nonempty := ⟨_, hn (1 / 2) (by norm_num)⟩
  obtain ⟨u, hu, s, hs⟩ := exists_localCoord_pos hG h r
  obtain ⟨a, b, ha, hab, hb, hu2⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (a + b) / 2 = u := by
    have := lt_min hu.1 (sub_pos.2 hu.2)
    exact ⟨u - min u (1 - u) / 2, u + min u (1 - u) / 2, by linarith [min_le_left u (1 - u)],
      by linarith, by linarith [min_le_right u (1 - u)], by ring⟩
  refine ⟨a, b, ha, hab, hb, annular_eq_false hG r, fun hG' => ?_⟩
  obtain ⟨i, v, p, h1, h2, -⟩ := exists_isFramedBySheets hG h (Ioo_subset_Icc_self hu) (hc u hu) hs
  obtain ⟨i', v', p', h1', h2', -⟩ := exists_isFramedBySheets hG' h (r := r)
    (Ioo_subset_Icc_self hu) (hc u hu) hs
  obtain rfl := isTowardsFace_injective (sum_coordinates (mem_simplex_of_pos s hs)) h1 h1'
  have hneg (δ q f : ℝ × ℝ × ℝ) : det3 δ q (-f) = -det3 δ q f := by
    simp only [det3, Prod.fst_neg, Prod.snd_neg]
    ring
  have hf : (twistDiagram G.diagram r (annular_eq_false hG r) ha hab hb).framing r u =
      -G.diagram.framing r u :=
    (congrFun (Function.update_self ..) u).trans (by rw [← hu2, turnedFraming_middle hab])
  have hv : SpecialOrbifoldDatum.coordVelocity (D.localCoord t G h s) (G.diagram.strand r u)
      ((twistDiagram G.diagram r (annular_eq_false hG r) ha hab hb).framing r u) =
      -SpecialOrbifoldDatum.coordVelocity (D.localCoord t G h s) (G.diagram.strand r u)
        (G.diagram.framing r u) := by
    rw [hf]
    simp only [SpecialOrbifoldDatum.coordVelocity, map_neg]
    rfl
  change 0 < _ * det3 _ _ (SpecialOrbifoldDatum.coordVelocity (D.localCoord t G h s)
    (G.diagram.strand r u) _) at h2'
  rw [hv, hneg, mul_neg, Left.neg_pos_iff] at h2'
  exact lt_asymm h2 h2'

end FurtherNotions.DualGraph
