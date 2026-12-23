/-
Where the ribbons along the dual of a triangulation end.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.RibbonEnds
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Rectangle
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.CoordinateDeriv

/-!
# Where the ribbons along the dual of a triangulation end

At the point dual to a triangle of an end of a triangulated bordism only the line dual to this
triangle ends: the end of a ribbon is the centre of a triangle and on the line of the ribbon, which
meets the triangles of a tetrahedron in one centre only.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.line_eq_of_endsAt_in`,
  `FurtherTheorems.GeneralisedOrbifolds.line_eq_of_endsAt_out`: the lines that end at a point.
-/

open scoped Manifold Topology
open BordismB CategoryTheory MonoidalCategory Set Filter Function DGGPR DefectTQFT RibbonGraphB
open Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- On the line to a face of a tetrahedron only its end is the centre of a face. -/
theorem eq_of_inCube_eq_legCurve {ε : ℤˣ} {r d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) {i i₀ : Fin 4}
    (h : inCube ε (fun j => if j = i₀ then 0 else 1 / 3) =
      legCurve r (-inCube ε (Pi.single i 1)) d) : i₀ = i := by
  have h0 := Real.smoothTransition.nonneg (d / r - 3)
  have h1 := Real.smoothTransition.le_one (d / r - 3)
  have e1 := congrArg (fun z => z.1) h
  have e3 := congrArg (fun z => z.2.2) h
  simp only [inCube, legCurve] at e1 e3
  generalize Real.smoothTransition (d / r - 3) = μ at e1 e3 h0 h1
  have hμ : μ * d = 1 → μ = 1 := fun h => le_antisymm h1 (h ▸ mul_le_of_le_one_right h0 hd.2)
  have hμd : 0 ≤ μ * d := mul_nonneg h0 hd.1
  by_contra hne
  fin_cases i₀ <;> fin_cases i <;> first | exact hne rfl | simp at e1 e3
  all_goals first
    | linarith
    | obtain rfl := hμ (by linarith)
      linarith

/-- The coordinates of the centre of a triangle. -/
theorem coordinates_triangleLine_zero {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (f : T.Simplex 2) (v : Fin T.numVertices) :
    coordinates T (triangleLine f 0) v = if v ∈ f.1 then 1 / 3 else 0 := by
  have h : ∀ x, coordinates T (f.toSingular x) = (stdSimplex.map f.vertex x).1 := fun x =>
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  rw [triangleLine, h]
  split_ifs with hv
  · obtain ⟨j, rfl⟩ : ∃ j, f.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    refine (map_vertex_apply f _ j).trans ?_
    fin_cases j <;> norm_num
  · exact map_vertex_apply_of_notMem f _ hv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {G : CobordismGraph W}

/-- A ribbon that runs in a closed set ends at a point of it. -/
theorem EndsAt.mem_of_isClosed {F : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} (hc : Continuous c) (hinj : Injective c)
    {top : Bool} {p : MarkedPoint C F} {ρ : Fin G.diagram.graph.ribbons} (hρ : EndsAt G ρ c top p)
    {K : Set W.carrier} (hK : IsClosed K)
    (h : ∀ h, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
      G.chart h (G.diagram.strand ρ u) ∈ K) : c (halfLineMk 0, p.pt) ∈ K := by
  obtain ⟨a, ha, e, he, hne, hp⟩ := hρ
  have hcube : ∀ u ∈ Ioo (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube := fun u hu =>
    G.diagram.strand_mem_openCube ρ u (Ioo_subset_Icc_self hu) fun e _ h => by
      cases e <;> norm_num [level] at h <;> norm_num [h] at hu
  let l : Filter (ℝ × ℝ × ℝ) := map (G.diagram.strand ρ) (𝓝[Ioo 0 1] (level e))
  have : (𝓝[Ioo (0 : ℝ) 1] (level e)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ioo zero_ne_one]
    exact Diagram.level_mem e)
  have hl : l ≤ 𝓝 (a.1.1, a.1.2, level top) := he ▸
    ((G.diagram.strand_contDiff ρ).continuous.tendsto (level e)).mono_left nhdsWithin_le_nhds
  have hlD : l ≤ 𝓟 (G.diagram.support ∩ openCube) := le_principal_iff.2 <| mem_map.2 <|
    mem_of_superset self_mem_nhdsWithin fun u hu =>
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, u, Ioo_subset_Icc_self hu, rfl⟩), hcube u hu⟩
  obtain ⟨x, hxK, hx⟩ := hK.isCompact.exists_clusterPt (f := map (G.chart hne) l) <|
    le_principal_iff.2 <| mem_map.2 <| mem_map.2 <| mem_of_superset self_mem_nhdsWithin fun u hu =>
      h hne u (Ioo_subset_Icc_self hu) (hcube u hu)
  have : (l ⊓ comap (G.chart hne) (𝓝 x)).NeBot := neBot_inf_comap_iff_map.2 (by rwa [inf_comm])
  exact hp.eq_of_tendsto hc hinj G.diagram ha (l := l ⊓ comap (G.chart hne) (𝓝 x))
    (inf_le_left.trans hl) (inf_le_left.trans hlD) (tendsto_comap.mono_left inf_le_right) ▸ hxK

variable {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3}

/-- A ribbon along the dual of a triangulation that ends at the centre of a triangle of an end is on
the line of this triangle. -/
theorem line_eq_of_endsAt (hG : IsAlongDual t G line point)
    {F : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation F}
    {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hι : StrictMono ι) {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} (hc : Continuous c)
    (hinj : Injective c)
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = c (halfLineMk 0, σ.toTriangulation.toHomeomorph y))
    {s : σ.toTriangulation.Simplex 2} {f : t.toTriangulation.Simplex 2} (hf : f.1 = s.1.image ι)
    {ρ : Fin G.diagram.graph.ribbons} {top : Bool} {p : MarkedPoint C F} (h : EndsAt G ρ c top p)
    (hp : p.pt = triangleLine s 0) : line ρ = f := by
  obtain ⟨φ, r, -, hφ, hr, -, -, hstrand⟩ := hG
  set T := TriangulationB.ofHomeomorph t.toTriangulation.complex φ
  let K : Set W.carrier := ⋃ q : {q : t.toTriangulation.Simplex 3 × Fin 4 // q.1.face q.2 = line ρ},
    T.simplex q.1.1.1 ∩ (fun x => inCube (t.sign q.1.1) fun j =>
      coordinates T x (q.1.1.vertex j)) ⁻¹'
        (legCurve r (-inCube (t.sign q.1.1) (Pi.single q.1.2 1)) '' Icc (2 * r) 1)
  have hK : IsClosed K := by
    refine isClosed_iUnion_of_finite fun q => IsClosed.inter ?_
      ((isCompact_Icc.image ?_).isClosed.preimage ?_)
    · rw [show T.simplex q.1.1.1 = coordinates T ⁻¹' AbstractSimplicialComplex.closedFace q.1.1.1
        from Set.ext fun _ => FieldTheoryResults.Orbifold.mem_simplex_iff]
      exact (AbstractSimplicialComplex.isClosed_closedFace _).preimage
        FieldTheoryResults.Orbifold.continuous_coordinates
    · have h := Real.smoothTransition.continuous
      unfold legCurve
      fun_prop
    · have h : ∀ j, Continuous fun x => coordinates T x (q.1.1.vertex j) := fun j =>
        (continuous_apply _).comp FieldTheoryResults.Orbifold.continuous_coordinates
      unfold inCube
      fun_prop
  have hmem := h.mem_of_isClosed hc hinj hK fun h u hu hcube => by
    obtain ⟨s, i, hi, h1, ⟨d, hd, h2⟩, -⟩ := hstrand h ρ u hu hcube
    exact mem_iUnion.2 ⟨⟨(s, i), hi⟩, h1, d, hd, h2.symm⟩
  obtain ⟨⟨⟨q, i⟩, hi⟩, h1, d, hd, h2⟩ := mem_iUnion.1 hmem
  have hv : ∀ j, f.vertex j = ι (s.vertex j) := fun j =>
    (congrFun (Finset.orderEmbOfFin_unique f.2.2 (f := ι ∘ s.vertex) (fun j => hf ▸
      Finset.mem_image_of_mem ι (Finset.orderEmbOfFin_mem _ _ j)) (hι.comp s.vertex.strictMono))
        j).symm
  have e : c (halfLineMk 0, p.pt) = triangleLine (T := T) f 0 := by
    rw [hp]
    refine (happly _ _ fun v => ?_).symm.trans (hφ f _ ?_).symm
    · show (stdSimplex.map f.vertex _ : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (stdSimplex.map s.vertex _ : Fin σ.toTriangulation.numVertices → ℝ) v
      rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_congr (Finset.filter_congr fun j _ => by simp [hv, hι.injective.eq_iff])
        fun _ _ => rfl
    · exact AbstractSimplicialComplex.map_mem_closedFace f.vertex
        (fun j => Finset.orderEmbOfFin_mem _ _ j) _
  have hcoord : ∀ v, coordinates T (c (halfLineMk 0, p.pt)) v = if v ∈ f.1 then 1 / 3 else 0 :=
    e ▸ coordinates_triangleLine_zero (T := T) f
  have hsub : f.1 ⊆ q.1 := fun v hv => by
    by_contra hvq
    have h := (FieldTheoryResults.Orbifold.mem_simplex_iff.1 h1).2 v hvq
    rw [hcoord, if_pos hv] at h
    norm_num at h
  obtain ⟨i₀, rfl⟩ := TriangulationB.Simplex.exists_face_eq hsub
  have h3 : (fun j => coordinates T (c (halfLineMk 0, p.pt)) (q.vertex j)) =
      fun j => if j = i₀ then 0 else 1 / 3 := funext fun j => by
    have h : q.vertex j ∈ (q.face i₀).1 ↔ j ≠ i₀ := Finset.mem_erase.trans
      ((and_iff_left (Finset.orderEmbOfFin_mem _ _ j)).trans q.vertex.injective.ne_iff)
    rw [hcoord, if_congr h rfl rfl, ite_not]
  rw [← hi, eq_of_inCube_eq_legCurve ⟨by linarith [hr.1, hd.1], hd.2⟩ ((congrArg _ h3).symm.trans
    h2.symm)]

/-- **Where a line begins**: at the point dual to a triangle of the incoming end only the line of
this triangle begins. -/
theorem line_eq_of_endsAt_in (hG : IsAlongDual t G line point) {s : τ.toTriangulation.Simplex 2}
    {f : t.toTriangulation.Simplex 2} (hf : f.1 = s.1.image t.inVertex)
    {ρ : Fin G.diagram.graph.ribbons} {p : MarkedPoint C S.surface}
    (h : EndsAt G ρ W.inCollar false p) (hp : p.pt = triangleLine s 0) : line ρ = f :=
  line_eq_of_endsAt hG t.strictMono_inVertex W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    W.injective_inCollar (fun y y' => t.inVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl))
    hf h hp

/-- **Where a line ends**: at the point dual to a triangle of the outgoing end only the line of this
triangle ends. -/
theorem line_eq_of_endsAt_out (hG : IsAlongDual t G line point) {s : τ'.toTriangulation.Simplex 2}
    {f : t.toTriangulation.Simplex 2} (hf : f.1 = s.1.image t.outVertex)
    {ρ : Fin G.diagram.graph.ribbons} {p : MarkedPoint C S'.surface}
    (h : EndsAt G ρ W.outCollar true p) (hp : p.pt = triangleLine s 0) : line ρ = f :=
  line_eq_of_endsAt hG t.strictMono_outVertex W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    W.injective_outCollar (fun y y' => t.outVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl))
    hf h hp

end FurtherTheorems.GeneralisedOrbifolds

end
