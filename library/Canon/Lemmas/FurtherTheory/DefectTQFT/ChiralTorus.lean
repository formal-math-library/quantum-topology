import Canon.Lemmas.DefectTQFT.HQFT.GradedLines
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheory.DefectTQFT.ChiralTorus.Complex
import Canon.Lemmas.HQFT.StateSum.FrameSigns

/-!
# The three-torus as a chiral cobordism between empty surfaces

The torus `ℝ³ / ℤ³`, cut into 27 cubes and each of them into six tetrahedra, has a state sum that
is not real: with the graded lines of the group `(ℤ / n)³`, twisted by the cocycle
`exp (2 π i a₀ b₁ c₂ / n)`, and on every edge the one of its holonomy, only one tetrahedron
contributes, and it does so with its sign.

* `FurtherTheory.TorusCobordism.xCobordism`: the torus as an X-cobordism from the empty surface to
  itself.
* `FurtherTheory.TorusCobordism.exists_orientation`: its orientation gives signs to the tetrahedra.
* `FurtherTheory.TorusCobordism.sign_corner`: the sign of the tetrahedron `{0, 18, 24, 26}`.
* `FurtherTheory.TorusCobordism.relativeStateSum_torus`: the state sum.
-/

open CategoryTheory AlgebraicTopology HQFT DefectTQFT DefectTQFT.SphereCobordism TensorCat
open AbstractSimplicialComplex groupCohomology TorusKuhn Manifold.FlatTorus
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace FurtherTheory.TorusCobordism

/-! ### The torus -/

/-- The 3-torus charted over the half-space. -/
abbrev Torus : Type :=
  Manifold.OverHalfSpace 3 (Manifold.FlatTorus 3)

/-- The standard orientation of the torus, on the charts over the half-space. -/
def orientation : Manifold.Orientation (𝓡∂ 3) Torus :=
  Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3)

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The torus with the constant map, a cobordism from the empty surface to itself. -/
def xCobordism : XCobordism.{0} X x 2 where
  W := Torus
  orientation := ofOrientation orientation
  base₀ := emptySurface
  base₁ := emptySurface
  incl₀ e := isEmptyElim e
  incl₁ e := isEmptyElim e
  isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ e := isEmptyElim e
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    rw [Set.range_eq_empty, Set.union_empty]
    exact (ModelWithCorners.Boundaryless.boundary_eq_empty).symm
  orientation₀ e := isEmptyElim e
  orientation₁ e := isEmptyElim e
  charMap := ContinuousMap.const _ x
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ e := isEmptyElim e

/-! ### The triangulation and its signs -/

/-- The flat torus cut into cubes and these into tetrahedra. -/
abbrev flatTriangulation : TriangulationB (Manifold.FlatTorus 3) :=
  .ofHomeomorph (complex 3) (homeomorph 3)

/-- The triangulation of the torus charted over the half-space. -/
def triangulation : TriangulationB Torus :=
  flatTriangulation.mapHomeomorph (Manifold.ModelChange.homeomorph _ _ _)

/-- The triangulation of the flat torus is of class `C¹`. -/
theorem isOfClass_flatTriangulation : flatTriangulation.IsOfClass (𝓡 3) 1 :=
  ⟨le_rfl, fun _ hs => homeomorph_smooth 1 hs⟩

/-- The triangulation of the torus is of class `C¹`. -/
theorem isOfClass_triangulation : triangulation.IsOfClass (𝓡∂ 3) 1 :=
  isOfClass_flatTriangulation.map_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞)

/-- The weights of the levels of a vertex. -/
theorem weight_single (k : Fin (3 ^ 3)) (j i : Fin 3) :
    weight (Pi.single k 1) j i = if level k j = i then 1 else 0 := by
  unfold weight
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, ite_self])
    fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same]

/-- The vertices of the corner: the tetrahedron of the last cube that goes back through the walls
of the last coordinate, then of the middle one, then of the first one. -/
def cornerVertex : Fin 4 → Fin (3 ^ 3) :=
  ![0, 18, 24, 26]

theorem level_cornerVertex :
    ∀ i j, level (cornerVertex i) j = if (i : ℕ) + j < 3 then 0 else 2 := by
  decide +kernel

theorem exists_cornerVertex_eq : ∀ i, ∃ S, cornerVertex i = cubeVertex (fun _ => 2) S := by
  decide +kernel

theorem chain_cornerVertex : ∀ S T, cubeVertex (fun _ => 2) S ∈ Finset.univ.image cornerVertex →
    cubeVertex (fun _ => 2) T ∈ Finset.univ.image cornerVertex → S ⊆ T ∨ T ⊆ S := by
  decide +kernel

/-- The corner lies in the last cube. -/
theorem isCubePoint_corner {w : Fin (3 ^ 3) → ℝ}
    (hw : ∀ k, k ∉ Finset.univ.image cornerVertex → w k = 0) : IsCubePoint (fun _ => 2) w := by
  refine ⟨fun k hk => ?_, fun S T hS hT => chain_cornerVertex S T ?_ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (not_imp_comm.1 (hw k) hk)
    exact exists_cornerVertex_eq i
  · exact not_imp_comm.1 (hw _) hS
  · exact not_imp_comm.1 (hw _) hT

theorem image_cornerVertex_mem : Finset.univ.image cornerVertex ∈ (complex 3).faces :=
  ⟨⟨0, by decide⟩, fun _ => 2, fun k hk => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    exact exists_cornerVertex_eq i, chain_cornerVertex⟩

/-- The corner of the triangulated torus. -/
def corner : triangulation.Simplex 3 :=
  ⟨Finset.univ.image cornerVertex, image_cornerVertex_mem, rfl⟩

theorem vertex_eq_cornerVertex {s : flatTriangulation.Simplex 3}
    (hs : s.1 = Finset.univ.image cornerVertex) (i : Fin 4) : s.vertex i = cornerVertex i :=
  TriangulationB.Simplex.vertex_eq_of_strictMono s cornerVertex
    (show ∀ i j, i < j → cornerVertex i < cornerVertex j by decide)
    (fun i => hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) i

/-- The corner is the tetrahedron with the vertices 0, 18, 24 and 26. -/
theorem eq_corner_iff (t : triangulation.Simplex 3) : t = corner ↔
    t.vertex 0 = (0 : Fin (3 ^ 3)) ∧ t.vertex 1 = (18 : Fin (3 ^ 3)) ∧
      t.vertex 2 = (24 : Fin (3 ^ 3)) ∧ t.vertex 3 = (26 : Fin (3 ^ 3)) := by
  have h : t = corner ↔ ∀ i, t.vertex i = cornerVertex i :=
    ⟨fun h => vertex_eq_cornerVertex (congrArg Subtype.val h), fun h => Subtype.ext
      ((Finset.image_orderEmbOfFin_univ t.1 t.2.2).symm.trans (Finset.image_congr fun i _ => h i))⟩
  rw [h, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

open Classical in
/-- Of all tetrahedra, the corner alone has edges in a row that cross the three walls. -/
theorem crossing_mul_vertex (t : triangulation.Simplex 3) :
    crossing 0 (t.vertex 2) (t.vertex 3) * crossing 1 (t.vertex 1) (t.vertex 2) *
      crossing 2 (t.vertex 0) (t.vertex 1) = if t = corner then -1 else 0 := by
  have h := crossing_mul t.2.1 (t.vertex_mem 0) (t.vertex_mem 1) (t.vertex_mem 2) (t.vertex_mem 3)
    (t.vertex.strictMono (by decide)) (t.vertex.strictMono (by decide))
    (t.vertex.strictMono (by decide))
  by_cases ht : t = corner
  · exact h.trans ((if_pos ((eq_corner_iff t).1 ht)).trans (if_pos ht).symm)
  · exact h.trans ((if_neg (mt (eq_corner_iff t).2 ht)).trans (if_neg ht).symm)

/-- The sign of a tetrahedron is that of the determinant of its edges at the first vertex, in the
coordinates of its cube. -/
theorem sign_mul_det_pos {ε : flatTriangulation.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle (Manifold.FlatTorus.orientation 3)
      (flatTriangulation.signedChain ε)) (s : flatTriangulation.Simplex 3) {b : Fin 3 → Fin 3}
    (hb : ∀ w : Fin (3 ^ 3) → ℝ, (∀ k, k ∉ s.1 → w k = 0) → IsCubePoint b w)
    (hdet : (Matrix.of fun i (j : Fin 3) => cubeLinear b
      (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i).det ≠ 0) :
    0 < ((ε s : ℤˣ) : ℝ) * (Matrix.of fun i (j : Fin 3) => cubeLinear b
      (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i).det := by
  have h := isOfClass_flatTriangulation.sign_mul_det_pos
    (ofOrientation (Manifold.FlatTorus.orientation 3)) (ε := ε)
    (by rwa [toOrientation_ofOrientation]) s (b := stdSimplex.barycenter)
    (fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (G := fun y => extChartAt (𝓡 3) (s.toSingular stdSimplex.barycenter) (proj (cubeAffine b y)))
    (L := cubeLinear b) (fun y hy => congrArg _ (toTorus_eq y (hb _ hy.2)).symm) ?_ hdet
  · rwa [show (ofOrientation (Manifold.FlatTorus.orientation 3)).sign _ = 1 from
      if_pos (Module.Basis.orientation_reindex _ _).symm, mul_one] at h
  · set y₀ := (stdSimplex.map s.vertex stdSimplex.barycenter : Fin (3 ^ 3) → ℝ)
    have hy₀ : y₀ ∈ closedFace s.1 :=
      map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
    have hp : s.toSingular stdSimplex.barycenter = proj (cubeAffine b y₀) :=
      toTorus_eq ⟨y₀, _⟩ (hb _ hy₀.2)
    have h1 := eventually_extChartAt_proj (s.toSingular stdSimplex.barycenter)
      (w₀ := cubeAffine b y₀) (by rw [← hp]; exact mem_extChartAt_source _)
    have h2 := hasFDerivAt_cubeAffine b y₀
    exact ((h2.add_const _).congr_of_eventuallyEq
      (h2.continuousAt.eventually h1)).hasFDerivWithinAt

/-- In the flat torus the corner is positive. -/
theorem flat_sign_corner {ε : flatTriangulation.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle (Manifold.FlatTorus.orientation 3)
      (flatTriangulation.signedChain ε)) {s : flatTriangulation.Simplex 3}
    (hs : s.1 = Finset.univ.image cornerVertex) : ε s = 1 := by
  have hL : (Matrix.of fun i (j : Fin 3) => cubeLinear (fun _ => 2)
      (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i).det = 1 / 27 := by
    have h (i j : Fin 3) : cubeLinear (fun _ => 2)
        (Pi.single (s.vertex j.succ) 1 - Pi.single (s.vertex 0) 1) i =
          if (i : ℕ) + j < 2 then 0 else -(1 / 3) := by
      rw [map_sub, PiLp.sub_apply, cubeLinear_apply, cubeLinear_apply, weight_single,
        weight_single, vertex_eq_cornerVertex hs, vertex_eq_cornerVertex hs, level_cornerVertex,
        level_cornerVertex]
      fin_cases i <;> fin_cases j <;> simp
    simp only [Matrix.det_fin_three, Matrix.of_apply, h]
    norm_num
  have h := sign_mul_det_pos hε s (fun w hw => isCubePoint_corner (hs ▸ hw))
    (by rw [hL]; norm_num)
  rw [hL] at h
  rcases Int.units_eq_one_or (ε s) with he | he
  · exact he
  · rw [he] at h
    norm_num at h

/-- **The corner is positive** in the orientation of the torus. -/
theorem sign_corner {ε : triangulation.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle (xCobordism x).orientation.toOrientation
      (triangulation.signedChain ε)) : ε corner = 1 := by
  have h : Manifold.IsFundamentalCycle orientation (triangulation.signedChain ε) :=
    toOrientation_ofOrientation orientation ▸ hε
  obtain ⟨ε₀, hε₀⟩ := isOfClass_flatTriangulation.exists_signedChain_isFundamentalCycle
    (Manifold.FlatTorus.orientation 3) finrank_euclideanSpace_fin
  rw [← flat_sign_corner hε₀ (s := corner) rfl]
  exact isOfClass_flatTriangulation.sign_eq_of_injective isOfClass_triangulation hε₀ h
    (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) 1).contMDiff
    (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) 1).injective
    (fun m _ => Manifold.ModelChange.preserves_equiv _ _ _ m) fun _ => rfl

/-- The orientation of the torus comes from one of its triangulation. -/
theorem exists_orientation : ∃ oT : triangulation.Orientation 3,
    Manifold.IsFundamentalCycle (xCobordism x).orientation.toOrientation
      (triangulation.signedChain oT.sign) := by
  obtain ⟨oT, hoT⟩ := isOfClass_triangulation.exists_orientation_isFundamental orientation
    finrank_euclideanSpace_fin
  refine ⟨oT, ?_⟩
  show Manifold.IsFundamentalCycle (ofOrientation orientation).toOrientation oT.singularChain
  rw [toOrientation_ofOrientation]
  exact oT.isFundamentalCycle_singularChain_iff.2 hoT

/-! ### The state sum -/

variable (n : ℕ)

/-- The holonomy modulo `n`, along an edge, of the covering of the torus by `ℝ³`: the walls that
the edge crosses. -/
def holonomy (e : triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    Multiplicative (Fin 3 → ZMod n) :=
  .ofAdd fun j => (crossing j e.1.1 e.1.2 : ZMod n)

theorem holonomy_edge (t : triangulation.Simplex 3) {i j : Fin 4} (h : i < j) :
    holonomy n (triangulation.ordEdgeEquiv.symm (t.edge i j h)) =
      .ofAdd fun l => (crossing l (t.vertex i) (t.vertex j) : ZMod n) :=
  congrArg (holonomy n) (triangulation.ordEdgeEquiv.symm_apply_eq.2 (Subtype.ext rfl :
    t.edge i j h = triangulation.ordEdgeEquiv
      ⟨(t.vertex i, t.vertex j), t.vertex.strictMono h, (t.edge i j h).2.1⟩))

/-- The holonomies multiply along the triangles. -/
theorem isFlat_holonomy (t : triangulation.Simplex 3) :
    t.IsFlat ((fun e => (holonomy n e)⁻¹) ∘ triangulation.ordEdgeEquiv.symm) := by
  have h {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
      (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge i j hij)))⁻¹ *
        (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge j k hjk)))⁻¹ =
      (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge i k (hij.trans hjk))))⁻¹ := by
    rw [← mul_inv, holonomy_edge, holonomy_edge, holonomy_edge, ← ofAdd_add]
    refine congrArg (fun x => (Multiplicative.ofAdd x)⁻¹) (funext fun l => ?_)
    rw [Pi.add_apply, ← Int.cast_add, crossing_add t.2.1 (t.vertex_mem i) (t.vertex_mem j)
      (t.vertex_mem k) (t.vertex.strictMono hij) (t.vertex.strictMono hjk)]
  exact ⟨h _ _, h _ _, h _ _, h _ _⟩

variable [NeZero n]

/-- The 3-cocycle `(a, b, c) ↦ exp (2 π i a₀ b₁ c₂ / n)` of the group `(ℤ / n)³`. -/
def cocycle : mulCocycles₃ (Multiplicative (Fin 3 → ZMod n)) ℂˣ :=
  mulCocycles₃.ofCircle (fun a b c => ZMod.toCircle (a.toAdd 0 * b.toAdd 1 * c.toAdd 2))
    fun a b c d => by
      simp only [← AddChar.map_add_eq_mul, toAdd_mul, Pi.add_apply]
      congr 1
      ring

/-- **The state sum of the chiral torus.**  With the lines of the holonomies on the edges it is
`exp (2 π i / n)` or its inverse, by the sign of the corner, times the weight of the 27 vertices. -/
theorem relativeStateSum_torus (oT : triangulation.Orientation 3)
    (J₁ : Finset (Σ _ : Multiplicative (Fin 3 → ZMod n), Fin 1))
    (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0))
    (A₀ : K₀.OrdEdge → Finset (Σ _ : Multiplicative (Fin 3 → ZMod n), Fin 1))
    (A₁ : K₁.OrdEdge → Finset (Σ _ : Multiplicative (Fin 3 → ZMod n), Fin 1))
    (ι₀ ι₁ : Fin 0 → Fin triangulation.numVertices)
    (c₀ : Colouring ℂ (gradedLines ℂ (cocycle n)) K₀ A₀)
    (c₁ : Colouring ℂ (gradedLines ℂ (cocycle n)) K₁ A₁) :
    relativeStateSum ℂ (gradedLines ℂ (cocycle n)) J₁
        triangulation.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk (holonomy n e), sigma_mk_injective⟩)
        oT.positiveOrderings K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim ℂ (gradedLines ℂ (cocycle n)) J₁)⁻¹ ^ 27 *
        ((ZMod.toCircle (1 : ZMod n) ^ ((oT.sign corner : ℤˣ) : ℤ) : Circle) : ℂ) := by
  have h := relativeStateSum_lines isSingularManifold oT (θ := cocycle n) J₁
    (fun e => (holonomy n e)⁻¹) K₀ K₁ A₀ A₁ ι₀ ι₁ c₀ c₁
  simp only [inv_inv] at h
  rw [h]
  refine congrArg₂ (· * ·) rfl ?_
  classical
  have hterm (t : triangulation.Simplex 3) : (cocycle n).1
      (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge 2 3 (by decide))))
      (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge 1 2 (by decide))))
      (holonomy n (triangulation.ordEdgeEquiv.symm (t.edge 0 1 (by decide)))) =
        Circle.toUnits (if t = corner then (ZMod.toCircle (1 : ZMod n))⁻¹ else 1) := by
    rw [holonomy_edge, holonomy_edge, holonomy_edge]
    refine congrArg Circle.toUnits ?_
    simp only [toAdd_ofAdd, ← Int.cast_mul, crossing_mul_vertex]
    split_ifs <;> simp [AddChar.map_neg_eq_inv]
  rw [finprod_eq_single _ corner fun t ht => ?_]
  · rw [if_pos (isFlat_holonomy n _), hterm, if_pos rfl, map_inv, inv_zpow', neg_neg, ← map_zpow]
    rfl
  · rw [if_pos (isFlat_holonomy n t), hterm, if_neg ht, map_one, one_zpow, Units.val_one]

end FurtherTheory.TorusCobordism
