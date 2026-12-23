/-
The data of a long neck on a triple of families of circles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedStructure
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# A long neck on a triple

Let the discs of three paths and the triangles of a family over the triangle be given on a triple of
families.  At a point that the discs of index at most one and the triangles of index at most zero
between selected generators meet in finitely many tuples, the triple is stabilised with three
circles of the torus.  On the model with the coordinate divided by `t ^ 20` there are paths and a
family that are the images of the products with the torus under one local diffeomorphism `Θ`, except
near marked points, one in each region of the torus off the puncture.

## Main definitions

* `FurtherProofs.NeckTriangles.IsLowDisc`, `FurtherProofs.NeckTriangles.IsLowTriangle`: the
  discs and triangles that are compared.
* `FurtherProofs.NeckTriangles.MarkedCircles`: three circles of the torus with marked points, and
  their triangles and discs `MarkedCircles.IsTriangle`, `MarkedCircles.IsDisc`.
* `FurtherProofs.NeckTriangles.NeckPoint`: the point and the crossing tuples.
* `FurtherProofs.NeckTriangles.TripleSetup`: the point and the circles.
* `FurtherProofs.NeckTriangles.IsNeckTriple`: the model with its structures.
* `FurtherProofs.NeckTriangles.TripleSetup.HasNeckTriples`: long necks exist.
* `FurtherProofs.NeckTriangles.TripleSetup.HasConfinedDiscs`,
  `FurtherProofs.NeckTriangles.TripleSetup.HasConfinedTriangles`: their discs and triangles lie
  in the image of `Θ`.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-! ### The discs and triangles -/

section Low

variable {N : ℕ} {D : MultiDiagram N}

/-- A non-constant disc of the path `P` of index at most `n` from a generator in `V` to one in
`W`. -/
def IsLowDisc (P : D.PathOn) {i j : Fin N} (V W : Set (D.Generator i j)) (n : ℤ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  (∃ z z', u z ≠ u z') ∧ ∃ x ∈ V, ∃ y ∈ W, ∃ (φ : D.DiscClass x y) (μ : ℤ),
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧ μ ≤ n ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        x.1 y.1 φ

/-- A triangle of the family `K` of index at most `n` at generators in `U`, `V` and `W`. -/
def IsLowTriangle (K : D.FamilyOn) {i j l : Fin N} (U : Set (D.Generator i j))
    (V : Set (D.Generator j l)) (W : Set (D.Generator i l)) (n : ℤ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∃ x ∈ U, ∃ y ∈ V, ∃ v ∈ W, ∃ (ψ : D.TriClass x y v) (μ : ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧ μ ≤ n ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ

end Low

/-! ### The torus -/

/-- Three circles of the torus near its cross, with finitely many marked points about which there
are discs off the circles, one at least in every region that does not meet the disc at the puncture.
The indices of the triangles and the discs off the puncture are functions of their corners. -/
structure MarkedCircles where
  /-- The circles. -/
  circle : Fin 3 → Circle → AngleTorus
  /-- They are a system of curves. -/
  isTorusSystem : IsTorusSystem circle
  /-- The number of marked points. -/
  size : ℕ
  /-- Points of the plane over the marked points. -/
  mark : Fin size → ℂ
  /-- The radius of discs about these points. -/
  radius : ℝ
  /-- It is positive. -/
  radius_pos : 0 < radius
  /-- The discs of twice the radius are near the cross. -/
  markDiscs_subset : markDiscs mark (2 * radius) ⊆ crossNbhd (1 / 2)
  /-- They are off the circles. -/
  markDiscs_disjoint : ∀ i, Disjoint (markDiscs mark (2 * radius)) (range (circle i))
  /-- Every region meets the disc at the puncture or holds a marked point. -/
  exists_mem_component : ∀ e ∉ ⋃ i, range (circle i),
    (∃ y ∈ (torusCoordinates.coord 0).source,
      y ∈ connectedComponentIn (⋃ i, range (circle i))ᶜ e) ∨
      ∃ i, AngleTorus.proj (mark i) ∈ connectedComponentIn (⋃ i, range (circle i))ᶜ e
  /-- The index of a triangle off the puncture with given corners. -/
  triangleIndex : AngleTorus → AngleTorus → AngleTorus → ℤ
  /-- The index of a disc off the puncture with given corners, for two of the circles. -/
  discIndex : Fin 3 → Fin 3 → AngleTorus → AngleTorus → ℤ

namespace MarkedCircles

variable (T : MarkedCircles)

/-- A holomorphic triangle of the torus on the three circles, of index at most zero. -/
def IsTriangle (e : C(closedBall (0 : ℂ) 1, AngleTorus)) : Prop :=
  (∃ x y v, T.triangleIndex x y v ≤ 0 ∧
    IsWhitneyTriangle (range (T.circle 0)) (range (T.circle 1)) (range (T.circle 2)) x y v e) ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z

/-- A holomorphic disc of the torus on two of the circles, of index at most one. -/
def IsDisc (i j : Fin 3) (e : C(closedBall (0 : ℂ) 1, AngleTorus)) : Prop :=
  (∃ x y, T.discIndex i j x y ≤ 1 ∧
    IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) x y e) ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z

end MarkedCircles

/-! ### The point and its crossing tuples -/

/-- A point of stabilisation of a triple with the paths `J` and the family `K`, for selected
generators: a coordinate at a point off the circles whose disc lies where the structures are the
complex structure, and finitely many tuples with one point at the centre, the others outside the
disc and distinct, among which all crossings of the divisor of the centre by low discs and triangles
are found. -/
structure NeckPoint {D : MultiDiagram 3} (Δ : MultiAnalyticData D)
    (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn) (V : ∀ i j, Set (D.Generator i j)) where
  /-- The coordinate. -/
  coord : BoundaryCoordinates D.Surface 1
  /-- The crossing tuples. -/
  crossings : Finset (SymmetricProductSpace D.Surface D.d)
  /-- Its image is the disc of radius four. -/
  target : (coord.coord 0).target = ball 0 4
  /-- A marked point in the region in which it lies. -/
  base : D.Surface
  /-- It is a marked point of the data. -/
  base_mem : base ∈ Δ.marked
  /-- The paths have regular discs. -/
  regular_path : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j)
  /-- The family has regular triangles. -/
  regular_family : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    Δ.IsRegularFamily 3 J 0 1 2 K
  /-- The disc avoids the circles and the basepoints. -/
  disjoint : Disjoint (coord.coord 0).source (circleUnion D ∪ range D.w)
  /-- The disc lies in the region of the marked point. -/
  source_subset : (coord.coord 0).source ⊆ connectedComponentIn (circleUnion D)ᶜ base
  /-- The tuples with a point in it are in the open set of the data. -/
  mem_nearDiagonal : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (coord.coord 0).source) → x ∈ Δ.nearDiagonal
  /-- A crossing tuple has one point in the disc, the centre, and distinct points. -/
  points_crossing : ∀ ξ ∈ crossings, coord.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
    ∀ a ∈ points ξ, a ∈ (coord.coord 0).source → a = coord.point 0
  /-- The other points of a crossing tuple are no marked points of the data. -/
  notMem_marked : ∀ ξ ∈ crossings, ∀ a ∈ points ξ, a ≠ coord.point 0 → a ∉ Δ.marked
  /-- An open set about all basepoints. -/
  guard : Set D.Surface
  /-- It is open. -/
  isOpen_guard : IsOpen guard
  /-- It holds the basepoints. -/
  range_w_subset_guard : range D.w ⊆ guard
  /-- The tuples with a point in it are in the open set of the data. -/
  guard_nearDiagonal : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ guard) → x ∈ Δ.nearDiagonal
  /-- Its closure avoids the disc. -/
  disjoint_guard : Disjoint (closure guard) (coord.coord 0).source
  /-- Its closure avoids the crossing tuples. -/
  notMem_guard : ∀ ξ ∈ crossings, ∀ a ∈ points ξ, a ∉ closure guard
  /-- The crossings of low discs are crossing tuples. -/
  disc_mem_crossings : ∀ i j, i < j → ∀ u, IsLowDisc (J i j) (V i j) (V i j) 1 u →
    ∀ z, coord.point 0 ∈ points (u z) → u z ∈ crossings
  /-- The crossings of low triangles are crossing tuples. -/
  triangle_mem_crossings : ∀ u, IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u →
    ∀ z, coord.point 0 ∈ points (u z) → u z ∈ crossings
  /-- Low triangles cross the centre away from the boundary. -/
  time_lt : ∃ R < (1 : ℝ), ∀ u, IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u →
    ∀ z, coord.point 0 ∈ points (u z) → ‖(z : ℂ)‖ ≤ R

/-- A point of stabilisation with three circles of the torus, such that the structures are the
complex structure at the times at which the triangles and the discs of the torus pass the marked
points, and the triangles of the torus are off the marked points when low triangles cross the
centre. -/
structure TripleSetup {D : MultiDiagram 3} (Δ : MultiAnalyticData D)
    (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn) (V : ∀ i j, Set (D.Generator i j))
    (T : MarkedCircles) extends NeckPoint Δ J K V where
  /-- The family is the complex structure at the times at which a triangle of the torus is near a
  marked point. -/
  family_eq_I : ∀ e, T.IsTriangle e → ∀ z, e z ∈ markDiscs T.mark (2 * T.radius) →
    ∀ x, ∀ v : Fin D.d → ℂ, K z x v = Complex.I • v
  /-- So are the paths at the times at which a disc of the torus is. -/
  path_eq_I : ∀ i j, i < j → ∀ e, T.IsDisc i j e → ∀ z, e z ∈ markDiscs T.mark (2 * T.radius) →
    ∀ x, ∀ v : Fin D.d → ℂ, J i j (stripCoordinate z) x v = Complex.I • v
  /-- The triangles of the torus are off the marked points at the crossings. -/
  triangle_notMem : ∀ e, T.IsTriangle e → ∀ u, IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u →
    ∀ z, coord.point 0 ∈ points (u z) → e z ∉ markDiscs T.mark (2 * T.radius)

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The marked point is off the circles. -/
theorem NeckPoint.base_notMem (S : NeckPoint Δ J K V) : S.base ∉ circleUnion D :=
  connectedComponentIn_nonempty_iff.1 ⟨_, S.source_subset (S.coord.point_mem 0)⟩

/-- The region of the disc has points outside the circle of radius two. -/
theorem NeckPoint.exists_mem_region (S : NeckPoint Δ J K V) :
    ∃ z ∈ connectedComponentIn (circleUnion D)ᶜ S.base,
      z ∉ (S.coord.coord 0).symm '' closedBall 0 2 := by
  have hb : closedBall (0 : ℂ) 3 ⊆ (S.coord.coord 0).target :=
    S.target ▸ closedBall_subset_ball (by norm_num)
  have h3 : (3 : ℂ) ∈ closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.2 (by norm_num)
  refine ⟨_, S.source_subset ((S.coord.coord 0).map_target (hb h3)), ?_⟩
  rintro ⟨ζ, hζ, he⟩
  rw [(S.coord.coord 0).symm.injOn (hb (closedBall_subset_closedBall (by norm_num) hζ)) (hb h3) he,
    mem_closedBall_zero_iff] at hζ
  norm_num at hζ

/-! ### The model -/

/-- The properties of the paths `J'` and the family `K'` on the model at the coordinate `c`, the
given one divided by `t ^ 20`, with their data `Δ'`, a cut-off `β` of the neck, a cut-off `χ` of the
torus that is one near the cross off the discs of radius `ρ` about the marked points, and the map
`Θ`.  The constants `B`, `C` and the open set `O` about the crossing tuples do not depend on `ρ`
and `t`. -/
structure IsNeckTriple (S : TripleSetup Δ J K V T) (B : ℝ) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (ρ t : ℝ) (χ : AngleTorus → ℝ)
    (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (β : ℂ → ℝ)
    (Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem))
    (J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn)
    (K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop
    extends IsNeckCoordinate S.coord B t c β,
      IsSplitMap S.coord c O (markDiscs T.mark (2 * T.radius)) t β Θ where
  /-- The cut-off is smooth. -/
  contMDiff_cutoff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ
  /-- It lies between zero and one. -/
  cutoff_mem_Icc : ∀ e, χ e ∈ Icc (0 : ℝ) 1
  /-- It is one near the cross, off small discs about the marked points. -/
  cutoff_eq_one : ∀ e ∈ crossNbhd (3 / 2), e ∉ markDiscs T.mark ρ → χ e = 1
  /-- The marked points of the torus are marked on the model. -/
  mark_mem : ∀ i, newMap c (AngleTorus.proj (T.mark i)) ∈ Δ'.marked
  /-- So are the old ones. -/
  old_mem : ∀ a ∈ Δ.marked, a ∉ (c.coord 0).source → oldMap c a ∈ Δ'.marked
  /-- The metric of the data is invariant. -/
  isInvariantI : IsInvariantI Δ'.metric
  /-- It is that of the diagram outside `‖ζ‖ ≤ 2 t ^ 20`. -/
  metric_eq : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
    Δ'.metric.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x w) =
      Δ.metric.inner x v w
  /-- It is flat on the torus, off the disc of radius two at the puncture. -/
  metric_new : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
    Δ'.metric.inner (newMap c e) (planeDeriv (newMap c) e v) (planeDeriv (newMap c) e w) =
      AngleTorus.flatMetric.inner e v w
  /-- Areas are bounded by counts. -/
  area_le : HasAreaBound Δ'.metric C
  /-- The tuples with a point in the neck are in the open set of the data. -/
  neck_mem : ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (∃ a ∈ points y, a ∈ innerSide c S.coord (t ^ 5) ∧
      ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, newMap c e ≠ a) → y ∈ Δ'.nearDiagonal
  /-- The paths are nearly symmetric. -/
  path : ∀ i j, i < j →
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric (J' i j)
  /-- The family is one over the triangle with these paths. -/
  family : ∃ τ, 1 ≤ τ ∧
    IsTriangleFamily (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
      Δ'.marked Δ'.nearDiagonal Δ'.metric (J' 0 1) (J' 1 2) (J' 0 2) τ K'
  /-- The paths are the complex structure where a point is in the open set about the basepoints. -/
  path_eq_I_guard : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (∃ a ∈ S.guard, oldMap c a ∈ points y) →
      ∀ v : Fin (D.d + 1) → ℂ, J' i j s y v = Complex.I • v
  /-- So is the family. -/
  family_eq_I_guard : ∀ z ∈ puncturedTriangle,
    ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (∃ a ∈ S.guard, oldMap c a ∈ points y) → ∀ v : Fin (D.d + 1) → ℂ, K' z y v = Complex.I • v
  /-- The structures of the paths are those of a long neck. -/
  structure_path : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1,
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (J i j s) (J' i j s)
  /-- So are those of the family. -/
  structure_family : ∀ z ∈ puncturedTriangle,
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (K z) (K' z)

/-- The generators of a stabilised triple over selected ones and a point of the torus. -/
def generatorsOver (V : ∀ i j, Set (D.Generator i j)) (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) (e : AngleTorus) (i j : Fin 3) :
    Set ((modelMultiDiagram D c hc hdis hδ).Generator i j) :=
  {y | ∃ x ∈ V i j, y.1 = gluePoint (oldMap c) (x.1, newMap c e)}

/-- Long necks exist: with fixed constants and a fixed open set about the crossing tuples there is,
for all small discs about the marked points, a model for every small parameter. -/
def TripleSetup.HasNeckTriples (S : TripleSetup Δ J K V T) : Prop :=
  ∃ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)), IsOpen O ∧
    (∀ ξ ∈ S.crossings, ξ ∈ O) ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ

/-- The discs of index at most one of the model of a long neck lie in the image of `Θ`, when the
discs of the triple below them have index at most one. -/
def TripleSetup.HasConfinedDiscs (S : TripleSetup Δ J K V T) : Prop :=
  ∀ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)), IsOpen O →
    (∀ ξ ∈ S.crossings, ξ ∈ O) → ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O p.1 p.2 χ c hc hdis β Δ' J' K' Θ → ∀ i j, i < j → ∀ e e', ∀ n ≤ 1,
      n ≤ 1 + T.discIndex i j e e' →
      ∀ u, IsLowDisc (J' i j) (generatorsOver V c hc hdis T.isTorusSystem e i j)
        (generatorsOver V c hc hdis T.isTorusSystem e' i j) n u → ∀ z, u z ∈ Θ.target

/-- The triangles of index at most zero of the model of a long neck lie in the image of `Θ`, when
the triangles of the triple below them have index at most zero. -/
def TripleSetup.HasConfinedTriangles (S : TripleSetup Δ J K V T) : Prop :=
  ∀ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)), IsOpen O →
    (∀ ξ ∈ S.crossings, ξ ∈ O) → ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O p.1 p.2 χ c hc hdis β Δ' J' K' Θ → ∀ e e₁ e₂, ∀ n ≤ 0,
      n ≤ T.triangleIndex e e₁ e₂ →
      ∀ u, IsLowTriangle K' (generatorsOver V c hc hdis T.isTorusSystem e 0 1)
        (generatorsOver V c hc hdis T.isTorusSystem e₁ 1 2)
        (generatorsOver V c hc hdis T.isTorusSystem e₂ 0 2) n u → ∀ z, u z ∈ Θ.target

end FurtherProofs.NeckTriangles

end
