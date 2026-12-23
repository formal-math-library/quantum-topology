/-
The triangles of index at most zero of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.StripSquares
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleArea
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleCounts

/-!
# The triangles of a long neck

A low triangle of a long neck is one of index at most zero and at most the index of the torus at its
corners.  When the domains of the triple are bounded so is its area.  Its sum in the torus has a
lift to the plane of Dirichlet integral less than one, and off boundedly many small squares of the
two charts it is split, with sum near the cross and no point near a marked one of the torus.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.IsThin`: thin circles of the torus.
* `FurtherProofs.NeckTriangles.NeckTriangle`: a low triangle of a long neck.
* `FurtherProofs.NeckTriangles.NeckTriangle.IsSplitAt`: the times at which it is split.

## Main results

* `FurtherProofs.NeckTriangles.NeckTriangle.area_le`: the area.
* `FurtherProofs.NeckTriangles.NeckTriangle.exists_lift`: the lift.
* `FurtherProofs.NeckTriangles.NeckTriangle.exists_squares`: the squares.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The circles of the torus are near the cross, and sums with values on them have small lifts. -/
structure MarkedCircles.IsThin (T : MarkedCircles) : Prop where
  /-- The circles are near the cross. -/
  crossFunction_le : ∀ i w, AngleTorus.proj w ∈ range (T.circle i) →
    Pinch.crossFunction w ≤ (1 - Real.cos (1 / 4)) ^ 2 / 2
  /-- The lifts. -/
  hasSmallLifts : HasSmallLifts T.circle (1 / 2)

/-- Thin circles are near the cross. -/
theorem MarkedCircles.IsThin.iUnion_subset {T : MarkedCircles} (hT : T.IsThin) :
    ⋃ i, range (T.circle i) ⊆ crossNbhd (1 / 2) := by
  intro e he
  obtain ⟨i, hi⟩ := mem_iUnion.1 he
  obtain ⟨w, rfl⟩ : ∃ w, AngleTorus.proj w = e :=
    ⟨⟨Complex.arg e.1, Complex.arg e.2⟩, Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  refine proj_mem_crossNbhd_of_notMem_cell fun m n hw => ?_
  have h1 := hT.crossFunction_le i w hi
  have h2 := Pinch.le_crossFunction_of_mem_cell (by norm_num) hw
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three] :
    (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
  rw [Real.cos_zero] at h3
  nlinarith [pow_pos (sub_pos.2 h3) 2]

/-- A set of at most `n` elements is in the range of `n` values. -/
theorem exists_subset_range_of_ncard_le {α : Type*} [Nonempty α] {s : Set α} (hs : s.Finite) {n : ℕ}
    (h : s.ncard ≤ n) : ∃ Z : Fin n → α, s ⊆ range Z := by
  classical
  have := hs.to_subtype
  obtain ⟨e⟩ : Nonempty (s ≃ Fin (Nat.card s)) := ⟨Finite.equivFin s⟩
  refine ⟨fun i => if hi : (i : ℕ) < Nat.card s then e.symm ⟨i, hi⟩ else Classical.arbitrary α,
    fun a ha => ⟨⟨e ⟨a, ha⟩, (e ⟨a, ha⟩).2.trans_le h⟩, ?_⟩⟩
  simpa using congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)

section Circle

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {c₀ c : BoundaryCoordinates Y 1} {B t : ℝ} {β : ℂ → ℝ} (h : IsNeckCoordinate c₀ B t c β)

include h

/-- The circles of the neck are not empty. -/
theorem IsNeckCoordinate.nonempty_neckCircle {m : ℕ} (hm : m ≤ 18) :
    (neckCircle c c₀ (t ^ m)).Nonempty := by
  have ht := h.pos
  have h20 := h.four_mul_le_pow hm
  have hwt : ((t ^ m : ℝ) : ℂ) ∈ (c₀.coord 0).target := by
    rw [h.shrunk.target₀, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (pow_le_one₀ ht.le (h.lt_half.trans (by norm_num)).le).trans_lt (by norm_num)
  have hn : ‖c₀.coord 0 ((c₀.coord 0).symm ((t ^ m : ℝ) : ℂ))‖ = t ^ m := by
    rw [(c₀.coord 0).right_inv hwt, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨_, _, ⟨h.shrunk.mem_oldMap_source fun h' => ?_, (c₀.coord 0).map_target hwt,
    mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
  linarith [h'.2, pow_pos ht 20]

/-- The circles `‖ζ‖ = t ^ 12` and `‖ζ‖ = t ^ 3` are in the bands. -/
theorem IsNeckCoordinate.neckCircle_subset_neckBand {n : ℕ} (hn : n = 12 ∨ n = 3) :
    neckCircle c c₀ (t ^ n) ⊆ neckBand c c₀ (t ^ 15) (t ^ 10) ∪ neckBand c c₀ (t ^ 4) 2 := by
  have ht := h.pos
  have ht1 : t < 1 := h.lt_half.trans (by norm_num)
  rintro _ ⟨x, ⟨hx, hx₀, hxn⟩, rfl⟩
  rw [mem_preimage, mem_sphere_zero_iff_norm] at hxn
  rcases hn with rfl | rfl
  · exact Or.inl ⟨x, ⟨hx, hx₀, hxn ▸ pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num),
      hxn ▸ pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)⟩, rfl⟩
  · exact Or.inr ⟨x, ⟨hx, hx₀, hxn ▸ pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num),
      hxn ▸ (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)⟩, rfl⟩

end Circle

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- A low triangle of a long neck over the generators `x`, `y` and `v`: one of index at most zero
and at most the index of the torus at its corners. -/
structure NeckTriangle (S : TripleSetup Δ J K V T) (B : ℝ) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (ρ t : ℝ) (x : D.Generator 0 1)
    (y : D.Generator 1 2) (v : D.Generator 0 2) where
  /-- The cut-off of the torus. -/
  χ : AngleTorus → ℝ
  /-- The coordinate. -/
  c : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- It avoids the circles and the basepoints. -/
  disjoint : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)
  /-- The cut-off of the neck. -/
  β : ℂ → ℝ
  /-- The data of the model. -/
  data : MultiAnalyticData (modelMultiDiagram D c target disjoint T.isTorusSystem)
  /-- The paths. -/
  path : Fin 3 → Fin 3 → (modelMultiDiagram D c target disjoint T.isTorusSystem).PathOn
  /-- The family. -/
  family : (modelMultiDiagram D c target disjoint T.isTorusSystem).FamilyOn
  /-- The map from the product with the torus. -/
  Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- They form a long neck. -/
  isNeckTriple : IsNeckTriple S B C O ρ t χ c target disjoint β data path family Θ
  /-- The points of the torus at the corners. -/
  corner : Fin 3 → AngleTorus
  /-- The first corner. -/
  x' : (modelMultiDiagram D c target disjoint T.isTorusSystem).Generator 0 1
  /-- The second corner. -/
  y' : (modelMultiDiagram D c target disjoint T.isTorusSystem).Generator 1 2
  /-- The third corner. -/
  v' : (modelMultiDiagram D c target disjoint T.isTorusSystem).Generator 0 2
  /-- The first corner is over `x`. -/
  x'_eq : x'.1 = gluePoint (oldMap c) (x.1, newMap c (corner 0))
  /-- The second corner is over `y`. -/
  y'_eq : y'.1 = gluePoint (oldMap c) (y.1, newMap c (corner 1))
  /-- The third corner is over `v`. -/
  v'_eq : v'.1 = gluePoint (oldMap c) (v.1, newMap c (corner 2))
  /-- The class. -/
  ψ' : (modelMultiDiagram D c target disjoint T.isTorusSystem).TriClass x' y' v'
  /-- The index. -/
  index : ℤ
  /-- It is the index of the class. -/
  isTriangleIndex : IsTriangleIndex
    (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve 0)
    (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve 1)
    (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve 2) ψ' index
  /-- It is at most zero. -/
  index_nonpos : index ≤ 0
  /-- It is at most that of the torus. -/
  index_le : index ≤ T.triangleIndex (corner 0) (corner 1) (corner 2)
  /-- The triangle. -/
  u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- It is holomorphic. -/
  mem : u ∈ triangleModuli
    𝓘(ℝ, Fin (modelMultiDiagram D c target disjoint T.isTorusSystem).d → ℂ) family ψ'

namespace NeckTriangle

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
  {y : D.Generator 1 2} {v : D.Generator 0 2} (X : NeckTriangle S B C O ρ t x y v)

/-- The multi-diagram of the model. -/
abbrev model : MultiDiagram 3 := modelMultiDiagram D X.c X.target X.disjoint T.isTorusSystem

/-- The sum in the torus along the triangle. -/
def sum (z : ℂ) : AngleTorus :=
  torusSum (pinchMap X.c (neckFunction S.coord X.β (t ^ 20))) (diskExtension X.u z)

/-- At the time `z` the triangle is split, with sum near the cross and no point near a marked one of
the torus. -/
structure IsSplitAt (z : ℂ) : Prop where
  /-- It is split. -/
  split : diskExtension X.u z ∈ splitTuples X.c S.coord t D.d
  /-- The sum is near the cross. -/
  near : X.sum z ∈ crossNbhd (1 / 2)
  /-- No point is near a marked one. -/
  notMem : ∀ e ∈ markDiscs T.mark ρ, newMap X.c e ∉ points (diskExtension X.u z)

/-- **The tuples on the edges.** -/
theorem isEdgeTuple {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → IsEdgeTuple X.c S.coord (range (T.circle 0)) (diskExtension X.u z)) ∧
    (z.re ≤ 0 → z.im ≤ 0 → IsEdgeTuple X.c S.coord (range (T.circle 1)) (diskExtension X.u z)) ∧
    (z.re ≤ 0 → 0 ≤ z.im → IsEdgeTuple X.c S.coord (range (T.circle 2)) (diskExtension X.u z)) := by
  obtain ⟨⟨-, -, -, h₀, h₁, h₂⟩, -⟩ := X.mem
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [diskExtension, dif_pos hz']
  exact ⟨fun h => S.isEdgeTuple (h₀ ⟨z, hz'⟩ hz h), fun h h' => S.isEdgeTuple (h₁ ⟨z, hz'⟩ hz h h'),
    fun h h' => S.isEdgeTuple (h₂ ⟨z, hz'⟩ hz h h')⟩

/-- The tuples on the edges have a point on the circles of the torus. -/
theorem isEdgeTuple_iUnion {z : ℂ} (hz : ‖z‖ = 1) :
    IsEdgeTuple X.c S.coord (⋃ i, range (T.circle i)) (diskExtension X.u z) := by
  have key : ∀ i, IsEdgeTuple X.c S.coord (range (T.circle i)) (diskExtension X.u z) →
      IsEdgeTuple X.c S.coord (⋃ i, range (T.circle i)) (diskExtension X.u z) :=
    fun i h => h.imp fun e he => ⟨mem_iUnion.2 ⟨i, he.1⟩, he.2⟩
  obtain ⟨h₀, h₁, h₂⟩ := X.isEdgeTuple hz
  rcases le_total 0 z.re with hre | hre
  · exact key 0 (h₀ hre)
  rcases le_total z.im 0 with him | him
  exacts [key 1 (h₁ hre him), key 2 (h₂ hre him)]

section Bounds

variable {g : ModelSurface X.c → ℤ}
  (hg : HS.IsTriangleMultiplicities (X.model.curve 0) (X.model.curve 1) (X.model.curve 2) X.ψ' g)
  {M : ℕ} (hM : ∀ p ∉ circleUnion X.model, g p ≤ M)

include hg hM

/-- **The area** is at most `C` times a bound on the multiplicities. -/
theorem area_le : ∫⁻ z in ball (0 : ℂ) 1,
    ENNReal.ofReal (areaDensity X.data.metric (diskExtension X.u) z) ≤ C * M := by
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  refine lintegral_areaDensity_triangle_le (D := X.model) X.data (by decide) (by decide)
    (by decide) (X.isNeckTriple.path 0 1 (by decide)) (X.isNeckTriple.path 1 2 (by decide))
    (X.isNeckTriple.path 0 2 (by decide)) hfam X.isNeckTriple.area_le X.mem fun p hp m hm => ?_
  have hpD := X.data.marked_finite_and_off.2 p hp
  have hoff := fun a k => X.model.notMem_circle hpD a k
  exact ((existsUnique_isTriangleMultiplicity (hoff 0) (hoff 1) (hoff 2) X.ψ').unique hm
    (hg p (hoff 0) (hoff 1) (hoff 2))).trans_le (hM p hpD)

/-- **The lift.** -/
theorem exists_lift (hT : HasSmallLifts T.circle (1 / 2)) : ∃ F : ℂ → ℂ,
    IsTorusLift (ENNReal.ofReal (C * t * (C * M) + 1 / 2)) (ENNReal.ofReal (C * t * (C * M)))
      X.sum F := by
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have ht := hC.pos
  have hA : ENNReal.ofReal (C * t * (C * M)) = ENNReal.ofReal (C * t) * (C * M) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul C.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_add (by positivity) (by norm_num), hA]
  exact hT (D := X.model) X.data (by decide) (by decide) (by decide)
    (X.isNeckTriple.path 0 1 (by decide)) (X.isNeckTriple.path 1 2 (by decide))
    (X.isNeckTriple.path 0 2 (by decide)) hfam
    (hC.shrunk.isPinchFunction hC.cutoff (hC.four_mul_le_pow (by norm_num))).contMDiff
    (fun q hq => (S.isEdgeTuple hq).torusSum_mem hC)
    (fun q hq => (S.isEdgeTuple hq).torusSum_mem hC)
    (fun q hq => (S.isEdgeTuple hq).torusSum_mem hC) (by positivity)
    (fun z hz => (X.isNeckTriple.structure_ball hz).sum_dbar) X.mem
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top M)) (X.area_le hg hM)

/-- **The squares.**  If the logarithms of the parameters are large, off boundedly many small
squares of a chart the triangle is split, with sum near the cross and no point near a marked one of
the torus. -/
theorem exists_squares (hT : T.IsThin) {δ δ' r I : ℝ} (hI0 : 0 ≤ I)
    (hbump : ∀ n : ℕ, n = 12 ∨ n = 3 → ∃ ψ : ModelSurface X.c → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ neckBand X.c S.coord (t ^ (n + 1)) (t ^ (n - 1)) ∧
      (∀ p ∈ neckCircle X.c S.coord (t ^ n), 1 ≤ ψ p) ∧
      ∫⁻ z in ((oldMap X.c).symm ≫ₕ S.coord.coord 0) ''
          neckBand X.c S.coord (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap X.c).symm ≫ₕ S.coord.coord 0).symm) z) ≤
          ENNReal.ofReal I)
    {R : ℝ} (hR : R ≤ T.radius) (hRπ : R ≤ Real.pi) (hρ : 0 < ρ) (hρR : ρ < R)
    (hmark : ∀ i, ∃ ψ : ModelSurface X.c → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ torusDisc X.c (T.mark i) R ∧
      (∀ w ∈ closedBall (T.mark i) ρ, 1 ≤ ψ (newMap X.c (AngleTorus.proj w))) ∧
      ∫⁻ y in chartAt ℂ (newMap X.c (AngleTorus.proj (T.mark i))) '' torusDisc X.c (T.mark i) R,
        ENNReal.ofReal
          (sqGrad (ψ ∘ (chartAt ℂ (newMap X.c (AngleTorus.proj (T.mark i)))).symm) y) ≤
          ENNReal.ofReal I)
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ' : 0 < δ') (hδ'r : (4 * (2 * M : ℕ) + 5) * δ' ≤ r)
    (hrδ : 2 * r ≤ δ) (hIδ : 16 * ((D.d + 1 : ℕ) * M * I) < δ')
    (hA : (C : ℝ) * t * (C * M) < 1 / 2)
    (hA' : 2 ^ 18 * ((C : ℝ) * t * (C * M)) < r * (1 - Real.cos (1 / 4)) ^ 8) {q : ℂ}
    (hq : q = 1 ∨ q = -Complex.I) :
    ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z δ →
      X.IsSplitAt (discChart q (z.1 + z.2 * Complex.I)) := by
  have hq1 : ‖q‖ = 1 := by rcases hq with rfl | rfl <;> simp
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have ht := hC.pos
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := compactSpace_modelSurface X.c hC.shrunk.target
  obtain ⟨hvc, hv, hdiag⟩ := triangle_in_chart X.data hfam X.mem hq1
  have hball : ∀ z ∈ Pinch.openStrip, discChart q (z.1 + z.2 * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun z hz => mem_ball_zero_iff.2 (norm_discChart_lt hq1 (by rw [re_coord]; exact hz.1))
  have hsq : ∀ z ∈ Pinch.openStrip, ∀ (y) (ξ : Fin (D.d + 1) → ℂ),
      X.family (discChart q (z.1 + z.2 * Complex.I)) y
        (X.family (discChart q (z.1 + z.2 * Complex.I)) y ξ) = -ξ := fun z hz y ξ =>
    (hfam.2.1 _ ⟨ball_subset_closedBall (hball z hz), fun hv => by
      have h := hball z hz
      rcases hv with hv | hv | hv <;> rw [hv] at h <;> simp at h⟩).1.2.1.1 0
        (left_mem_Icc.2 zero_le_one) y ξ
  have hsph : ∀ a s : ℝ, a = 0 ∨ a = 1 → ‖discChart q ((a : ℂ) + s * Complex.I)‖ = 1 := by
    intro a s ha
    rw [discChart, norm_mul, hq1, one_mul]
    rcases ha with rfl | rfl
    exacts [norm_stripMap_of_re_eq_zero (by simp), norm_stripMap_of_re_eq_one (by simp)]
  have hJ : ∀ z ∈ Pinch.openStrip, IsMarkedStructure S.coord C X.χ O T.mark T.radius t X.c X.β
      X.data.metric X.Θ (K (discChart q (z.1 + z.2 * Complex.I)))
      (X.family (discChart q (z.1 + z.2 * Complex.I))) := fun z hz =>
    X.isNeckTriple.structure_ball (hball z hz)
  -- the counts
  obtain ⟨q₁, hq₁⟩ := hC.nonempty_neckCircle (m := 12) (by norm_num)
  obtain ⟨q₂, hq₂⟩ := hC.nonempty_neckCircle (m := 3) (by norm_num)
  have hcount : ∀ p ∈ neckBand X.c S.coord (t ^ 15) (t ^ 10) ∪ neckBand X.c S.coord (t ^ 4) 2,
      {z ∈ Pinch.openStrip | p ∈ points (cornerForm q (diskExtension X.u) z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (cornerForm q (diskExtension X.u) z)}.ncard ≤ M :=
    fun p hp => by
      obtain ⟨hpD, h1, h2⟩ := X.isNeckTriple.ncard_band_le X.mem hg hp
      exact finite_and_ncard_cornerForm_le hq1 ⟨h1, by exact_mod_cast h2.trans (hM p hpD)⟩
  have hcountm : ∀ i, ∀ p ∈ torusDisc X.c (T.mark i) R,
      {z ∈ Pinch.openStrip | p ∈ points (cornerForm q (diskExtension X.u) z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (cornerForm q (diskExtension X.u) z)}.ncard ≤ M :=
    fun i p hp => by
      obtain ⟨hpD, h1, h2⟩ := X.isNeckTriple.ncard_mark_le X.mem hg (hρ.trans hρR) hR hRπ hp
      exact finite_and_ncard_cornerForm_le hq1 ⟨h1, by exact_mod_cast h2.trans (hM p hpD)⟩
  set Y : Set (ℝ × ℝ) :=
    {z ∈ Pinch.openStrip | q₁ ∈ points (cornerForm q (diskExtension X.u) z)} ∪
      {z ∈ Pinch.openStrip | q₂ ∈ points (cornerForm q (diskExtension X.u) z)} ∪
      ⋃ i, {z ∈ Pinch.openStrip | newMap X.c (AngleTorus.proj (T.mark i)) ∈
        points (cornerForm q (diskExtension X.u) z)} with hY
  obtain ⟨hf₁, hc₁⟩ := hcount q₁ (hC.neckCircle_subset_neckBand (Or.inl rfl) hq₁)
  obtain ⟨hf₂, hc₂⟩ := hcount q₂ (hC.neckCircle_subset_neckBand (Or.inr rfl) hq₂)
  have hm := fun i => hcountm i _ ⟨_, ⟨T.mark i, mem_ball_self (hρ.trans hρR), rfl⟩, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ, Y ⊆ range Z := by
    refine exists_subset_range_of_ncard_le
      ((hf₁.union hf₂).union (finite_iUnion fun i => (hm i).1)) ?_
    refine (ncard_union_le _ _).trans ((add_le_add (ncard_union_le _ _)
      (ncard_iUnion_le_of_fintype _)).trans ?_)
    have h := Finset.sum_le_card_nsmul Finset.univ _ M fun i _ => (hm i).2
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [add_mul, two_mul]
    exact add_le_add (add_le_add hc₁ hc₂) h
  refine ⟨Z, fun z hz hfar => ?_⟩
  have hfarY : ∀ w ∈ Y, δ < dist z w := fun w hw => by
    obtain ⟨i, rfl⟩ := hZ hw
    exact hfar i
  have hdiscm : ∀ i, ∀ w ∈ ball (T.mark i) R, AngleTorus.proj w ∈ markDiscs T.mark (2 * T.radius) :=
    fun i w hw => ⟨w, mem_iUnion.2 ⟨i, ball_subset_closedBall
      (ball_subset_ball (by linarith [T.radius_pos]) hw)⟩, rfl⟩
  obtain ⟨F, hF⟩ := X.exists_lift hg hM hT.hasSmallLifts
  obtain ⟨P, hP, hFd⟩ := hF.differentiableAt q hq
  have hA0 : 0 ≤ (C : ℝ) * t * (C * M) := by positivity
  have hcl : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      discChart q (z.1 + z.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_discChart_le hq1 (by rw [re_coord]; exact hz.1))
  have hcoord : ContinuousOn (fun z : ℝ × ℝ => discChart q (z.1 + z.2 * Complex.I))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz =>
    ((exists_hasDerivAt_discChart hq1 (w := z.1 + z.2 * Complex.I)
      (by rw [re_coord]; exact hz.1)).choose_spec.2.continuousAt.comp
      (f := fun z : ℝ × ℝ => (z.1 : ℂ) + z.2 * Complex.I) (by fun_prop)).continuousWithinAt
  obtain ⟨h1, h2⟩ := hC.split_and_near_of_far
    (J := fun z => K (discChart q (z.1 + z.2 * Complex.I)))
    (J' := fun z => X.family (discChart q (z.1 + z.2 * Complex.I)))
    (fun z hz => (hJ z hz).toIsNeckStructure) hvc hv (fun z hz ξ => hsq z hz _ ξ) hdiag
    (fun s => ⟨X.isEdgeTuple_iUnion (hsph 0 s (Or.inl rfl)),
      X.isEdgeTuple_iUnion (hsph 1 s (Or.inr rfl))⟩)
    hcount hI0 hbump hq₁ hq₂ hr hr1 hδ' hδ'r hrδ hIδ
    (F := cornerForm q F) (P := P) (hF.continuousOn.comp hcoord hcl) hP hFd
    (fun z hz => hF.proj_eq _ (hcl z hz))
    (fun w hw => (mem_iUnion.1 hw).elim fun i hi => hT.crossFunction_le i w hi)
    (by positivity) (hF.dirichlet_le q hq) (by linarith) hA0 (hF.dirichlet_off_le q hq) hA' hz
    fun w hw h => hfarY w (Or.inl (h.imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩))
  refine ⟨h1, h2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ hwz
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hmark i
  have hedge : ∀ a s : ℝ, a = 0 ∨ a = 1 → ∀ p ∈ points (cornerForm q (diskExtension X.u) (a, s)),
      p ∉ torusDisc X.c (T.mark i) R := by
    rintro a s ha p hp ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨p', hp'⟩ := SymmetricProductSpace.mk_surjective
      (cornerForm q (diskExtension X.u) (a, s))
    rw [← hp', mem_points_mk] at hp
    obtain ⟨k, hk⟩ := hp
    exact newMap_notMem_circleUnion T (hdiscm i w hw) (hk ▸
      MultiAnalyticData.mem_circles_of_isWhitneyTriangle (D := X.model) X.mem.1
        (mem_sphere_zero_iff_norm.2 (hsph a s ha)) hp' k)
  obtain ⟨w', hw', hmw, hd⟩ := hC.exists_near_disc_time
    (J := fun z => K (discChart q (z.1 + z.2 * Complex.I)))
    (J' := fun z => X.family (discChart q (z.1 + z.2 * Complex.I)))
    (fun z hz => (hJ z hz).toIsNeckStructure) hvc hv (fun z hz ξ => hsq z hz _ ξ) hdiag
    (hρ.trans hρR) hRπ hρ hρR (fun w hw => crossNbhd_mono (by norm_num)
      (T.markDiscs_subset (hdiscm i w hw)))
    (fun z hz y hy hyU => X.isNeckTriple.eq_I_of_mem_torusDisc hR (hball z hz) hy hyU)
    (fun s => ⟨hedge 0 s (Or.inl rfl), hedge 1 s (Or.inr rfl)⟩) (hcountm i) a1 a2 a3 a4 hI0 a5 hδ'
    (by nlinarith) hIδ hz hi hwz
  have h3 := hfarY w' (Or.inr (mem_iUnion.2 ⟨i, hw', hmw⟩))
  nlinarith

end Bounds

end NeckTriangle

end FurtherProofs.NeckTriangles

end
