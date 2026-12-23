/-
Turns and crossings of the outer parts of low triangles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckTurns
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelEdges
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedStrips
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.MovedBasepoint
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OuterTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TurnMaps

/-!
# Turns and crossings of low triangles

A map of the surface to the circle that is one on the disc of stabilisation continues to the models
of long necks.  Along a low triangle the continued map is the given one of the outer part, and it
turns between the vertices as along each triangle of the triple with the same corners and domain.
So the index of a class of triangles of the triple along which the maps turn in this way is known.

## Main results

* `FurtherProofs.NeckTriangles.NeckTriangle.exists_turn`: the continued maps.
* `FurtherProofs.NeckTriangles.NeckTriangle.IsBounded.ncard_le`: the crossings.
* `FurtherProofs.NeckTriangles.TripleSetup.exists_turns`: the index.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
  {y : D.Generator 1 2} {v : D.Generator 0 2} (X : NeckTriangle S B C O ρ t x y v)

namespace NeckTriangle

/-- **The turns.**  A map to the circle that is one on the disc of stabilisation continues to the
model.  At split times the product of the continued map is that of the map along the outer part,
and it turns between the vertices as along triangles of the triple with the same domain. -/
theorem exists_turn {W : C(D.Surface, Circle)}
    (hW : ∀ p ∈ (S.coord.coord 0).source, ‖S.coord.coord 0 p‖ ≤ 2 → W p = 1) :
    ∃ G : C(closedBall (0 : ℂ) 1, Circle),
      (∀ z ∈ closedBall (0 : ℂ) 1, diskExtension X.u z ∈ splitTuples X.c S.coord t D.d →
        diskExtension G z = ClassExistence.productMap W (X.outer z)) ∧
      (∀ z : closedBall (0 : ℂ) 1,
        ((z : ℂ) = -Complex.I → G z = ClassExistence.productMap W x.1) ∧
        ((z : ℂ) = -1 → G z = ClassExistence.productMap W y.1) ∧
        ((z : ℂ) = Complex.I → G z = ClassExistence.productMap W v.1)) ∧
      ∀ {g : ModelSurface X.c → ℤ} {f : D.Surface → ℤ} {m : ℤ}
        {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
        (hu : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
          (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u),
        HS.IsTriangleMultiplicities (X.model.curve 0) (X.model.curve 1) (X.model.curve 2) X.ψ' g →
        HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2)
          (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) f →
        (∀ p ∈ (oldMap X.c).source, p ∉ circleUnion D → g (oldMap X.c p) = f p + m) →
        ∀ {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)},
        (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) →
        (∀ z, Circle.exp (Θ' z) = G z) → ∀ {z z' : closedBall (0 : ℂ) 1},
        (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
        (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) → Θ' z' - Θ' z = Θ z' - Θ z := by
  have hC := X.isNeckTriple.toIsNeckCoordinate
  obtain ⟨W', hold, hnew⟩ := exists_model_circleMap (D := D.pair 0 1 (by decide)) (c := X.c)
      (W := W) fun a ha => by
    obtain ⟨h1, h2⟩ := (hC.shrunk.mem_source a).1 ha
    exact hW a h1 (by linarith [hC.four_mul_le_one])
  have hin : ∀ a ∈ innerSide X.c S.coord (t ^ 3), W' a = 1 := by
    rintro a (ha | ⟨q, ⟨hq, hqs, hqb⟩, rfl⟩)
    · rw [← (newMap X.c).right_inv ha]
      exact hnew _ ((newMap X.c).map_target ha)
    · rw [hold q hq]
      exact hW q hqs (by linarith [hC.radii.2.2.2.2, mem_ball_zero_iff.1 hqb])
  have key : ∀ w ∈ splitTuples X.c S.coord t D.d, ClassExistence.productMap W' w =
      ClassExistence.productMap W (outerPart X.c S.coord t w) := fun w hw => by
    obtain ⟨hsrc, hi⟩ := (mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hw)
    conv_lhs => rw [← OpenPartialHomeomorph.right_inv _ hw, coe_splitChart]
    exact productMap_gluePoint _ (fun a ha => hold a (hsrc a ha).1) (hin _ hi)
  obtain ⟨hWh, hcls, -⟩ := X.mem
  have hvert : ∀ {i : Fin 3} {a : SymmetricProductSpace D.Surface D.d}
      {w : SymmetricProductSpace (ModelSurface X.c) (D.d + 1)} {p : ModelSurface X.c}
      (_ : a ∈ torus (range ∘ D.curve i))
      (_ : w ∈ torus (S := ModelSurface X.c) (range ∘ X.model.curve i))
      (_ : w = gluePoint (oldMap X.c) (a, p)),
      ClassExistence.productMap W' w = ClassExistence.productMap W a := fun ha hw h => by
    rw [key _ (outerPart_mem_torus hw).1, outerPart_eq ha hw h]
  refine ⟨(ClassExistence.productMap (d := D.d + 1) W').comp X.u, fun z hz hs => ?_, fun z => ?_,
    fun {g f m u} hu hg hf hm {Θ Θ'} hΘ hΘ' {z z'} hz hz' => ?_⟩
  · rw [outer, ← key _ hs, diskExtension, diskExtension, dif_pos hz, dif_pos hz]
    rfl
  · exact ⟨fun h => (congrArg _ (hWh.1 z h)).trans (hvert x.2.1 X.x'.2.1 X.x'_eq),
      fun h => (congrArg _ (hWh.2.1 z h)).trans (hvert y.2.1 X.y'.2.1 X.y'_eq),
      fun h => (congrArg _ (hWh.2.2.1 z h)).trans (hvert v.2.1 X.v'.2.1 X.v'_eq)⟩
  · exact triangle_turn_eq_of_model X.target X.disjoint T.isTorusSystem hold hnew X.x'_eq X.y'_eq
      X.v'_eq hWh (by rwa [hcls]) hu hf hm hΘ hΘ' hz hz'

/-- At a split time the points of the disc outside the neck are those of the outer part. -/
theorem mem_points_outer_iff {z : ℂ} (hz : diskExtension X.u z ∈ splitTuples X.c S.coord t D.d)
    {q : D.Surface} (hlo : t ^ 3 < ‖S.coord.coord 0 q‖) :
    oldMap X.c q ∈ points (diskExtension X.u z) ↔ q ∈ points (X.outer z) :=
  mem_points_outerPart hz ((X.isNeckTriple.shrunk.mem_outerPiece_source
    X.isNeckTriple.toIsNeckCoordinate.four_mul_le_cube
    (by linarith [X.isNeckTriple.toIsNeckCoordinate.radii.2.2.2.2])).2 fun h => hlo.not_ge h.2)

/-- **The crossings.**  A bounded triangle passes a point of the neck at most `k` times. -/
theorem IsBounded.ncard_le {X : NeckTriangle S B C O ρ t x y v} {k M : ℕ} {δ : ℝ}
    (hX : X.IsBounded k M δ) {q : D.Surface} (hq : q ∈ (S.coord.coord 0).source)
    (hlo : t ^ 4 < ‖S.coord.coord 0 q‖) (hhi : ‖S.coord.coord 0 q‖ < 2) :
    {z ∈ ball (0 : ℂ) 1 | oldMap X.c q ∈ points (diskExtension X.u z)}.Finite ∧
      {z ∈ ball (0 : ℂ) 1 | oldMap X.c q ∈ points (diskExtension X.u z)}.ncard ≤ k := by
  obtain ⟨g, ψ, f, μ, m, hg, hf, -, -, hold, hfk⟩ := hX.exists_class
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have hs : q ∈ (oldMap X.c).source := hC.shrunk.mem_oldMap_source fun h => by
    linarith [h.2, hC.four_mul_le_pow (m := 4) (by norm_num), pow_pos hC.pos 20]
  have hpt := eq_of_mem_connectedComponentIn hf
    (S.source_subset ((hC.shrunk.mem_source _).1 (X.c.point_mem 0)).1)
  have hq' := eq_of_mem_connectedComponentIn hf (S.source_subset hq)
  obtain ⟨-, h1, h2⟩ := X.isNeckTriple.ncard_band_le X.mem hg
    (Or.inr ((oldMap_mem_neckBand_iff hs).2 ⟨hq, hlo, hhi⟩))
  refine ⟨h1, ?_⟩
  rw [hold q hs (disjoint_left.1 (S.disjoint.mono_right subset_union_left) hq), hq', ← hpt,
    hfk] at h2
  exact_mod_cast h2

end NeckTriangle

/-- **Maps that see the index of low triangles.**  Finitely many maps of the tuples of the triple to
the circle continue along the low triangles of all long necks.  The index of a class of triangles of
the triple along which they turn as along a low triangle is known from that of the low triangle and
the multiplicities in the region of the neck. -/
theorem TripleSetup.exists_turns (S : TripleSetup Δ J K V T) (hk : D.k = 1) :
    ∃ h : Fin 3 × Fin D.d → C(SymmetricProductSpace D.Surface D.d, Circle),
      ∀ {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ}
        {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
        (X : NeckTriangle S B C O ρ t x y v) {k M : ℕ} {δ : ℝ}, X.IsBounded k M δ →
      ∃ G : Fin 3 × Fin D.d → C(closedBall (0 : ℂ) 1, Circle),
        (∀ a, ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension X.u z ∈ splitTuples X.c S.coord t D.d →
          diskExtension (G a) z = h a (X.outer z)) ∧
        (∀ a, ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) = -Complex.I → G a z = h a x.1) ∧
          ((z : ℂ) = -1 → G a z = h a y.1) ∧ ((z : ℂ) = Complex.I → G a z = h a v.1)) ∧
        ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
          (hu : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
            (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u),
          (∀ a (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h a (u z)) →
            (∀ z, Circle.exp (Θ z) = G a z) → ∀ z z' : closedBall (0 : ℂ) 1,
              (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
              (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) → Θ z' - Θ z = Θc z' - Θc z) →
          ∀ μ n : ℤ, IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
              (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) μ →
            IsTriangleMultiplicity S.base (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) n →
            μ + 2 * k + (T.triangleIndex (X.corner 0) (X.corner 1) (X.corner 2) - X.index) =
              2 * n := by
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  obtain ⟨W, hW, hWi⟩ := exists_turn_circleMaps (D := moveBasepoint D hk S.base_notMem)
    ⟨0, hk ▸ one_pos⟩ (S.coord.coord 0) S.target (S.disjoint.mono_right subset_union_left)
  refine ⟨fun a => ClassExistence.productMap (W a), fun {B C O ρ t x y v} X {k M δ} hX => ?_⟩
  choose G hG₁ hG₂ hG₃ using fun a => X.exists_turn (hW a)
  refine ⟨G, hG₁, hG₂, fun u hu hturn μ n hμ hn => ?_⟩
  obtain ⟨g, ψ, f, μ', m, hg, hf, hμ', hμX, hold, hfk⟩ := hX.exists_class
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep ψ
  have hoff : ∀ i k, S.base ∉ range (D.curve i k) := fun i k h =>
    S.base_notMem (mem_iUnion₂.2 ⟨i, k, h⟩)
  have hn' := hf _ (hoff 0) (hoff 1) (hoff 2)
  have hpt : f (X.c.point 0) = f S.base := eq_of_mem_connectedComponentIn hf
    (S.source_subset ((X.isNeckTriple.shrunk.mem_source _).1 (X.c.point_mem 0)).1)
  have h := hWi x y v u u' hu hu' μ μ' n _ hμ hμ' hn hn' fun a Θc Θ' hΘc hΘ' z z' hz hz' => by
    obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall (G a)
    rw [← hturn a Θc Θ hΘc hΘ z z' hz hz', hG₃ a hu' hg hf hold hΘ' hΘ hz hz']
  rw [hpt] at hfk
  omega

end FurtherProofs.NeckTriangles

end
