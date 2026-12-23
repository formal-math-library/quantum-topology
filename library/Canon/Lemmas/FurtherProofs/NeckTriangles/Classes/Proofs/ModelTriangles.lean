/-
The classes of triangles of a stabilised triple from those of the torus.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleTranslate
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.DiscValue
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.IndexSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ClassBounds

/-!
# The parts of a class of triangles

A class of triangles of the model of a stabilised triple has a domain and angles of its corners.
The parts of the domain on the two sides of the neck are, up to constants, the domains of a class of
triangles of the triple and of one of the torus, and the index is the sum of the indices.  So what
is known about the classes of the torus holds for the model.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.diagram`: the torus with marked circles.

## Main results

* `FurtherProofs.NeckTriangles.MarkedCircles.hasOldTriangles`: the classes of the models.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.Stab FloerTheory.AbsoluteGrading HeegaardFloer
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- The torus with marked circles as a diagram. -/
abbrev MarkedCircles.diagram (T : MarkedCircles) : MultiDiagram 3 :=
  torusMultiDiagram (by norm_num) T.isTorusSystem

/-- The point of the torus of a generator of the model gives a generator of the torus. -/
theorem MarkedCircles.mem_torus (T : MarkedCircles) {D : MultiDiagram 3}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3}
    {x : D.Generator i j} {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    {e : AngleTorus} (h : x'.1 = gluePoint (oldMap c) (x.1, newMap c e)) :
    (SymmetricProductSpace.mk fun _ : Fin 1 => e) ∈
      torus (range ∘ T.diagram.curve i) ∩ torus (range ∘ T.diagram.curve j) :=
  ⟨⟨fun _ => e, fun _ => mem_range_of_gluePoint_mem_torus T.isTorusSystem x.2.1 (h ▸ x'.2.1), rfl⟩,
    ⟨fun _ => e, fun _ => mem_range_of_gluePoint_mem_torus T.isTorusSystem x.2.1 (h ▸ x'.2.2), rfl⟩⟩

/-- The marked points of the torus in the model. -/
theorem MarkedCircles.mark_mem (T : MarkedCircles) {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] {c : BoundaryCoordinates X 1}
    (hc : (c.coord 0).target = ball 0 4) (i : Fin T.size) :
    AngleTorus.proj (T.mark i) ∈ markDiscs T.mark (2 * T.radius) ∧
      AngleTorus.proj (T.mark i) ∈ (newMap c).source :=
  have h : AngleTorus.proj (T.mark i) ∈ markDiscs T.mark (2 * T.radius) :=
    ⟨T.mark i, mem_iUnion.2 ⟨i, mem_closedBall_self (mul_nonneg zero_le_two T.radius_pos.le)⟩, rfl⟩
  ⟨h, (mem_newMap_source_crossNbhd hc (crossNbhd_mono (by norm_num) (T.markDiscs_subset h))).1⟩

/-- **The classes of triangles of the models** come from those of the torus. -/
theorem MarkedCircles.hasOldTriangles {T : MarkedCircles} {b : ℕ → ℕ}
    (hT : ∀ {x : T.diagram.Generator 0 1} {y : T.diagram.Generator 1 2}
      {v : T.diagram.Generator 0 2} {e e₁ e₂ : AngleTorus}
      (_ : x.1 = SymmetricProductSpace.mk fun _ => e)
      (_ : y.1 = SymmetricProductSpace.mk fun _ => e₁)
      (_ : v.1 = SymmetricProductSpace.mk fun _ => e₂) (ψ : T.diagram.TriClass x y v)
      {f : AngleTorus → ℤ} (_ : HS.IsTriangleMultiplicities (T.diagram.curve 0) (T.diagram.curve 1)
        (T.diagram.curve 2) ψ f) {μ : ℤ} (_ : IsTriangleIndex (range ∘ T.diagram.curve 0)
          (range ∘ T.diagram.curve 1) (range ∘ T.diagram.curve 2) ψ μ),
      μ = 2 * f (torusCoordinates.point 0) + T.triangleIndex e e₁ e₂ ∧
        ∀ K : ℕ, (∀ i, -(K : ℤ) ≤
          f (AngleTorus.proj (T.mark i)) - f (torusCoordinates.point 0)) →
          ∀ i, f (AngleTorus.proj (T.mark i)) - f (torusCoordinates.point 0) ≤ b K) :
    T.HasOldTriangles b := by
  intro D hk c hc hdis x y v e e₁ e₂
  have hδ := T.isTorusSystem
  set M := modelMultiDiagram D c hc hdis hδ
  intro x' y' v' hx' hy' hv' ψ' g hg μ' hμ'
  set m : Fin D.k := ⟨0, by omega⟩
  by_contra hG
  obtain ⟨I, J, I', hI⟩ := exists_isSumData hc hdis hδ hk m
  obtain ⟨g₀, O, hψ', hconst⟩ := exists_isTriangleDomain (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) ψ'
  have hoff : ∀ {S : Type} {d : ℕ} {a : Fin d → Circle → S} {w : S}, (∀ k, w ∉ range (a k)) →
      w ∉ circleSet a := fun h hm => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact h k hk
  have hgg : ∀ q ∉ circleUnion M, g q = g₀ q := fun q hq =>
    have h := fun i => M.notMem_circle hq i
    (hψ'.multiplicity q (hoff (h 0)) (hoff (h 1)) (hoff (h 2)) _).1 (hg q (h 0) (h 1) (h 2))
  have hcl : ∀ i, IsClosed (circleSet (M.curve i)) := fun i =>
    have := M.isOfType.compactSpace
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((M.isCurveFamily_curve i).continuous k)).isClosed
  -- the parts of the domain and of its edges
  obtain ⟨f, f₂, hfc, hf₂c, hf, hf₂, hfA, hf₂B⟩ := exists_domainParts hc hdis hδ 0 1 2 fun q hq =>
    HS.eventually_eq_of_components (((hcl 0).union (hcl 1)).union (hcl 2)) hconst hq
  obtain ⟨oA, nA⟩ := hasEdgeEnds_parts hc hdis hδ 1 2 hf hf₂ x.2.1 v.2.1
    (hx' ▸ hv' ▸ hψ'.edgeA)
  obtain ⟨oC, nC⟩ := hasEdgeEnds_parts hc hdis hδ 0 1 hf hf₂ v.2.2 y.2.2
    (hv' ▸ hy' ▸ hψ'.edgeC)
  obtain ⟨oB, nB⟩ := hasEdgeEnds_parts hc hdis hδ 0 2 hf hf₂ y.2.1 x.2.2
    (hy' ▸ hx' ▸ hψ'.edgeB)
  -- the classes with these domains
  obtain ⟨ψ, κ, hψ⟩ := IsTriangleDomain.exists_of_edges (O := ⟨_, _, _, _, _, _⟩)
    (isPointedTriple_curve hk m (by decide) (by decide) (by decide)) D.d_pos
    (fun w _ w' hw' => eq_of_forall_eventually_eq hfA hw') oA oC oB
  obtain ⟨ψ₂, κ₂, hψ₂⟩ := IsTriangleDomain.exists_of_edges (O := ⟨_, _, _, _, _, _⟩)
    (isPointedTriple_curve (D := T.diagram) rfl 0 (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide)) one_pos (fun w _ w' hw' => eq_of_forall_eventually_eq hf₂B hw') nA nC nB
  -- their indices
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve 0)
    (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) (D.transverse 0 1 (by decide))
    (D.transverse 1 2 (by decide)) (D.transverse 0 2 (by decide)) ψ
  obtain ⟨μ₂, hμ₂, -⟩ := Polygon.existsUnique_isTriangleIndex (T.diagram.isCurveFamily_curve 0)
    (T.diagram.isCurveFamily_curve 1) (T.diagram.isCurveFamily_curve 2)
    (T.diagram.transverse 0 1 (by decide)) (T.diagram.transverse 1 2 (by decide))
    (T.diagram.transverse 0 2 (by decide)) ψ₂
  have hxW := mem_crossingPoints m (by decide) x.2
  have hyW := mem_crossingPoints m (by decide) y.2
  have hvW := mem_crossingPoints m (by decide) v.2
  have hxN := mem_crossingPoints (D := T.diagram) 0 (by decide) (T.mem_torus hx')
  have hyN := mem_crossingPoints (D := T.diagram) 0 (by decide) (T.mem_torus hy')
  have hvN := mem_crossingPoints (D := T.diagram) 0 (by decide) (T.mem_torus hv')
  have E := four_mul_triangleIndex hψ hI.old.index (hI.old.system 0) (hI.old.system 1)
    (hI.old.system 2) (D.transverse 0 1 (by decide)) (D.transverse 1 2 (by decide))
    (D.transverse 0 2 (by decide)) hxW hyW hvW hμ
  have E₂ := four_mul_triangleIndex hψ₂ hI.torus.index (hI.torus.system 0) (hI.torus.system 1)
    (hI.torus.system 2) (T.diagram.transverse 0 1 (by decide))
    (T.diagram.transverse 1 2 (by decide)) (T.diagram.transverse 0 2 (by decide)) hxN hyN hvN hμ₂
  have E' := four_mul_triangleIndex hψ' hI.sum.index (hI.sum.system 0) (hI.sum.system 1)
    (hI.sum.system 2) (M.transverse 0 1 (by decide)) (M.transverse 1 2 (by decide))
    (M.transverse 0 2 (by decide)) (mem_crossingPoints (D := M) m (by decide) x'.2)
    (mem_crossingPoints (D := M) m (by decide) y'.2)
    (mem_crossingPoints (D := M) m (by decide) v'.2) hμ'
  rw [← snoc_init (d := D.d) O] at E'
  have key := hI.index_eq (κ := -κ) (κ₂ := -κ₂)
    (fun k => ⟨mem_of_hasEdgeEnds oA hxW hvW k, mem_of_hasEdgeEnds oB hyW hxW k,
      mem_of_hasEdgeEnds oC hvW hyW k⟩)
    (fun k => ⟨mem_of_hasEdgeEnds nA hxN hvN k, mem_of_hasEdgeEnds nB hyN hxN k,
      mem_of_hasEdgeEnds nC hvN hyN k⟩)
    (fun p hp => by rw [hfc p hp]) (fun p hp _ => by rw [hf p hp]; ring)
    (fun y hy _ => by rw [hf₂ y hy]; ring) E E₂ E'
  obtain ⟨hT₁, hT₂⟩ := hT (x := ⟨_, T.mem_torus hx'⟩) (y := ⟨_, T.mem_torus hy'⟩)
    (v := ⟨_, T.mem_torus hv'⟩) rfl rfl rfl ψ₂ (f := fun p => f₂ p + κ₂)
    (fun w h₁ h₂ h₃ => (hψ₂.multiplicity w (hoff h₁) (hoff h₂) (hoff h₃) _).2 rfl) hμ₂
  refine hG ⟨ψ, fun p => f p + κ, μ, -κ,
    fun i => f₂ (AngleTorus.proj (T.mark i)) - f₂ (torusCoordinates.point 0),
    fun w h₁ h₂ h₃ => (hψ.multiplicity w (hoff h₁) (hoff h₂) (hoff h₃) _).2 rfl, hμ, ?_,
    fun p hp hpD => ?_, fun i => ?_, fun K hK => ?_⟩
  · rw [key, hT₁, hf₂c]
    ring
  · rw [hgg _ (oldMap_notMem_circleUnion hδ hp hpD), hf p hp]
    ring
  · rw [hgg _ (newMap_notMem_circleUnion T (T.mark_mem hc i).1), hf₂ _ (T.mark_mem hc i).2, hf₂c]
    ring
  · simpa only [add_sub_add_right_eq_sub] using hT₂ K
      (by simpa only [add_sub_add_right_eq_sub] using hK)

end FurtherProofs.NeckTriangles

end
