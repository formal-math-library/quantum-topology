/-
The map from the skein of diagrams to the skein of framed links over a plane region.
-/
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Homfly.DiagramSkein.DiagramClass
import Canon.Lemmas.Homfly.DiagramSkein.FramingFactor
import Canon.Lemmas.Homfly.DiagramSkein.LinksOverDiagrams

/-!
# From diagrams to framed links

A diagram in a plane surface `F` goes to the link over it with the vertical field.  The relations
between diagrams hold between these links.

## Main results

* `Homfly.exists_liesOver`: every diagram in `F` has a framed link over it.
* `Homfly.exists_toLinks`: the linear map of skeins.
-/

open Diagram Set SkeinStructure.BandBridge
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {n : ℕ} {D D' : PlaneDiagram n} {L L' : ClosedLink F}

/-- Every diagram in `F` has a framed link over it. -/
theorem exists_liesOver (hD : ∀ i t, D i t ∈ planeInterior F) :
    ∃ L : ClosedLink F, LiesOver L D := by
  obtain ⟨K, hK⟩ := D.exists_isProjectionOf
  exact ⟨⟨_, isSurfaceTangle_of_isProjectionOf hK hD⟩, K, hK, rfl⟩

/-- The core of a framed link over a diagram. -/
theorem LiesOver.exists_hasCore (h : LiesOver L D) :
    ∃ K : Knot.Link (𝓡 3) R3 n, D.IsProjectionOf K ∧ HasCore L K := by
  obtain ⟨K, hK, e⟩ := h
  obtain ⟨L, hL⟩ := L
  dsimp only at e
  subst e
  refine ⟨K, hK, fun _ _ => vertical, ⟨hL.isFramed, hL.2.2.2.2.2.2.1⟩, ?_⟩
  rw [points_closedCurves]
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin n, framedPointsOn _ _ univ) = _
  rw [iUnion_of_empty, empty_union]
  rfl

/-- The writhe of a framed link over a diagram. -/
theorem LiesOver.writhe_eq (h : LiesOver L D) : L.1.writhe = D.writhe := by
  obtain ⟨K, hK, e⟩ := h
  obtain ⟨L, hL⟩ := L
  dsimp only at e
  subst e
  refine Writhe.writhe_vertical_eq hL.isFramed ?_
  convert hK using 1
  refine Knot.Link.ext fun i t => ?_
  show K i (2 * Real.pi * (t / (2 * Real.pi))) = K i t
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- Renumbering the curves of the core. -/
theorem HasCore.reindex {K : Knot.Link (𝓡 3) R3 n} (h : HasCore L K) (σ : Equiv.Perm (Fin n)) :
    HasCore L (K.reindex σ) := by
  obtain ⟨f, hf, e⟩ := h
  refine ⟨fun i => f (σ i), isCurvesIn_unitCurves (fun i t => ?_) (fun i => hf.1.contDiff_field _)
    (fun i => hf.1.periodic_field _) fun i t => hf.1.indep (σ i) t, ?_⟩
  · have h1 := hf.2 (σ i) (t / (2 * Real.pi))
    rwa [unitCurves, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
  · rw [e, points_closedCurves, points_closedCurves]
    exact (iUnion_congr_of_surjective σ σ.surjective fun _ => rfl).symm

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- **Framed links over two diagrams** of joined links. -/
theorem LiesOver.mk_eq (h : LiesOver L D) (h' : LiesOver L' D')
    (hD : ∀ i t, D i t ∈ planeInterior F) (hD' : ∀ i t, D' i t ∈ planeInterior F)
    {K K' : Knot.Link (𝓡 3) R3 n} (hK : D.IsProjectionOf K) (hK' : D'.IsProjectionOf K')
    (σ : Equiv.Perm (Fin n)) (hj : JoinedOver (planeInterior F) (K.reindex σ) K') :
    CrossingCurlSkein.mk x v z L' =
      (x * v⁻¹) ^ (D'.writhe - D.writhe) • CrossingCurlSkein.mk x v z L := by
  obtain ⟨C, hC, hLC⟩ := h.exists_hasCore
  obtain ⟨C', hC', hLC'⟩ := h'.exists_hasCore
  rw [← h.writhe_eq, ← h'.writhe_eq]
  exact mk_eq_of_hasCore (hLC.reindex σ) hLC'
    (((JoinedOver.of_isProjectionOf hD hC hK).reindex σ).trans
      (hj.trans (JoinedOver.of_isProjectionOf hD' hK' hC')))

/-- Framed links over one diagram have one class. -/
theorem LiesOver.mk_eq_mk (h : LiesOver L D) (h' : LiesOver L' D)
    (hD : ∀ i t, D i t ∈ planeInterior F) :
    CrossingCurlSkein.mk x v z L' = CrossingCurlSkein.mk x v z L := by
  obtain ⟨K, hK, -⟩ := h.exists_hasCore
  rw [h.mk_eq h' hD hD hK hK 1 (JoinedOver.refl fun i t => hK.1 i t ▸ hD i t), sub_self, zpow_zero,
    one_smul]

/-- Framed links over diagrams that differ by a move in a round disc in `F`. -/
theorem LiesOver.mk_eq_of_isReidemeisterMove (h : LiesOver L D) (h' : LiesOver L' D')
    (hD : ∀ i t, D i t ∈ planeInterior F) (hD' : ∀ i t, D' i t ∈ planeInterior F)
    (hm : D.IsReidemeisterMove D') (hU : DifferInDisc (planeInterior F) D D') :
    CrossingCurlSkein.mk x v z L' =
      (x * v⁻¹) ^ (D'.writhe - D.writhe) • CrossingCurlSkein.mk x v z L := by
  obtain ⟨G, hG, hK, hK', hseg⟩ := hm.exists_family
  refine h.mk_eq h' hD hD' hK hK' 1 ⟨G, hG, fun u i t => ?_, rfl, rfl⟩
  obtain ⟨c, r, hc, h⟩ := hU
  obtain e | ⟨h1, h2⟩ := h i t
  · have h3 := hseg u i t
    rw [← e, segment_same] at h3
    exact h3.symm ▸ hD i t
  · exact hc ((convex_closedBall c r).segment_subset h1 h2 (hseg u i t))

variable (F x v z)

/-- **From diagrams to framed links**: the linear map of skeins that takes a diagram to the framed
links over it. -/
theorem exists_toLinks : ∃ f : DiagramSkein (planeInterior F) x v z →ₗ[R] CrossingCurlSkein F x v z,
    ∀ (D : DiagramIn (planeInterior F)) (L : ClosedLink F), LiesOver L D.1.2 →
      f (DiagramSkein.mk x v z D) = CrossingCurlSkein.mk x v z L := by
  choose l hl using fun D : DiagramIn (planeInterior F) => exists_liesOver D.2
  let e := Finsupp.linearCombination R fun D => CrossingCurlSkein.mk x v z (l D)
  have he : ∀ D c, e (Finsupp.single D c) = c • CrossingCurlSkein.mk x v z (l D) := fun D c =>
    Finsupp.linearCombination_single ..
  have hL : ∀ (D : DiagramIn (planeInterior F)) (L : ClosedLink F), LiesOver L D.1.2 →
      CrossingCurlSkein.mk x v z (l D) = CrossingCurlSkein.mk x v z L :=
    fun D L h => h.mk_eq_mk (hl D) D.2
  have hle : Submodule.span R (diagramRelators (planeInterior F) x v z) ≤ LinearMap.ker e := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨n, D, D', hD, hD', h, rfl⟩ | ⟨n, D, D', hD, hD', c, r, i, a, b, s, t, h, hU, rfl⟩) |
      ⟨g, D₁, D₂, D₃, hg, h₁, h₂, h₃, h₁₂, h₁₃, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, he]
    · rw [one_smul, one_smul, sub_eq_zero]
      obtain h | ⟨h, hU⟩ := h
      · obtain ⟨K, hK⟩ := D.exists_isProjectionOf
        obtain ⟨σ, K', hK', hj⟩ := h.exists_joinedOver hD hK
        have key := (hl ⟨⟨n, D⟩, hD⟩).mk_eq (hl ⟨⟨n, D'⟩, hD'⟩) hD hD' hK hK' σ hj (x := x) (v := v)
          (z := z)
        rw [h.planeIsotopic.writhe_eq, sub_self, zpow_zero, one_smul] at key
        exact key.symm
      · have key := (hl ⟨⟨n, D⟩, hD⟩).mk_eq_of_isReidemeisterMove (hl ⟨⟨n, D'⟩, hD'⟩) hD hD'
          (Or.inr h) hU (x := x) (v := v) (z := z)
        rw [h.elim PlaneDiagram.IsOmega2.writhe_eq PlaneDiagram.IsOmega3.writhe_eq, sub_self,
          zpow_zero, one_smul] at key
        exact key.symm
    · have key := (hl ⟨⟨n, D⟩, hD⟩).mk_eq_of_isReidemeisterMove (hl ⟨⟨n, D'⟩, hD'⟩) hD hD'
        (Or.inl (Or.inl ⟨c, r, i, a, b, s, t, h⟩)) hU (x := x) (v := v) (z := z)
      rw [h.writhe_eq, add_sub_cancel_left] at key
      rw [one_smul, sub_eq_zero]
      exact key
    · obtain ⟨φ, L, hφ, hLD, hP, ha⟩ := exists_liesOver_of_showsFromAbove hg
        (P := ![positiveCrossing, negativeCrossing, orientedSmoothing]) (D := ![D₁, D₂, D₃])
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> assumption) (by
          have h : ∀ k, SameOff g D₁.1.2 ((![D₁, D₂, D₃] : Fin 3 → _) k).1.2 := fun k => by
            fin_cases k
            exacts [rfl, h₁₂, h₁₃]
          exact fun k l => (h k).symm.trans (h l))
      rw [hL D₁ (L 0) (hLD 0), hL D₂ (L 1) (hLD 1), hL D₃ (L 2) (hLD 2)]
      have key : CrossingCurlSkein.proj F x v z _ = 0 := CrossingCurlSkein.proj_eq_zero_iff.2
        (Submodule.subset_span
          (Or.inl ⟨φ, L 0, L 1, L 2, hφ, hP 0, hP 1, hP 2, ha 0 1, ha 0 2, rfl⟩))
      simpa only [map_sub, CrossingCurlSkein.proj_single] using key
  exact ⟨Submodule.liftQ _ e hle, fun D L h => (Submodule.liftQ_apply _ _ _).trans
    ((he D 1).trans ((one_smul R _).trans (hL D L h)))⟩

end Homfly
