/-
The skeins of framed links over a plane region are the skeins of the link diagrams in the region.
-/
import Canon.Lemmas.Homfly.DiagramSkein.ToDiagrams

/-!
# The skeins of framed links and the skeins of diagrams

For a plane surface `F` the skein of the framed links over `F` is the skein of the oriented link
diagrams in the interior of `F`: a diagram stands for the link over it with the vertical framing.

## Main results

* `Homfly.exists_diagramSkein_equiv`: the isomorphism, for the relations of a crossing and a curl.
* `Homfly.exists_closedSkein_equiv`: the isomorphism, with the relation of a trivial circle.
-/

open Diagram Set
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

variable {F : Set ℂ}

/-- The curves of a framed link over `F` are its core. -/
theorem hasCore_link (L : ClosedLink F) : HasCore L L.2.link := by
  have e : unitCurves L.2.link = fun i => (L.1.2.2.2 i).1 := funext₂ fun i t => by
    rw [unitCurves, L.2.link_apply, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  refine ⟨fun i => (L.1.2.2.2 i).2, e.symm ▸ ⟨L.2.isFramed, L.2.2.2.2.2.2.2.1⟩, ?_⟩
  have : IsEmpty (Fin L.1.1) := by
    rw [IsEmbeddingFamily.arcs_eq_zero L.2]
    infer_instance
  rw [e, SkeinStructure.BandBridge.points_closedCurves, FramedCurves.points, iUnion_of_empty,
    empty_union]

/-- A framed link over a diagram has the diagram. -/
theorem LiesOver.exists_hasDiagram {L : ClosedLink F} {n : ℕ} {D : PlaneDiagram n}
    (h : LiesOver L D) :
    ∃ D' : PlaneDiagram L.1.2.1, HasDiagram L D' ∧ (⟨_, D'⟩ : Σ n, PlaneDiagram n) = ⟨_, D⟩ := by
  obtain ⟨K, hK, e⟩ := h
  obtain ⟨L, hL⟩ := L
  dsimp only at e
  subst e
  have hKL : hL.link = K := Knot.Link.ext fun i t => by
    rw [hL.link_apply]
    show K i (2 * Real.pi * (t / (2 * Real.pi))) = K i t
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hin := hL.link_mem
  rw [hKL] at hin
  exact ⟨D, ⟨fun _ => K, fun i => (K.contDiff i).comp contDiff_snd, fun _ => hin, hKL.symm, hK⟩,
    rfl⟩

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- The class of a framed link and that of a framed link over its diagram. -/
theorem HasDiagram.mk_eq {L L' : ClosedLink F} {D : PlaneDiagram L.1.2.1} (h : HasDiagram L D)
    (h' : LiesOver L' D) : CrossingCurlSkein.mk x v z L =
      (x * v⁻¹) ^ (L.1.writhe - D.writhe) • CrossingCurlSkein.mk x v z L' := by
  have hD := h.mem
  obtain ⟨G, hG, hin, h0, h1⟩ := h
  obtain ⟨K, hK, hLK⟩ := h'.exists_hasCore
  rw [← h'.writhe_eq]
  exact mk_eq_of_hasCore hLK (hasCore_link L) ((JoinedOver.of_isProjectionOf hD hK h1).trans
    (JoinedOver.symm ⟨G, hG, hin, h0, rfl⟩))

variable (F x v z)

/-- **The skein of framed links over a plane surface is the skein of the diagrams in it**, for the
relations of a crossing and a curl: a diagram goes to the links over it with the vertical
framing. -/
theorem exists_diagramSkein_equiv :
    ∃ e : DiagramSkein (planeInterior F) x v z ≃ₗ[R] CrossingCurlSkein F x v z,
      ∀ (D : DiagramIn (planeInterior F)) (L : ClosedLink F), LiesOver L D.1.2 →
        e (DiagramSkein.mk x v z D) = CrossingCurlSkein.mk x v z L := by
  obtain ⟨f, hf⟩ := exists_toLinks F x v z
  obtain ⟨g, hg⟩ := exists_toDiagrams F x v z
  refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext fun s => ?_) ?_, hf⟩
  · rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction s using CrossingCurlSkein.induction_mk with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r L =>
      obtain ⟨D, hD⟩ := exists_hasDiagram L
      obtain ⟨L', hL'⟩ := exists_liesOver hD.mem
      rw [map_smul, map_smul, hg L D hD, LinearMap.map_smul_of_tower, hf ⟨⟨_, D⟩, hD.mem⟩ L' hL',
        hD.mk_eq hL']
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D c => ?_)
    obtain ⟨L, hL⟩ := exists_liesOver D.2
    obtain ⟨D', hD', e⟩ := hL.exists_hasDiagram
    have hw : D'.writhe = D.1.2.writhe := congrArg (fun d : Σ n, PlaneDiagram n => d.2.writhe) e
    have he : (⟨⟨_, D'⟩, hD'.mem⟩ : DiagramIn (planeInterior F)) = D := Subtype.ext e
    show g (f (DiagramSkein.proj _ x v z (Finsupp.single D c))) = DiagramSkein.proj _ x v z _
    rw [DiagramSkein.proj_single, map_smul, map_smul, hf D L hL, hg L D' hD', hL.writhe_eq, hw,
      sub_self, zpow_zero, one_smul, he]

/-- **The skein of framed links over a plane surface is the skein of the diagrams in it**, with the
relation of a trivial circle: a diagram goes to the links over it with the vertical framing. -/
theorem exists_closedSkein_equiv :
    ∃ e : (DiagramSkein (planeInterior F) x v z ⧸
        Submodule.span R (diagramCircleRelators (planeInterior F) x v z)) ≃ₗ[R] ClosedSkein F x v z,
      ∀ (D : DiagramIn (planeInterior F)) (L : ClosedLink F), LiesOver L D.1.2 →
        e (Submodule.Quotient.mk (DiagramSkein.mk x v z D)) = ClosedSkein.mk x v z L := by
  obtain ⟨e, he⟩ := exists_diagramSkein_equiv F x v z
  have hker : (Submodule.span R (diagramCircleRelators (planeInterior F) x v z)).map
      (e : DiagramSkein (planeInterior F) x v z →ₗ[R] CrossingCurlSkein F x v z) =
        LinearMap.ker (CrossingCurlSkein.toClosedSkein F x v z) := by
    rw [CrossingCurlSkein.ker_toClosedSkein]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨g, D, D', hg, h, h', ha, rfl⟩, rfl⟩
      obtain ⟨φ, L, hφ, hL, hP, ha'⟩ := exists_liesOver_of_showsFromAbove hg
        (P := ![∅, trivialCircle]) (D := ![D, D'])
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> assumption) (by
          have h : ∀ k, SameOff g D.1.2 ((![D, D'] : Fin 2 → _) k).1.2 := fun k => by
            fin_cases k
            exacts [rfl, ha]
          exact fun k l => (h k).symm.trans (h l))
      refine Submodule.subset_span ⟨φ, L 0, L 1, hφ, hP 0, hP 1, ha' 0 1, ?_⟩
      rw [LinearEquiv.coe_coe, map_sub, map_smul, map_smul, he D (L 0) (hL 0), he D' (L 1) (hL 1)]
    · rintro _ ⟨φ, T, T', hφ, h, h', hag, rfl⟩
      obtain ⟨g, D, hg, hD, hP, hoff⟩ := exists_hasDiagram_of_showsPicture hφ
        (P := ![∅, trivialCircle]) (L := ![T, T'])
        (Or.inr fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> assumption) (by
          have h : ∀ k, AgreeOff φ T.1 ((![T, T'] : Fin 2 → _) k).1 := fun k => by
            fin_cases k
            exacts [rfl, hag]
          exact fun k l => (h k).symm.trans (h l))
      obtain ⟨φ', L, hφ', hL, hP', hoff'⟩ := exists_liesOver_of_showsFromAbove hg
        (P := ![∅, trivialCircle]) (D := fun k => ⟨⟨_, D k⟩, (hD k).mem⟩)
        (fun k => by fin_cases k <;> simp) hP hoff
      have w1 := writhe_eq_of_trivialCircle hφ.1 h h' hag
      have w2 := writhe_eq_of_trivialCircle hφ'.1 (hP' 0) (hP' 1) (hoff' 0 1)
      rw [(hL 0).writhe_eq, (hL 1).writhe_eq] at w2
      obtain ⟨k, hk⟩ : ∃ k, T.1.writhe - (D 0).writhe = k := ⟨_, rfl⟩
      have e0 : CrossingCurlSkein.mk x v z T = (x * v⁻¹) ^ k • CrossingCurlSkein.mk x v z (L 0) :=
        hk ▸ (hD 0).mk_eq (hL 0)
      have e1 : CrossingCurlSkein.mk x v z T' = (x * v⁻¹) ^ k • CrossingCurlSkein.mk x v z (L 1) :=
        (congrArg₂ (· - ·) w1 w2).trans hk ▸ (hD 1).mk_eq (hL 1)
      rw [e0, e1, smul_comm _ (_ ^ k), smul_comm _ (_ ^ k), ← smul_sub]
      refine Submodule.smul_mem _ (((x * v⁻¹) ^ k : Rˣ) : R) ⟨_, Submodule.subset_span ⟨g,
        ⟨⟨_, D 0⟩, (hD 0).mem⟩, ⟨⟨_, D 1⟩, (hD 1).mem⟩, hg, hP 0, hP 1, hoff 0 1, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, map_sub, map_smul, map_smul, he _ (L 0) (hL 0), he _ (L 1) (hL 1)]
  exact ⟨(Submodule.Quotient.equiv _ _ e hker).trans (LinearMap.quotKerEquivOfSurjective _
    (CrossingCurlSkein.toClosedSkein_surjective F x v z)), fun D L hL =>
    congrArg (CrossingCurlSkein.toClosedSkein F x v z) (he D L hL)⟩

end Homfly
