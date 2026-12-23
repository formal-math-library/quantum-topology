import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorEvaluation
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorPresentable
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.JointlyRightMap
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightPreimage
import Canon.Lemmas.InfinityCat.PrLDuality.RightMaps
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection

/-!
# Inverters of transformations of right adjoints

Let `η` be a transformation between two morphisms `X ⟶ Y` of `PrR`.  The objects of `X` at which
`η` is invertible form a presentable infinity-category whose inclusion is in `PrR`: they are the
preimage of the invertible arrows under the map to the arrows of `Y` (compare Lurie, *Higher
topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.isRightMap_evalAt_arrow`: the ends of arrows are right adjoints.
* `InfinityCat.exists_isPresentable_inverter`: the inverter.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- The evaluations of arrows at their ends are morphisms of `PrR`. -/
theorem isRightMap_evalAt_arrow (hY : IsPresentable.{w} Y) (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsRightMap.{w} (SSet.evalAt Y k : (ihom Δ[1]).obj Y ⟶ Y) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have hJ : ∀ n, Small.{w} ((Δ[1] : SSet.{u}).obj n) := fun n => by
    obtain ⟨⟨m⟩⟩ := n
    exact Countable.toSmall _
  obtain ⟨F, ⟨adj⟩⟩ := exists_leftAdjoint_evalAt hJ hY.1 k
  exact isRightMap_of_adjunction hY (isPresentable_functors hJ hY) adj

/-- The objects of arrows out of values of an identity are a morphism of `PrR`, and so are the
targets. -/
theorem isRightMap_arrowsFrom_id (hY : IsPresentable.{w} Y) :
    IsRightMap.{w} (arrowsFrom.base (𝟙 Y)) ∧ IsRightMap.{w} (arrowsFrom.π (𝟙 Y)) := by
  have : Quasicategory (arrowsFrom (𝟙 Y)) := arrowsFrom.quasicategory_arrowsFrom
  have : IsIso (pullback.snd (𝟙 Y) (arrowEnd Y 0)) := inferInstance
  have hs := IsEquivalence.isRightMap.{w}
    (isEquivalence_of_isIso (pullback.snd (𝟙 Y) (arrowEnd Y 0)))
  have he : ∀ i : Fin 2, IsRightMap.{w}
      (pullback.snd (𝟙 Y) (arrowEnd Y 0) ≫ arrowEnd Y i) := fun i =>
    isRightMap_comp hs (arrowEnd_eq_evalAt Y i ▸ isRightMap_evalAt_arrow hY _)
  refine ⟨?_, he 1⟩
  rw [arrowsFrom.base, ← Category.comp_id (pullback.fst _ _), pullback.condition]
  exact he 0

/-- **The inverter of a transformation of right adjoints is presentable.** -/
theorem exists_isPresentable_inverter (hX : IsPresentable.{w} X) (hY : IsPresentable.{w} Y)
    (η : X ⊗ Δ[1] ⟶ Y) (h₀ : IsRightMap.{w} (ι₀ ≫ η)) (h₁ : IsRightMap.{w} (ι₁ ≫ η))
    {P : Set (X _⦋0⦌)} (hP : ∀ x, x ∈ P ↔ IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)))) :
    IsPresentable.{w} (fullSubcomplex X P : SSet.{u}) ∧
      IsRightMap.{w} (fullSubcomplex X P).ι := by
  have : Quasicategory (arrowsFrom (𝟙 Y)) := arrowsFrom.quasicategory_arrowsFrom
  have hid : SSet.PreservesSmallColimits.{w} (𝟙 Y) :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ h => by simpa using h
  obtain ⟨hA, hbase, hπ⟩ := arrowsFrom.cocontinuous hY.1 hY.1 hid
  obtain ⟨hbaseR, hπR⟩ := isRightMap_arrowsFrom_id hY
  have hArr : IsPresentable.{w} (arrowsFrom (𝟙 Y)) := arrowsFrom.isPresentable hY hY hid
  let U : Bool → (arrowsFrom (𝟙 Y) ⟶ Y) := fun b =>
    bif b then arrowsFrom.π (𝟙 Y) else arrowsFrom.base (𝟙 Y)
  have detect : ∀ {Z : SSet.{u}} [Quasicategory Z] (G : Z ⟶ arrowsFrom (𝟙 Y)),
      IsRightMap.{w} (G ≫ arrowsFrom.base (𝟙 Y)) → IsRightMap.{w} (G ≫ arrowsFrom.π (𝟙 Y)) →
      IsRightMap.{w} G := fun G hb hp =>
    isRightMap_of_forall_comp (U := U) hArr
      (fun e he => arrowsFrom.isInvertibleEdge_of_base_π e (he false) (he true))
      (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
      fun b => by cases b <;> assumption
  let Q := arrowsFrom.invertibleVertices (𝟙 Y)
  let E : X ⟶ arrowsFrom (𝟙 Y) := arrowsFrom.mk (ι₀ ≫ η) η (Category.comp_id _).symm
  have hE : IsRightMap.{w} E := detect E
    (by rw [arrowsFrom.mk_base]; exact h₀)
    (by rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk]; exact h₁)
  let j := (fullSubcomplex (arrowsFrom (𝟙 Y)) Q).ι
  have htf : trivialFibrations (j ≫ arrowsFrom.base (𝟙 Y)) :=
    arrowsFrom.trivialFibrations_invertiblePart_base
  have hC : IsPresentable.{w} (fullSubcomplex (arrowsFrom (𝟙 Y)) Q : SSet.{u}) :=
    (isPresentable_iff_of_trivialFibration htf).2 hY
  have hb : IsRightMap.{w} (j ≫ arrowsFrom.base (𝟙 Y)) :=
    (isEquivalence_of_trivialFibration _ fun n =>
      htf _ (MorphismProperty.monomorphisms.infer_property _)).isRightMap
  have hj : IsRightMap.{w} j := detect j hb (hb.of_areNaturallyEquivalent
    ⟨arrowsFrom.homotopy j,
      by rw [arrowsFrom.ι₀_homotopy, Category.comp_id],
      arrowsFrom.ι₁_homotopy j, fun v => by
        refine isInvertibleEdge_of_edge_eq ?_ ((vertex_mem_fullSubcomplex_iff (P := Q) _).1 v.2)
        rw [arrowsFrom.edge_component_homotopy]
        refine congrArg SSet.yonedaEquiv ?_
        rw [show arrowsFrom.homotopy j = j ▷ Δ[1] ≫ arrowsFrom.homotopy (𝟙 _) by
          rw [← arrowsFrom.homotopy_comp, Category.comp_id], lift_whiskerRight_assoc, const_comp]
        rfl⟩)
  have key := exists_isPresentable_preimage hX hArr hE
    (fun e he hx => arrowsFrom.mem_invertibleVertices_of_invertible e he hx) hC hj
  suffices hPQ : P = E.app _ ⁻¹' Q by exact hPQ ▸ key
  ext x
  rw [hP, Set.mem_preimage]
  have e : (arrowsFromEdge (E.app _ x)).edge =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η) := by
    rw [arrowsFrom.edge_component_homotopy]
    refine congrArg SSet.yonedaEquiv ?_
    conv_rhs => rw [← arrowsFrom.homotopy_mk (F := 𝟙 Y) (ι₀ ≫ η) η (Category.comp_id _).symm]
    rw [show arrowsFrom.mk (F := 𝟙 Y) (ι₀ ≫ η) η (Category.comp_id _).symm = E ≫ 𝟙 _ from
      (Category.comp_id E).symm, arrowsFrom.homotopy_comp, lift_whiskerRight_assoc, const_comp]
  exact ⟨isInvertibleEdge_of_edge_eq e.symm, isInvertibleEdge_of_edge_eq e⟩

end InfinityCat
