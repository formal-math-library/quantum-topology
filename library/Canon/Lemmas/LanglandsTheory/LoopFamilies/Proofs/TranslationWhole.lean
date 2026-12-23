import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.SliceDimension
import Canon.Lemmas.LanglandsTheory.Translations.CoordinatePush
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.Translations.Separation

/-!
# The position of translation points at rational points

A coordinate at a moving point is the uniformiser up to a unit at each rational point, so there the
translation point of a cocharacter has that cocharacter as the position of the whole.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.LoopFamilies.hasStepPosition_of_move`: one move gives the position.
* `LanglandsTheory.LoopFamilies.hasStepPosition_translationPoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra InfinityCat LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.Translations
open LanglandsTheory.Hecke (topNode le_topNode ChainFibre chainBase outputPart)
open LanglandsTheory.ChainMoves
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x₀)} {ht : IsUniformizerAt x₀ t}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- **One move gives the position of a step.** -/
theorem hasStepPosition_of_move {A : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {hA : ∀ i, A.points i = constantPoint x₀ (A.algebra : Type u)}
    {e : A.algebra ≅ CommAlgCat.of k k} {c c' : ChainNode A.operation} {l : Λ →+ ℤ}
    {h : (colour A.operation).isHecke = true}
    {s₀ : Disc A (aroundAll c ∅) ⟶ (A.torsor (aroundAll c ∅)).tot}
    {hs₀ : s₀ ≫ (A.torsor (aroundAll c ∅)).proj = 𝟙 _}
    {s₁ : Disc A (aroundAll c' ∅) ⟶ (A.torsor (aroundAll c' ∅)).tot}
    {hs₁ : s₁ ≫ (A.torsor (aroundAll c' ∅)).proj = 𝟙 _} {b₀ : Disc A (topNode h) ⟶ hopfGroup k H}
    (hb₀ : IsMove (le_topNode h c ∅) (le_topNode h c' ∅) hs₀ hs₁ b₀)
    (hl : loopQuotientPoint k H (CommAlgCat.of k k) (pointMap
      ((groundLaurentSeries e).toAlgHom.comp (topCoordinates hA ht h).toAlgHom) b₀) ∈
        P.arcOrbit l) :
    HasStepPosition ht P hA e c c' l := by
  intro hh s hs s' hs' b hb
  obtain rfl : hh = h := rfl
  obtain ⟨a₀, ha₀, -⟩ := existsUnique_lift_act (A.torsor _) s₀ s (hs₀.trans hs.symm)
  obtain ⟨a₁, ha₁, -⟩ := existsUnique_lift_act (A.torsor _) s₁ s' (hs₁.trans hs'.symm)
  have key : IsMove (le_topNode hh c ∅) (le_topNode hh c' ∅) hs hs'
      ((discMap (le_topNode hh c ∅) ≫ a₀)⁻¹ * (b₀ * (discMap (le_topNode hh c' ∅) ≫ a₁))) :=
    isMove_congr ha₀ ha₁ ((hb₀.act_right a₁).act_left a₀)
  obtain rfl := hb.unique key
  let ψ := (topCoordinates hA ht hh).trans (groundLaurentSeries e)
  replace hl : loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ.toAlgHom b₀) ∈
    P.arcOrbit l := hl
  have arc : ∀ (d : ChainNode A.operation) (a : Disc A (aroundAll d ∅) ⟶ hopfGroup k H),
      pointMap ψ.toAlgHom (discMap (le_topNode hh d ∅) ≫ a) = ArcGroup.toLoopGroup k H k
        (testPointsEquiv ((cutCoordinates hA ht d).trans (groundPowerSeries e)) a) := fun d a => by
    rw [pointMap_toAlgHom]
    exact testPointsEquiv_comp (groundCoordinates_restrict ht hA e d) a
  change loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ.toAlgHom _) ∈ _
  rw [map_mul, map_mul, map_inv, arc, arc, ← map_inv]
  refine P.arc_mul_mem_arcOrbit l _ ?_
  refine (congrArg (· ∈ P.arcOrbit l) ?_).mpr hl
  refine loopQuotientPoint_ground_eq_iff.2
    ⟨(testPointsEquiv ((cutCoordinates hA ht c').trans (groundPowerSeries e)) a₁)⁻¹, ?_⟩
  rw [map_inv]
  group

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- All steps of the whole sum to the cocharacter. -/
theorem stepsSum_endNode (p : ℕ) (c : Λ →+ ℤ) :
    stepsSum (fun _ : Fin 1 => c)
        (ChainPoint.endNode (isHecke_outputPart.{u} p)).inputs -
      stepsSum (fun _ : Fin 1 => c) (ChainPoint.startNode (isHecke_outputPart.{u} p)).inputs =
      c := by
  have h : (ChainPoint.endNode (isHecke_outputPart.{u} p)).inputs = (Set.univ : Set (Fin 1)) :=
    Set.eq_univ_of_forall fun a => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) a 0)⟩
  rw [h, stepsSum_univ, show (ChainPoint.startNode (isHecke_outputPart.{u} p)).inputs =
    (∅ : Set (Fin 1)) from rfl, stepsSum_empty, sub_zero, Fin.sum_univ_one]

/-- In the coordinates a generator of the ideal of the graph is the variable up to a unit. -/
theorem exists_unit_mul_X_of_span {D : PuncturedDiscData X} [Unique {p // p ∈ D.points}]
    [IsDomain D.algebra] (hx : pointTuple D default = constantPoint x₀ D.algebra)
    (hD : D.punctured = ∅) {a : (functionsFunctor.obj D : Type u)}
    (ha : graphsFunctionsIdeal D = Ideal.span {a}) :
    ∃ u : (D.algebra : Type u)⟦X⟧ˣ,
      functionsEquiv ht hx hD a = PowerSeries.X * (u : (D.algebra : Type u)⟦X⟧) := by
  have h := map_discKer_functionsEquiv ht hx hD
  have e : (graphsFunctionsIdeal D).map (functionsEquiv ht hx hD).toAlgHom.toRingHom =
      Ideal.span {PowerSeries.X} := by
    refine (Ideal.map_map _ _).trans (Eq.trans (congrArg Ideal.span ?_) h)
    exact Set.image_congr fun r _ => congrArg _ (restrictFunctions_apply D r).symm
  rw [ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at e
  obtain ⟨u, hu⟩ := e.symm
  exact ⟨u, hu.symm⟩

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The whole of a translation point at a coordinate has the position of its cocharacter** at
every rational point. -/
theorem hasStepPosition_translationPoint {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {v : (functionsFunctor.obj ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ}
    {ϖ : discRing ((offNode (isHecke_outputPart p)).disc fun _ => x).tuple}
    (hgen : ∀ i, pointDiscIdeal ((offNode (isHecke_outputPart p)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt ((offNode (isHecke_outputPart p)).disc fun _ => x).tuple
      ((offNode (isHecke_outputPart p)).disc fun _ => x).puncturedLabels).hom ϖ) {c : Λ →+ ℤ}
    {V : ChainFibre k H X (outputPart (stepsOperation p))} (g : translationPoint P v c ⟶ V)
    (hV : ∀ i, V.1.points i = constantPoint x₀ (V.1.algebra : Type u))
    (e : V.1.algebra ≅ CommAlgCat.of k k) :
    HasStepPosition ht P hV e (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart p)))
      (nodeAt V.2.symm (ChainPoint.endNode (isHecke_outputPart p))) c := by
  let ρ := outputPart (stepsOperation.{u} p)
  let hρ : (colour ρ).isHecke = true := isHecke_outputPart p
  let C := loopsChain (G := hopfGroup k H) hρ x (cocharacterLoops P (fun _ => c) v)
  let f : ChainPoint.Hom C V.1 := g.1
  have hW : (colour V.1.operation).isHecke = true := isHecke_of_eq V.2 hρ
  have e₀ := lift_fibreHom g (ChainPoint.startNode hρ)
  have e₁ := lift_fibreHom g (ChainPoint.endNode hρ)
  have hT : (topNode hW).lift f.operation = topNode hρ :=
    lift_topNode ((translationPoint P v c).2.trans V.2.symm) (fiber_map_fst (chainBase k H X) g)
      hρ hW
  have hb := isMove_cocharacterLoops P (l := fun _ => c) (v := v)
    (le_topNode hρ (ChainPoint.startNode hρ) ∅) (le_topNode hρ (ChainPoint.endNode hρ) ∅)
    (subset_rfl : (topNode hρ).support ⊆ _) (unitSectionAt_proj _) (unitSectionAt_proj _)
  refine hasStepPosition_of_move
    (isMove_image (hm₀ := le_topNode hW _ ∅) (hm₁ := le_topNode hW _ ∅) f e₀.ge e₁.ge hT.ge hb) ?_
  -- the move is the value at the image of the unit, the uniformiser up to a unit
  let := cutUnique hV
  have : IsDomain V.1.algebra := (CommAlgCat.algEquivOfIso e).toMulEquiv.isDomain _
  let D := cutDisc V.1
  have hone : D.points.card = 1 :=
    (Fintype.card_coe _).symm.trans (Fintype.card_unique (α := {q // q ∈ D.points}))
  let D₀ : PuncturedDiscData X := pointDisc (ρ := ρ) x
  let d₁ : D₀ ⟶ D := ⟨f.map, fun q hq => by
      obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, (f.points_eq j).symm⟩,
    fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let a₀ := (toPuncturedAt D₀.tuple D₀.puncturedLabels).hom ϖ
  have hgen₀ : graphsFunctionsIdeal D₀ = Ideal.span {a₀} := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 ((card_pointDisc (ρ := ρ) x).symm ▸ Nat.one_pos)
    exact (congrArg (Ideal.map _) ((pointDiscIdeal_eq_discKer_of_card (card_pointDisc x)
      ⟨q, hq⟩).symm.trans (hgen ⟨q, hq⟩))).trans
        ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton))
  have hgenD : graphsFunctionsIdeal D = Ideal.span {(functionsFunctor.map d₁).hom a₀} := by
    rw [← map_graphsFunctionsIdeal d₁ (card_pointDisc x) hone, hgen₀]
    exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  obtain ⟨w, hw⟩ := exists_unit_mul_X_of_span (ht := ht) (hV _) (cutDisc_punctured V.1) hgenD
  let u' : k⟦X⟧ˣ := Units.map (groundPowerSeries e : _ →* k⟦X⟧) w
  let ψ := (topCoordinates hV ht hW).trans (groundLaurentSeries e)
  let v' := Units.map (functionsFunctor.map (imageHom f hT.ge)).hom.toRingHom.toMonoidHom
    (Units.map (functionsFunctor.map (ChainNode.discHom (disjoint_point x)
      (offNode_le hρ (subset_rfl : (topNode hρ).support ⊆ (topNode hρ).punctured)))
      ).hom.toRingHom.toMonoidHom v)
  have hval : ψ v'.val = LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X * (u' : k⟦X⟧)) := by
    let f₀ : D₀ ⟶ (offNode hρ).disc fun _ => x :=
      ⟨𝟙 _, fun q hq => ⟨q, hq,
        (congrArg (· ≫ q) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp q)⟩,
        fun q hq => absurd hq (Finset.notMem_empty q)⟩
    have hv' : (functionsFunctor.map f₀).hom a₀ = v.val :=
      (map_toPuncturedAt_of_map_eq_id f₀ rfl ϖ).trans hv.symm
    have hsq : f₀ ≫ ChainNode.discHom (disjoint_point x)
        (offNode_le hρ (subset_rfl : (topNode hρ).support ⊆ (topNode hρ).punctured)) ≫
          imageHom f hT.ge =
        d₁ ≫ ChainNode.discHom V.1.disjoint (le_topNode hW (nodeAt V.2.symm (ChainPoint.startNode hρ)) ∅) :=
      PuncturedDiscData.Hom.ext
        ((congrArg (𝟙 R ≫ ·) ((Category.id_comp _).trans (imageHom_map f hT.ge))).trans
          ((Category.id_comp f.map).trans (Category.comp_id f.map).symm))
    have comp : ∀ {A B E : PuncturedDiscData X} (p : A ⟶ B) (q : B ⟶ E)
        (r : (functionsFunctor.obj A : Type u)),
        (functionsFunctor.map q).hom ((functionsFunctor.map p).hom r) =
          (functionsFunctor.map (p ≫ q)).hom r := fun p q r => by
      rw [Functor.map_comp]
      rfl
    have h₃ : v'.val = (functionsFunctor.map (ChainNode.discHom V.1.disjoint
        (le_topNode hW (nodeAt V.2.symm (ChainPoint.startNode hρ)) ∅))).hom
          ((functionsFunctor.map d₁).hom a₀) :=
      (congrArg (fun y => (functionsFunctor.map (imageHom f hT.ge)).hom
        ((functionsFunctor.map (ChainNode.discHom (disjoint_point x)
          (offNode_le hρ (subset_rfl : (topNode hρ).support ⊆ (topNode hρ).punctured)))).hom y))
            hv'.symm).trans
        (((comp _ _ _).trans (comp _ _ _)).trans
          ((congrArg (fun m => (functionsFunctor.map m).hom a₀) hsq).trans (comp _ _ _).symm))
    rw [h₃]
    refine (groundCoordinates_restrict ht hV e _ _).trans (congrArg _ ?_)
    refine (congrArg (groundPowerSeries e) (hw : cutCoordinates hV ht _ _ = _)).trans ?_
    rw [map_mul]
    simp [groundPowerSeries, PowerSeries.mapAlgHom_apply, u']
  change loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ.toAlgHom _) ∈ _
  rw [pointMap_toAlgHom,
    show imageMap f hT.ge ≫ GrassmannianPoint.cocharacterPoint P _ _ =
      GrassmannianPoint.cocharacterPoint P c v' from
      (cocharacterPoint_comp _ _ _).trans (congrArg (GrassmannianPoint.cocharacterPoint P · v')
        (stepsSum_endNode p c)),
    testPointsEquiv_cocharacterPoint, torusPoint_uniformiser P c u' hval]
  refine ⟨1, loopQuotientPoint_ground_eq_iff.2 ?_⟩
  rw [map_one, one_mul]
  exact ⟨_, (inv_mul_cancel_left _ _).symm⟩

end LanglandsTheory.LoopFamilies

end
