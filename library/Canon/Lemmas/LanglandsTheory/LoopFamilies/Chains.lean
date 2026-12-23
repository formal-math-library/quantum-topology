import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Frames
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut
import Canon.Lemmas.LanglandsTheory.UnitLocus.Nodes

/-!
# The loop of a family of points of the Grassmannian at a rational point

A family over an algebra of points of the Grassmannian of one label at a constant rational point,
with a section of the second bundle on the disc, has a loop with values in the algebra.  Its
specialisations read the positions of the specialisations of the family, and specialisations with
one class of loops have chains related by a morphism keeping the trivialisations.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6 and Section 2.1.

## Main result

* `LanglandsTheory.LoopFamilies.exists_loop`: the loop.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands (discRing pointDiscIdeal toPuncturedAt)
open LanglandsStatement LanglandsStatement.PuncturedDiscData
open LanglandsStatement.FactorisationOperation (labelMap)
open LanglandsTheory.ChainMoves
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Constant points go to constant points. -/
theorem testHom_constantPoint (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    testHom f ≫ constantPoint x (R : Type u) = constantPoint x (R' : Type u) :=
  Over.OverMorphism.ext <| by
    change Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ x.left =
      Spec.map (CommRingCat.ofHom (algebraMap k R')) ≫ x.left
    rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom f.hom.toRingHom =
        CommRingCat.ofHom (algebraMap k R') from CommRingCat.hom_ext f.hom.comp_algebraMap]

/-- Power series over algebras isomorphic to `k` are those over `k`. -/
def groundPowerSeries {R : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k k) :
    (R : Type u)⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
  AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom e.hom.hom) (PowerSeries.mapAlgHom e.inv.hom)
    (AlgHom.ext fun f => PowerSeries.ext fun i => by
      simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
      exact ConcreteCategory.congr_hom e.inv_hom_id (PowerSeries.coeff i f))
    (AlgHom.ext fun f => PowerSeries.ext fun i => by
      simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
      exact ConcreteCategory.congr_hom e.hom_inv_id (PowerSeries.coeff i f))

/-- Laurent series over algebras isomorphic to `k` are those over `k`. -/
def groundLaurentSeries {R : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k k) :
    (R : Type u)⸨X⸩ ≃ₐ[k] k⸨X⸩ :=
  AlgEquiv.ofAlgHom (LaurentSeries.mapCoeffAlgHom e.hom.hom)
    (LaurentSeries.mapCoeffAlgHom e.inv.hom)
    (by
      rw [← LaurentSeries.mapCoeffAlgHom_comp, show e.hom.hom.comp e.inv.hom = AlgHom.id k k from
        congrArg CommAlgCat.Hom.hom e.inv_hom_id, LaurentSeries.mapCoeffAlgHom_id])
    (by
      rw [← LaurentSeries.mapCoeffAlgHom_comp, show e.inv.hom.comp e.hom.hom = AlgHom.id k R from
        congrArg CommAlgCat.Hom.hom e.hom_inv_id, LaurentSeries.mapCoeffAlgHom_id])

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] in
/-- The disc of a node around the label of a point of one label has one point. -/
theorem nonempty_unique_points (A : RootedGrassmannianPoint k H X 0) :
    Nonempty (Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}) := by
  have : Subsingleton (FactorisationOperation.Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  let i : FactorisationOperation.Label A.point.chain.operation :=
    (0 : Fin ((FactorisationOperation.colour A.point.chain.operation).size + 1))
  exact ⟨{
    default := ⟨A.point.chain.points i, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩⟩
    uniq := fun ⟨q, hq⟩ => Subtype.ext <| by
      obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact congrArg A.point.chain.points (Subsingleton.elim j i) }⟩

omit [IsAlgClosed k] in
/-- The point of the disc at a point constant at `x` is constant at `x`. -/
theorem pointTuple_eq_constantPoint {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (A : RootedGrassmannianPoint k H X 0)
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u))
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}] :
    pointTuple (((ChainPoint.endNode A.isHecke).around Set.univ).disc A.point.chain.points)
      default = constantPoint x (A.point.chain.algebra : Type u) := by
  obtain ⟨i, -, hi⟩ := (ChainNode.mem_pointsAt _).1
    (default : {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}).2
  exact hi.symm.trans (hA i)

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- The coordinates on the punctured disc of a point of one label over the field. -/
abbrev groundCoordinates {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (A : RootedGrassmannianPoint k H X 0) (e : A.point.chain.algebra ≅ CommAlgCat.of k k)
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}]
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u)) :
    (functionsFunctor.obj (((ChainPoint.endNode A.isHecke).offPoints Set.univ).disc
      A.point.chain.points) : Type u) ≃ₐ[k] k⸨X⸩ :=
  (puncturedFunctionsEquiv ht (pointTuple_eq_constantPoint A hA)
    (UnitLocus.punctured_disc_eq_empty rfl)).trans (groundLaurentSeries e)

variable {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

include ht in
/-- The coordinates restrict to power series. -/
theorem exists_groundCoordinates_restrict (A : RootedGrassmannianPoint k H X 0)
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k)
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}]
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u)) :
    ∃ φ : (functionsFunctor.obj (((ChainPoint.endNode A.isHecke).around Set.univ).disc
        A.point.chain.points) : Type u) ≃ₐ[k] k⟦X⟧,
      ∀ r, groundCoordinates ht A e hA ((functionsFunctor.map (ChainNode.discHom
          A.point.chain.disjoint
          ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))).hom r) =
        LaurentSeries.ofPowerSeriesAlgHom k k (φ r) :=
  ⟨(functionsEquiv ht (pointTuple_eq_constantPoint A hA)
      (UnitLocus.punctured_disc_eq_empty rfl)).trans (groundPowerSeries e), fun r =>
    (congrArg (groundLaurentSeries e) (DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture ht
      (pointTuple_eq_constantPoint A hA) (UnitLocus.punctured_disc_eq_empty rfl)) r)).trans
      (DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k e.hom) _)⟩

/-- Over the field the positions are read on the move in the coordinates. -/
theorem hasPosition_iff_of_move (A : RootedGrassmannianPoint k H X 0)
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k)
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}]
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u))
    {s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    {hs : s ≫ (A.point.chain.torsor _).proj = 𝟙 _}
    {b : Disc A.point.chain ((ChainPoint.endNode A.isHecke).offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove (UnitLocus.startNode_le_offPoints A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b)
    (l : Λ →+ ℤ) :
    A.HasPosition P l ↔ loopQuotientPoint k H (CommAlgCat.of k k)
      (pointMap (groundCoordinates ht A e hA).toAlgHom b) ∈ P.arcOrbit l := by
  have hD : (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).punctured = ∅ := UnitLocus.punctured_disc_eq_empty rfl
  have hx := pointTuple_eq_constantPoint A hA
  let er := CommAlgCat.algEquivOfIso e
  have : IsDomain A.point.chain.algebra := er.toMulEquiv.isDomain _
  obtain ⟨φ, hφ⟩ := exists_groundCoordinates_restrict ht A e hA
  refine hasPosition_iff_mem_arcOrbit P A ⟨e⟩ φ (groundCoordinates ht A e hA) hφ
    (exists_generator (D := ((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points) ht hx hD) (fun ϖ hϖ => ?_) hb l
  obtain ⟨u, hu⟩ := exists_unit_mul_X ht hx hD hϖ
  refine ⟨Units.map (groundPowerSeries e : _ →* k⟦X⟧) u,
    (congrArg (groundLaurentSeries e) hu).trans ?_⟩
  refine (DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k e.hom) _).trans ?_
  change LaurentSeries.ofPowerSeriesAlgHom k k
    (PowerSeries.mapAlgHom e.hom.hom (PowerSeries.X * (u : (A.point.chain.algebra : Type u)⟦X⟧))) =
      _
  rw [map_mul]
  simp [groundPowerSeries, PowerSeries.mapAlgHom_apply]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Points whose loops differ by an arc differ by a point on the disc. -/
theorem mul_testHom_eq_of_arc {R R' : CommAlgCat.{u} k} (φ : (R : Type u) ≃ₐ[k] k⟦X⟧)
    (ψ : (R' : Type u) ≃ₐ[k] k⸨X⸩) {f : R ⟶ R'}
    (hres : ∀ r, ψ (f.hom r) = LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    (b b' : testScheme R' ⟶ hopfGroup k H) {c : ArcGroup k H k}
    (hc : ArcGroup.toLoopGroup k H k c = (testPointsEquiv ψ b')⁻¹ * testPointsEquiv ψ b) :
    b * (testHom f ≫ (testPointsEquiv φ).symm c⁻¹) = b' := by
  refine (testPointsEquiv ψ).injective ?_
  rw [map_mul, testPointsEquiv_comp hres]
  change _ * ArcGroup.toLoopGroup k H k _ = _
  rw [MulEquiv.apply_symm_apply, map_inv, hc]
  group

/-- Points with moves of one class have chains related by a morphism keeping the trivialisations. -/
theorem exists_chainHom_of_class_eq (A A' : RootedGrassmannianPoint k H X 0)
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k)
    (e' : A'.point.chain.algebra ≅ CommAlgCat.of k k)
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}]
    [Unique {p // p ∈ (((ChainPoint.endNode A'.isHecke).around Set.univ).disc
      A'.point.chain.points).points}]
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u))
    (hA' : ∀ i, A'.point.chain.points i = constantPoint x (A'.point.chain.algebra : Type u))
    {s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    {hs : s ≫ (A.point.chain.torsor _).proj = 𝟙 _}
    {s' : Disc A'.point.chain ((ChainPoint.endNode A'.isHecke).around Set.univ) ⟶
      (A'.point.chain.torsor ((ChainPoint.endNode A'.isHecke).around Set.univ)).tot}
    {hs' : s' ≫ (A'.point.chain.torsor _).proj = 𝟙 _}
    {b : Disc A.point.chain ((ChainPoint.endNode A.isHecke).offPoints Set.univ) ⟶ hopfGroup k H}
    {b' : Disc A'.point.chain ((ChainPoint.endNode A'.isHecke).offPoints Set.univ) ⟶
      hopfGroup k H}
    (hb : IsMove (UnitLocus.startNode_le_offPoints A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b)
    (hb' : IsMove (UnitLocus.startNode_le_offPoints A')
      ((ChainPoint.endNode A'.isHecke).around_le_offPoints Set.univ) A'.frame_proj hs' b')
    (h : loopQuotientPoint k H (CommAlgCat.of k k)
        (pointMap (groundCoordinates ht A e hA).toAlgHom b) =
      loopQuotientPoint k H (CommAlgCat.of k k)
        (pointMap (groundCoordinates ht A' e' hA').toAlgHom b')) :
    ∃ φ : ChainPoint.Hom A.point.chain A'.point.chain,
      φ.operation = eqToHom (A.operation_eq.trans A'.operation_eq.symm) ∧
      φ.map = e.hom ≫ e'.inv ∧
      A'.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode A'.isHecke)
          (start_le_lift A.isHecke A'.isHecke A.not_precedes φ.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame := by
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 h
  let g := e.hom ≫ e'.inv
  have hp : ∀ i, A'.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans A'.operation_eq.symm)) i) := fun i => by
    rw [hA, hA', testHom_constantPoint]
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom
    (f := eqToHom (A.operation_eq.trans A'.operation_eq.symm))
    (A.operation_eq.trans A'.operation_eq.symm) rfl A.isHecke A'.isHecke
  let d₀ := ChainNode.discHom A.point.chain.disjoint e₀.ge ≫ ChainPoint.liftDiscHom _ g hp _
  let d₁ := ChainNode.discHom A.point.chain.disjoint e₁.ge ≫ ChainPoint.liftDiscHom _ g hp _
  let d := ChainNode.discHom A.point.chain.disjoint e₂.ge ≫ ChainPoint.liftDiscHom _ g hp _
  obtain ⟨φ', hφ'⟩ := exists_groundCoordinates_restrict ht A' e' hA'
  let a := (testPointsEquiv φ').symm c⁻¹
  have hd : pointMap (groundCoordinates ht A' e' hA').toAlgHom (functionsTestHom X d ≫ b) =
      pointMap (groundCoordinates ht A e hA).toAlgHom b := by
    have hn := puncturedFunctionsEquiv_naturality ht (pointTuple_eq_constantPoint A hA)
      (UnitLocus.punctured_disc_eq_empty rfl) (pointTuple_eq_constantPoint A' hA')
      (UnitLocus.punctured_disc_eq_empty rfl) d₁ d rfl
    refine (pointMap_comp_testHom _ _ _).trans (congrArg (pointMap · b) ?_)
    refine (congrArg ((LaurentSeries.mapCoeffAlgHom e'.hom.hom).comp ·) hn).trans ?_
    rw [← AlgHom.comp_assoc, ← LaurentSeries.mapCoeffAlgHom_comp,
      show e'.hom.hom.comp d₁.map.hom = e.hom.hom from congrArg CommAlgCat.Hom.hom
        (show d₁.map ≫ e'.hom = e.hom from by
          rw [show d₁.map = g from Category.id_comp _, Category.assoc, e'.inv_hom_id,
            Category.comp_id])]
    rfl
  have hba : b' * (discMap ((ChainPoint.endNode A'.isHecke).around_le_offPoints Set.univ) ≫ a) =
      functionsTestHom X d ≫ b := by
    refine mul_testHom_eq_of_arc φ' (groundCoordinates ht A' e' hA') hφ' b'
      (functionsTestHom X d ≫ b) ?_
    rwa [← pointMap_toAlgHom, ← pointMap_toAlgHom, hd]
  have hmove := hb'.act_right a
  rw [hba] at hmove
  obtain ⟨φ, hφ, hφo, hframe⟩ := exists_chainHom_of_moves hp
    (UnitLocus.startNode_or_endNode_le A') (UnitLocus.offPoints_le_of_le A') e₀ e₁ e₂
    d₀ (Category.id_comp _) d (Category.id_comp _) hb hmove
  exact ⟨φ, hφo, hφ, (hframe _).trans (congrArg (· ≫ A.frame)
    (ChainPoint.functionsTestHom_congr ((Category.id_comp g).trans hφ.symm)))⟩

/-- A specialisation receives the move, with the coefficients changed. -/
theorem exists_specialised_move (A A' : RootedGrassmannianPoint k H X 0) (f : A ⟶ A')
    (e : A'.point.chain.algebra ≅ CommAlgCat.of k k)
    [Unique {p // p ∈ (((ChainPoint.endNode A.isHecke).around Set.univ).disc
      A.point.chain.points).points}]
    [Unique {p // p ∈ (((ChainPoint.endNode A'.isHecke).around Set.univ).disc
      A'.point.chain.points).points}]
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u))
    (hA' : ∀ i, A'.point.chain.points i = constantPoint x (A'.point.chain.algebra : Type u))
    {s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    {hs : s ≫ (A.point.chain.torsor _).proj = 𝟙 _}
    {b : Disc A.point.chain ((ChainPoint.endNode A.isHecke).offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove (UnitLocus.startNode_le_offPoints A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b) :
    ∃ (s' : Disc A'.point.chain ((ChainPoint.endNode A'.isHecke).around Set.univ) ⟶
        (A'.point.chain.torsor ((ChainPoint.endNode A'.isHecke).around Set.univ)).tot)
      (hs' : s' ≫ (A'.point.chain.torsor _).proj = 𝟙 _)
      (b' : Disc A'.point.chain ((ChainPoint.endNode A'.isHecke).offPoints Set.univ) ⟶
        hopfGroup k H),
      IsMove (UnitLocus.startNode_le_offPoints A')
          ((ChainPoint.endNode A'.isHecke).around_le_offPoints Set.univ) A'.frame_proj hs' b' ∧
        pointMap (groundCoordinates ht A' e hA').toAlgHom b' =
          (loopGroupPresheaf k H).map (f.hom.chain.map ≫ e.hom)
            (pointMap (puncturedFunctionsEquiv ht (pointTuple_eq_constantPoint A hA)
              (UnitLocus.punctured_disc_eq_empty rfl)).toAlgHom b) := by
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom (f := f.hom.chain.operation)
    (A.operation_eq.trans A'.operation_eq.symm) f.operation_eq A.isHecke A'.isHecke
  let d₁ := ChainPoint.nodeDiscHom f.hom.chain e₁.ge
  let d := ChainPoint.nodeDiscHom f.hom.chain e₂.ge
  obtain ⟨t', ht', hb'⟩ := exists_isMove_push f.hom.chain e₀ e₁ e₂
    (ChainPoint.nodeDiscHom f.hom.chain e₀.ge) (Category.id_comp _) d (Category.id_comp _)
    (hsB := A'.frame_proj)
    (h₀ := UnitLocus.startNode_le_offPoints A')
    (h₁ := (ChainPoint.endNode A'.isHecke).around_le_offPoints Set.univ) e₀.ge
    (f.frame_eq.trans (congrArg (· ≫ A.frame)
      (ChainPoint.functionsTestHom_congr (Category.id_comp f.hom.chain.map).symm))) hb
  refine ⟨t', ht', _, hb', ?_⟩
  have hn := puncturedFunctionsEquiv_naturality ht (pointTuple_eq_constantPoint A hA)
    (UnitLocus.punctured_disc_eq_empty rfl) (pointTuple_eq_constantPoint A' hA')
    (UnitLocus.punctured_disc_eq_empty rfl) d₁ d rfl
  refine (pointMap_comp_testHom _ _ _).trans ((congrArg (pointMap · b) ?_).trans
    (pointMap_comp (LaurentSeries.mapCoeffAlgHom (f.hom.chain.map ≫ e.hom).hom) _ _))
  refine (congrArg ((LaurentSeries.mapCoeffAlgHom e.hom.hom).comp ·) hn).trans ?_
  rw [← AlgHom.comp_assoc, ← LaurentSeries.mapCoeffAlgHom_comp,
    show d₁.map = f.hom.chain.map from Category.id_comp _]
  rfl

/-- **The loop of a family at a constant point** with a section of its second bundle. -/
theorem exists_loop (A : RootedGrassmannianPoint k H X 0)
    (hA : ∀ i, A.point.chain.points i = constantPoint x (A.point.chain.algebra : Type u))
    (s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot)
    (hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj =
      𝟙 _) :
    ∃ g : LoopGroup k H A.point.chain.algebra,
      (∀ (A' : RootedGrassmannianPoint k H X 0) (f : A ⟶ A')
        (e : A'.point.chain.algebra ≅ CommAlgCat.of k k) (l : Λ →+ ℤ),
        A'.HasPosition P l ↔ loopQuotientPoint k H (CommAlgCat.of k k)
          ((loopGroupPresheaf k H).map (f.hom.chain.map ≫ e.hom) g) ∈ P.arcOrbit l) ∧
      ∀ (A' A'' : RootedGrassmannianPoint k H X 0) (f : A ⟶ A') (f' : A ⟶ A'')
        (e : A'.point.chain.algebra ≅ CommAlgCat.of k k)
        (e' : A''.point.chain.algebra ≅ CommAlgCat.of k k),
        loopQuotientPoint k H (CommAlgCat.of k k)
            ((loopGroupPresheaf k H).map (f.hom.chain.map ≫ e.hom) g) =
          loopQuotientPoint k H (CommAlgCat.of k k)
            ((loopGroupPresheaf k H).map (f'.hom.chain.map ≫ e'.hom) g) →
        ∃ φ : ChainPoint.Hom A'.point.chain A''.point.chain,
          φ.operation = eqToHom (A'.operation_eq.trans A''.operation_eq.symm) ∧
          φ.map = e.hom ≫ e'.inv ∧
          A''.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
              (n := ChainPoint.startNode A'.isHecke) (n' := ChainPoint.startNode A''.isHecke)
              (start_le_lift A'.isHecke A''.isHecke A'.not_precedes φ.operation)).hom =
            functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
              (Set.subset_univ _)) ≫ A'.frame := by
  obtain ⟨t, ht⟩ := exists_uniformizer x
  obtain ⟨_⟩ := nonempty_unique_points A
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (UnitLocus.startNode_le_offPoints A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs
  have hsp : ∀ {A'} (f : A ⟶ A'), ∀ i,
      A'.point.chain.points i = constantPoint x (A'.point.chain.algebra : Type u) := fun f i => by
    rw [f.hom.chain.points_eq i, hA, testHom_constantPoint]
  refine ⟨pointMap (puncturedFunctionsEquiv ht (pointTuple_eq_constantPoint A hA)
    (UnitLocus.punctured_disc_eq_empty rfl)).toAlgHom b, fun A' f e l => ?_,
    fun A' A'' f f' e e' h => ?_⟩
  · obtain ⟨_⟩ := nonempty_unique_points A'
    obtain ⟨s', hs', b', hb', hval⟩ := exists_specialised_move ht A A' f e hA (hsp f) hb
    rw [← hval]
    exact hasPosition_iff_of_move P ht A' e (hsp f) hb' l
  obtain ⟨_⟩ := nonempty_unique_points A'
  obtain ⟨_⟩ := nonempty_unique_points A''
  obtain ⟨s', hs', b', hb', hval⟩ := exists_specialised_move ht A A' f e hA (hsp f) hb
  obtain ⟨s'', hs'', b'', hb'', hval'⟩ := exists_specialised_move ht A A'' f' e' hA (hsp f') hb
  rw [← hval, ← hval'] at h
  exact exists_chainHom_of_class_eq ht A' A'' e e' (hsp f) (hsp f') hb' hb'' h

end LanglandsTheory.LoopFamilies

end
