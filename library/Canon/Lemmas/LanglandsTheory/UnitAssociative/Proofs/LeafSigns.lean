import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreSign
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorSigns

/-!
# Half twists at evenly many leaves cancel on their product

Let an involution of a prestack mapping to the chains over the operation of a part at the start of
an operator change, at each leaf, the sign of the root.  When the start of an edge of crystals is
half-twisted it is then minus one on the value at each leaf, so on the product of evenly many of
them it is the identity.

## Main results

* `LanglandsTheory.hoCentre_app_eq_id_of_negated_leaves`: for any family of sections;
* `LanglandsTheory.hoCentre_app_eq_id_of_isHalfTwisted`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

section Generic

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (CartesianMonoidalCategory.lift ω a)
    (CartesianMonoidalCategory.lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (CartesianMonoidalCategory.lift ω a))
  {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

/-- The value at the start, as a tuple of sheaves on the fibre. -/
abbrev startTuple (r : Fin (π.obj (σ.obj 1)).card) :
    (Prestack.QCohTensor (partFibre hlift hfac (startPart (π := π) r)).deRham :
      SSet.{u + 1}) _⦋0⦌ :=
  (sectionsPullback (moduleFamilyProj k)
      (fibreSpaceIso hlift hfac hc hW (partOperation (startPart (π := π) r))).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW (partOperation (startPart (π := π) r)))).app _
    (SSet.yonedaEquiv (partValue (startPart (π := π) r) hs))

/-- An involution that negates the values at evenly many leaves fixes their product. -/
theorem hoCentre_app_eq_id_of_negated_leaves (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (r : Fin (π.obj (σ.obj 1)).card) (hev : Even (startPart (π := π) r).leaves.card)
    {Y : ClassicalPrestack k}
    (G : Y.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory)
    (β : Y.baseCenter) (hβ : β * β = 1)
    (hneg : ∀ i (el : (partSpace (pullback.fst a (toAnimated k) ≫ ω) (leafPart r i)) _⦋1⦌)
      (P : Y.obj) (R : (DGAlgebra k) _⦋0⦌),
      (pullback.snd a (toAnimated k)).app (op ⦋1⦌) ((dgPointUnder _).app _ el) = (DGAlgebra k).σ 0 R →
      c.app (op ⦋1⦌) ((pullback.fst a (toAnimated k)).app _ ((dgPointUnder _).app _ el)) =
        ComposableArrows.mk₁ ((operationTransport p hlift hfac
          ((SubOperation.toOperation σ).map (leafHom r i))).map (G.map (β.1.app P))).1 →
      Prestack.IsNegationEdge
        ((partSpace.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
            (leafPart r i)).app (op ⦋0⦌)
          ((partSpace (pullback.fst a (toAnimated k) ≫ ω) (leafPart r i)).δ 1 el))
        ((partPoint (leafPart r i) ≫ s).app (op ⦋0⦌)
          ((partSpace (pullback.fst a (toAnimated k) ≫ ω) (leafPart r i)).δ 1 el))
        ((partPoint (leafPart r i) ≫ s).app (op ⦋1⦌) el))
    {m : (Prestack.QCoh (partFibre hlift hfac (startPart (π := π) r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (θ : SSet.Edge (startTuple hlift hfac hc hW hs r) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge =
      ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r))) :
    (Y.hoCentre β).app
        ((Prestack.sheafPullback (ClassicalPrestack.deRhamMap G)).obj (HomotopyCategory.mk m)) =
      𝟙 _ := by
  let Z := ClassicalPrestack.deRham Y
  let _ := hoPreadditive (Prestack.isStableCategory_qcoh Z)
  let D := ClassicalPrestack.deRhamMap G
  let I := fibreSpaceIso hlift hfac hc hW (partOperation (startPart (π := π) r))
  let f := Prestack.dgPointsMap D ≫ I.hom
  have hf : f ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (startPart (π := π) r) = Prestack.dgPoints.algebra Z :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreSpaceIso_hom_base hlift @hfac hc hW _))).trans (Prestack.dgPointsMap_algebra D)
  choose T hT using fun i => exists_partTransport_transport hlift @hfac hc hW (σ := σ) (leafHom r i)
  have hfi (i) : (f ≫ (T i).target) ≫ partSpace.base _ (pullback.snd a (toAnimated k))
      (leafPart r i) = Prestack.dgPoints.algebra Z := by
    rw [Category.assoc, (T i).target_base, hf]
  let P := sectionsPullback (moduleFamilyProj k) f hf
  let s₀ := P.app _ (SSet.yonedaEquiv (partValue (startPart (π := π) r) hs))
  let A (i) := pulledSheaf hs (leafPart r i) (card_leaves_eq_one (leafPart r i) rfl) _ (hfi i)
  have he {x y z : FinPtd.{u + 1}} (g : x ⟶ y) (h : y = z) :
      g = eqToHom rfl ≫ (g ≫ eqToHom h) ≫ eqToHom h.symm := by
    subst h
    simp
  -- the projections to the leaves
  have hA (i) : P.app _ (((T i).restrict (moduleFamilyProj k)).app _
      (SSet.yonedaEquiv (partValue (leafPart r i) hs))) = (A i).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_comp (moduleFamilyProj k)
      (T i).target (T i).target_base f hf) (op ⦋0⦌)) _
  let ρ (i) : SSet.Edge s₀ (A i).1 :=
    let t := ((T i).valueEdge hs).map P
    SSet.Edge.mk t.edge t.src_eq (t.tgt_eq.trans (hA i))
  have hP := isSymMonFunctor_sectionsPullback hm f hf
  have hρ (i) : IsCoCartesianEdge (Prestack.qcohProj Z) (ρ i).edge ∧
      (Prestack.qcohProj Z).app _ (ρ i).edge = (NFin.rho.{u + 1} _ i).edge := by
    refine ⟨hP.2 _ (isCoCartesianEdge_of_isUniversalArrow (C := sectionsCategory hm _)
      ((T i).valueEdge hs) ((T i).isUniversalArrow_valueHom_of_level_eq hm hs rfl)),
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_proj (moduleFamilyProj k)
        f hf) (op ⦋1⦌)) ((T i).valueEdge hs).edge).trans ?_⟩
    refine (proj_valueEdge hs (T i)).trans ((yonedaEquiv_partsPositions _).trans ?_)
    refine ComposableArrows.ext₁ rfl
      (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (leafPart r i) rfl)) ?_
    change (SubOperation.toFinPtd σ).map (leafHom r i) =
      eqToHom rfl ≫ FinPtd.rho _ i ≫
        eqToHom (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (leafPart r i) rfl)).symm
    rw [← leafHom_rho r i]
    exact he _ _
  -- the product
  let M := (Prestack.underlyingPullback D).app _ m
  have hD : I.hom ≫ _ = _ := fibreSpaceIso_hom_base hlift @hfac hc hW _
  have hsrc : (Prestack.pullback D).app _ (startTuple hlift hfac hc hW hs r) = s₀ := by
    rw [← LanglandsTheory.sectionsPullback_dgPointsMap D]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_comp (moduleFamilyProj k)
      I.hom hD (Prestack.dgPointsMap D) (Prestack.dgPointsMap_algebra D)) (op ⦋0⦌)) _
  let θ' : SSet.Edge s₀ M.1 :=
    let t := θ.map (Prestack.pullback D)
    SSet.Edge.mk t.edge (t.src_eq.trans hsrc) t.tgt_eq
  have hθ' : IsCoCartesianEdge (Prestack.qcohProj Z) θ'.edge ∧
      (Prestack.qcohProj Z).app _ θ'.edge = (NFin.fold.{u + 1} (startPart (π := π) r).leaves.card).edge := by
    refine ⟨?_, ((ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.pullback_proj D)
      (op ⦋1⦌)) θ.edge).trans hθp).trans ?_⟩
    · change IsCoCartesianEdge _ ((Prestack.pullback D).app _ θ.edge)
      rw [← LanglandsTheory.sectionsPullback_dgPointsMap D]
      exact (isSymMonFunctor_sectionsPullback hm _ _).2 _ hθ
    · refine ComposableArrows.ext₁ rfl
        (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (endPart (π := π) r) rfl)) ?_
      change (SubOperation.toFinPtd σ).map (pushHom r) =
        eqToHom rfl ≫ FinPtd.fold (startPart (π := π) r).leaves.card ≫
          eqToHom (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (endPart (π := π) r) rfl)).symm
      rw [← show (SubOperation.toFinPtd σ).map (pushHom r) ≫ eqToHom (congrArg FinPtd.of.{u + 1}
          (card_leaves_eq_one (endPart (π := π) r) rfl)) =
            FinPtd.fold.{u + 1} (startPart (π := π) r).leaves.card from
        funext fun i => map_pushHom_apply r i]
      exact he _ _
  refine hoCentre_app_eq_id_of_tensor Y β hβ hev ρ hρ θ' hθ' fun i => ?_
  refine (Y.hoCentre_app_eq_neg_iff β hβ (A i)).2 fun e ⟨Q, b, R, hQ, hR⟩ => ?_
  let F := f ≫ (T i).target
  let el := F.app _ e
  let G' := operationTransport p hlift hfac ((SubOperation.toOperation σ).map (leafHom r i))
  have happ {A B C : SSet.{u + 1}} (g : A ⟶ B) (h : B ⟶ C) {l : SimplexCategoryᵒᵖ} (x : A.obj l) :
      h.app l (g.app l x) = (g ≫ h).app l x := rfl
  have hbase (n : SimplexCategoryᵒᵖ) (x : (Prestack.dgPoints Z : SSet.{u + 1}).obj n) :
      (partSpace.base _ (pullback.snd a (toAnimated k)) (leafPart r i)).app n (F.app n x) =
        (Prestack.dgPoints.algebra Z).app n x :=
    by
      have h : F ≫ partSpace.base _ (pullback.snd a (toAnimated k)) (leafPart r i) =
          Prestack.dgPoints.algebra Z := hfi i
      rw [happ F _ x, h]
  have hF : F ≫ (dgPointUnder (partOperation (leafPart r i)) ≫
      pullback.fst a (toAnimated k) ≫ c) = (Prestack.dgPointsMap D ≫
        Prestack.dgPointsMap (partMap hlift hfac (leafHom r i))) ≫
      (Prestack.dgPoints _).ι ≫ fst _ _ ≫
        fibreChains hlift hfac (partOperation (leafPart r i)) := by
    rw [show F = (Prestack.dgPointsMap D ≫ Prestack.dgPointsMap
        (partMap hlift hfac (leafHom r i))) ≫
        (fibreSpaceIso hlift hfac hc hW (partOperation (leafPart r i))).hom from
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hT i)).trans (Category.assoc _ _ _).symm),
      Category.assoc]
    exact congrArg (_ ≫ ·) (fibreSpaceIso_hom_chains hlift @hfac hc hW _)
  have hC : c.app (op ⦋1⦌) ((pullback.fst a (toAnimated k)).app _
      ((dgPointUnder _).app _ el)) = ComposableArrows.mk₁ (G'.map (G.map (β.1.app Q))).1 := by
    rw [happ (pullback.fst a (toAnimated k)) c, happ (dgPointUnder _) _, happ F _, hF]
    refine (congrArg (fun τ : ComposableArrows Y.obj 1 => τ ⋙ G.toFunctor ⋙
      G'.toFunctor ⋙ Functor.Fiber.fiberInclusion) (congrArg Prod.fst hQ)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key := hneg i el Q R ((hbase _ e).trans hR) hC
  have hd : (partSpace _ (leafPart r i)).δ 1 el =
      F.app _ ((Prestack.dgPoints Z : SSet.{u + 1}).δ 1 e) :=
    (SSet.δ_naturality_apply F 1 e).symm
  rw [hd, hbase] at key
  change Prestack.IsNegationEdge _ ((Prestack.sectionMap Z (A i)).app _ _)
    ((Prestack.sectionMap Z (A i)).app _ e)
  rw [show Prestack.sectionMap Z (A i) = F ≫ partPoint (leafPart r i) ≫ s from
    sectionMap_pulledSheaf hs _ _ _ (hfi i)]
  exact key

end Generic

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hlift : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hfac : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (CartesianMonoidalCategory.lift (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
    (CartesianMonoidalCategory.lift
      (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (CartesianMonoidalCategory.lift
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (e : (localHeckeSheaves k H X) _⦋1⦌)
  (r : Fin (FactorisationOperad.toFinPtd.obj (e.1.obj 1)).card)

/-- The half twist of the start negates the loops at a leaf that change the sign of its root. -/
theorem isNegationEdge_leaf_of_isHalfTwisted
    (hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 e)) (i)
    (el : (partSpace (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
        (leafPart (π := FactorisationOperad.toFinPtd) r i)) _⦋1⦌)
    (R : (DGAlgebra k) _⦋0⦌)
    (hR : (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋1⦌)
      ((dgPointUnder _).app _ el) = (DGAlgebra k).σ 0 R)
    (A : RootedChainPoint.{u, u + 1} k H X) (f : A ⟶ A) (hf : RootedChainPoint.IsNegation f)
    (hC : (automorphicPoints.toChains k H X).app (op ⦋1⦌)
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        ((dgPointUnder _).app _ el)) = ComposableArrows.mk₁ f) :
    Prestack.IsNegationEdge
      ((partSpace.base (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (leafPart (π := FactorisationOperad.toFinPtd) r i)).app (op ⦋0⦌)
        ((partSpace (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (leafPart (π := FactorisationOperad.toFinPtd) r i)).δ 1 el))
      ((partPoint (leafPart (π := FactorisationOperad.toFinPtd) r i) ≫ e.2.1).app (op ⦋0⦌)
        ((partSpace (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (leafPart (π := FactorisationOperad.toFinPtd) r i)).δ 1 el))
      ((partPoint (leafPart (π := FactorisationOperad.toFinPtd) r i) ≫ e.2.1).app (op ⦋1⦌) el) := by
  let ω' := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let a' := pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)
  let τ := (SimplexCategory.δ (n := 0) 1).toOrderHom
  let P := partPoints ω' (e.1.whiskerLeft τ.monotone.functor)
  let x₀ : SubOperation FactorisationOperad.toFinPtd (e.1.whiskerLeft τ.monotone.functor) :=
    ⟨0, 0, 0, le_rfl, le_rfl,
      (startPart (π := FactorisationOperad.toFinPtd) r).leaves.orderEmbOfFin rfl i⟩
  obtain ⟨e₀, hq, hr⟩ := exists_constantPart_edge (ω := ω') (σ := e.1) (τ := τ) (x := x₀) el
  have hloop : IsNegationLoop ((pullback.snd _ ω').app _ e₀) := by
    rw [hr]
    refine ⟨eq_σ_δ_of_eq_σ (y := ((nerveEquiv.symm (partOperation
        (leafPart (π := FactorisationOperad.toFinPtd) r i)), (toAnimated k).app _ R) :
          (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋0⦌)) (Prod.ext ?_ ?_),
      eq_σ_δ_of_eq_σ hR, A, f, hf, hC⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := (SSet.const (nerveEquiv.symm (partOperation
          (leafPart (π := FactorisationOperad.toFinPtd) r i))) :
            Δ[0] ⟶ nerve FactorisationOperation.{u + 1})) (g := ω')) (op ⦋1⦌)) el).symm.trans
              (Hecke.const_app_one _ _)
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋1⦌)) _).trans
          (congrArg ((toAnimated k).app _) hR)).trans (SSet.σ_naturality_apply (toAnimated k) 0 R)
  have key := hx e₀ (eq_σ_δ_of_eq_σ hq) hloop
  have h : (partPoints.restrict ω' e.1 τ).app _ e₀ =
      (partPoint (leafPart (π := FactorisationOperad.toFinPtd) r i)).app _ el :=
    restrict_eq_partPoint (x := x₀) e₀ el hq hr
  have h₀ : (partPoints.restrict ω' e.1 τ).app _ (P.δ 1 e₀) =
      (partPoint (leafPart (π := FactorisationOperad.toFinPtd) r i)).app _
        ((partSpace ω' (leafPart (π := FactorisationOperad.toFinPtd) r i)).δ 1 el) :=
    (SSet.δ_naturality_apply _ 1 e₀).trans
      ((congrArg ((partPoints ω' e.1).δ 1) h).trans (SSet.δ_naturality_apply _ 1 el).symm)
  have ha : (pullback.snd _ ω').app _ (P.δ 1 e₀) = (pullback.snd _ ω').app _
      ((partSpace ω' (leafPart (π := FactorisationOperad.toFinPtd) r i)).δ 1 el) :=
    (SSet.δ_naturality_apply _ 1 e₀).trans
      ((congrArg ((pullback (automorphicPoints.toAlgebras k H X) (toAnimated k)).δ 1) hr).trans
        (SSet.δ_naturality_apply _ 1 el).symm)
  change Prestack.IsNegationEdge (a'.app _ ((pullback.snd _ ω').app _ (P.δ 1 e₀)))
    (e.2.1.app _ ((partPoints.restrict ω' e.1 τ).app _ (P.δ 1 e₀)))
    (e.2.1.app _ ((partPoints.restrict ω' e.1 τ).app _ e₀)) at key
  rw [ha, h₀, h] at key
  exact key

/-- **Half twists at evenly many leaves cancel**: an involution that changes the sign of the root
at each leaf fixes the product of the values of the start, when the start is half-twisted. -/
theorem hoCentre_app_eq_id_of_isHalfTwisted
    (hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 e))
    (hev : Even (startPart (π := FactorisationOperad.toFinPtd) r).leaves.card)
    {Y : ClassicalPrestack k}
    (G : Y.toBasedCategory ⥤ᵇ
      (partFibre hlift hfac (startPart (π := FactorisationOperad.toFinPtd) r)).toBasedCategory)
    (β : Y.baseCenter) (hβ : β * β = 1)
    (hleaf : ∀ i P, ∃ (A : RootedChainPoint.{u, u + 1} k H X) (f : A ⟶ A),
      RootedChainPoint.IsNegation f ∧
        ComposableArrows.mk₁ ((operationTransport (RootedChainPoint.toBase k H X) hlift hfac
          ((SubOperation.toOperation e.1).map
            (LanglandsTheory.Hecke.leafHom (π := FactorisationOperad.toFinPtd) r i))).map (G.map (β.1.app P))).1 =
          ComposableArrows.mk₁ f)
    {m : (Prestack.QCoh (partFibre hlift hfac
      (startPart (π := FactorisationOperad.toFinPtd) r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (θ : SSet.Edge (startTuple hlift hfac hc hW e.2.2 r) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge =
      ComposableArrows.mk₁ ((SubOperation.toFinPtd e.1).map (pushHom r))) :
    (Y.hoCentre β).app
        ((Prestack.sheafPullback (ClassicalPrestack.deRhamMap G)).obj (HomotopyCategory.mk m)) =
      𝟙 _ := by
  have := quasicategory_dgAlgebra k
  refine hoCentre_app_eq_id_of_negated_leaves hlift @hfac hc hW e.2.2
    (isCoCartesianFamily_moduleFamilyProj k) r hev G β hβ (fun i el P R hR hC => ?_) θ hθ hθp
  obtain ⟨A, f, hf, hA⟩ := hleaf i P
  exact isNegationEdge_leaf_of_isHalfTwisted e r hx i el R hR A f hf (hC.trans hA)

end LanglandsTheory

end
