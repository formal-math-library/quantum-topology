import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.HalfTwist.FreeNegation
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection
import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoops
import Canon.Lemmas.LanglandsTheory.HalfTwist.SingleRootPoints
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# A half-twisted sheaf over a colour of Hecke kind on which minus one is not one

For the trivial group the points over the parts of a colour of Hecke kind map to the gerbe of
square roots of the trivial line, and the half-twisted sheaf there pulls back to a half-twisted
sheaf.  It is free of rank one at a point over the ground ring, so there the identity is not
negation although the loop at that point acts by negation.

## Main results

* `LanglandsTheory.exists_isHalfTwisted_not_isNegationEdge_degenerate`: the sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsStatement.TrivialGroupChain (runEquiv)
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

attribute [local instance] TrivialGroupChain.subsingleton_sectionsOn

/-- An element of a pullback from compatible elements. -/
private theorem exists_lift {A B C : SSet.{u + 1}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} (a : A _⦋n⦌)
    (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    ∃ w : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ w = a ∧ (pullback.snd f g).app _ w = b := by
  have e : SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ g :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ e),
    (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ a),
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ b)⟩

/-- The value of a pullback of a sheaf is the value at the image point. -/
theorem sectionMap_underlyingPullback_app {k : Type u} [CommRing k] [Algebra ℚ k]
    {W Y : Prestack k} (f : W ⟶ Y) (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (z : (Prestack.dgPoints W : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.sectionMap W ((Prestack.underlyingPullback f).app _ F)).app _ z =
      (Prestack.sectionMap Y F).app _ ((Prestack.dgPointsMap f).app _ z) := by
  have hs : Prestack.sectionMap W ((Prestack.underlyingPullback f).app _ F) =
      Prestack.dgPointsMap f ≫ Prestack.sectionMap Y F := by
    unfold Prestack.sectionMap
    rfl
  rw [hs, NatTrans.comp_app_apply]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- One colour of Hecke kind with one cluster, as a tuple. -/
abbrev heckeTuple (n : ℕ) : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true))

/-- The chains over its parts have one root. -/
theorem singleRoot_partChains (n : ℕ)
    (v : (partPoints (partOperation (X := X)) (heckeTuple n)) _⦋0⦌) :
    singleRoot k X
      ((partChains X (heckeTuple n)).app (op ⦋0⦌) v : ComposableArrows _ 0).left := by
  have key : ∀ ρ, (∃ (τ : FactorisationOperad.{u + 1}) (a : Fin τ.index.card),
      ρ = (⟨τ, τ, 𝟙 τ, a⟩ : FactorisationOperation.{u + 1}) ∧ (τ.colour a).isHecke = true) →
      Nonempty (RootSet ρ) ∧ Subsingleton (RootSet ρ) := by
    rintro _ ⟨τ, a, rfl, h⟩
    exact ⟨nonempty_rootSet_of_hom_eq_id τ a h, subsingleton_rootSet_of_hom_eq_id τ a⟩
  refine key _ ?_
  rw [operation_partChains]
  obtain ⟨i, l, j, hil, hlj, a⟩ := (((pullback.fst
    (nerveMap (SubOperation.toOperation (heckeTuple n))) (partOperation (X := X))).app (op ⦋0⦌) v) :
      ComposableArrows (SubOperation FactorisationOperad.toFinPtd (heckeTuple n)) 0).left
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨_, a, congrArg (fun g => (⟨_, _, g, a⟩ : FactorisationOperation.{u + 1}))
    ((heckeTuple n).map_id _), rfl⟩

/-- The trivialisation of the trivial line by itself. -/
abbrev trivialIso (k : Type u) [Field k] : StackLine.Iso (baseLine k) (baseLine k) :=
  StackLine.Iso.refl _

/-- A free root of rank one with the product as pairing is the unit root. -/
theorem mk_eq_sqrtSectionPoint (C : CommAlgCat.{u} k)
    (i : Module.Invertible C (ModuleCat.of.{u} C C))
    (t : (ModuleCat.of.{u} C C) →ₗ[C] (ModuleCat.of.{u} C C) →ₗ[C] C)
    (ht : Function.Surjective (TensorProduct.lift t)) (h : ∀ a b : C, t a b = a * b) :
    (SquareRootPoint.mk (L := baseLine k) C (ModuleCat.of.{u} C C) i t ht) =
      sqrtSectionPoint (trivialIso k) C := by
  obtain rfl : t = LinearMap.mul C C := LinearMap.ext₂ h
  rfl

/-- The pairing of free roots is the product. -/
theorem rootPairing_rootedOf (P : ChainPoint.{u, u + 1} X (hopfGroup k k))
    (D : RootSet P.operation) (a b : P.algebra) :
    rootPairing (TrivialGroupChain.rootedOf P) D
      (show (TrivialGroupChain.rootedOf P).root D from a) b = a * b :=
  (rootPairing_apply _ _ _ _).trans (rootForm_rootedOf P D a b)

/-- Free roots go to the unit root. -/
theorem singleRootToGerbe_rootedOf (P : ChainPoint.{u, u + 1} X (hopfGroup k k))
    (hP : singleRoot k X (TrivialGroupChain.rootedOf P)) :
    (singleRootToGerbe k X).obj ⟨TrivialGroupChain.rootedOf P, hP⟩ =
      sqrtSectionPoint (trivialIso k) P.algebra :=
  mk_eq_sqrtSectionPoint P.algebra _
    (rootPairing (TrivialGroupChain.rootedOf P) (theRun ⟨_, hP⟩))
    (surjective_lift_rootPairing (TrivialGroupChain.rootedOf P) (theRun ⟨_, hP⟩))
    (rootPairing_rootedOf P (theRun ⟨_, hP⟩))

variable [CharZero k]

/-- A sheaf on the gerbe, pulled back to the parts of a colour of Hecke kind. -/
def heckeSheaf (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)
    (F : (Prestack.QCoh (squareRootGerbe (baseLine k)).deRham : SSet.{u + 1}) _⦋0⦌) :
    (localHeckeSheaves k k X) _⦋0⦌ :=
  ⟨heckeTuple n, singleRootPoints (singleRoot_partChains (X := X) n) ≫ Prestack.sectionMap _ F, by
    refine ⟨?_, fun _ _ => Prestack.isCoCartesianEdge_sectionMap F _⟩
    refine (Category.assoc _ _ _).trans ((congrArg
      (singleRootPoints (singleRoot_partChains (X := X) n) ≫ ·)
      (Prestack.sectionMap_proj F)).trans ?_)
    rw [comp_lift, algebra_singleRootPoints, partPoints.base, SSet.comp_const,
      GrassmannianValueFixtures.toFinPtd_vertex]
    refine congrArg (lift _) ?_
    ext d y
    rfl⟩

/-- It is half-twisted when the sheaf is. -/
theorem isHalfTwisted_heckeSheaf (n : ℕ)
    {F : (Prestack.QCoh (squareRootGerbe (baseLine k)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ (halfTwisted (baseLine k)).obj (op ⦋0⦌)) : IsHalfTwisted (heckeSheaf X n F) := by
  intro e _ he
  let Φ := singleRootPoints (singleRoot_partChains (X := X) n)
  have h := (vertex_mem_fullSubcomplex_iff _).1 hF _
    (singleRootPoints_mem_negLoops (singleRoot_partChains (X := X) n) e he)
  have hδ : (Prestack.dgPoints (squareRootGerbe (baseLine k)).deRham : SSet.{u + 1}).δ 1
      (Φ.app _ e) = Φ.app _ ((partPoints (partOperation (X := X)) (heckeTuple n)).δ 1 e) :=
    (SSet.δ_naturality_apply Φ 1 e).symm
  dsimp only [Prestack.IsNegatedBy] at h
  rw [hδ] at h
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (algebra_singleRootPoints (singleRoot_partChains (X := X) n)) (op ⦋0⦌))
      ((partPoints (partOperation (X := X)) (heckeTuple n)).δ 1 e)) ▸ h

omit [CharZero k] in
/-- A point over the ground ring of the one part, with free roots. -/
theorem exists_groundPartPoint (n : ℕ) (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (v : (partPoints (partOperation (X := X)) (heckeTuple n)) _⦋0⦌)
      (P : ChainPoint.{u, u + 1} X (hopfGroup k k)),
      (partAlgebra X (heckeTuple n)).app _ v = algebraVertex (groundSemifreeObj k) ∧
        (partChains X (heckeTuple n)).app _ v =
          ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P) := by
  let R₀ : (DGAlgebra k) _⦋0⦌ := algebraVertex (groundSemifreeObj k)
  let a₀ : (animatedAlgebras k) _⦋0⦌ := (toAnimated k).app _ R₀
  let C : CommAlgCat.{u} k :=
    ((animatedAlgebras.reducedPiZero k).app _ a₀ : ComposableArrows _ 0).left
  let p : SubOperation FactorisationOperad.toFinPtd (heckeTuple n) :=
    ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩
  let ρ : FactorisationOperation.{u + 1} := (SubOperation.toOperation (heckeTuple n)).obj p
  let pts : FactorisationOperation.Label ρ → (testScheme C ⟶ X) := fun _ => toUnit _ ≫ x₀
  let P : ChainPoint.{u, u + 1} X (hopfGroup k k) :=
    TrivialGroupChain.chain ρ pts fun _ _ h => absurd trivial h
  let z₁ : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋0⦌ :=
    (ComposableArrows.mk₀ ρ, a₀)
  obtain ⟨w, hw₁, hw₂⟩ := exists_lift (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k k X)) z₁
    (ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P))
    (ComposableArrows.ext₀ (Prod.ext rfl rfl))
  obtain ⟨w', hw'₁, hw'₂⟩ := exists_lift (automorphicPoints.toAlgebras k k X) (toAnimated k) w R₀
    (congrArg Prod.snd hw₁)
  obtain ⟨v, -, hv₂⟩ := exists_lift (nerveMap (SubOperation.toOperation (heckeTuple n)))
    (partOperation (X := X)) (ComposableArrows.mk₀ p) w'
    (Eq.trans (ComposableArrows.ext₀ rfl)
      ((congrArg (fun t => (automorphicPoints.toOperation k k X).app _ t) hw'₁).trans
        (congrArg Prod.fst hw₁)).symm)
  exact ⟨v, P, (congrArg (fun t => (pullback.snd (automorphicPoints.toAlgebras k k X)
      (toAnimated k)).app _ t) hv₂).trans hw'₂,
    (congrArg (fun t => (automorphicPoints.toChains k k X).app _ t)
      ((congrArg (fun t => (pullback.fst (automorphicPoints.toAlgebras k k X)
        (toAnimated k)).app _ t) hv₂).trans hw'₁)).trans hw₂⟩

omit [CharZero k] in
/-- Such a point comes from a point with signs. -/
theorem exists_signedPoint (n : ℕ) {v : (partPoints (partOperation (X := X)) (heckeTuple n)) _⦋0⦌}
    {P : ChainPoint.{u, u + 1} X (hopfGroup k k)} {R : (DGAlgebra k) _⦋0⦌}
    (hv : (partAlgebra X (heckeTuple n)).app _ v = R)
    (hP : (partChains X (heckeTuple n)).app _ v =
      ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P)) :
    ∃ z : (Prestack.dgPoints (signedPoints (ClassicalPrestack.base k)).deRham : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra _).app _ z = R ∧
        (Prestack.dgPointsMap (deRhamMap (signedToGerbe (trivialIso k)))).app _ z =
          (singleRootPoints (singleRoot_partChains (X := X) n)).app _ v := by
  have hC : P.algebra = ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) :
      ComposableArrows _ 0).left := by
    have key : ∀ {S T U W : SSet.{u + 1}} {f : S ⟶ T} {g : T ⟶ W} {f' : S ⟶ U} {g' : U ⟶ W},
        f ≫ g = f' ≫ g' → ∀ y : S _⦋0⦌, g.app _ (f.app _ y) = g'.app _ (f'.app _ y) := fun e y => by
      rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]
    have h' := key (algebra_partChains (X := X) (heckeTuple n)) v
    rw [hP, hv] at h'
    exact congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.left) h'
  let C' : (signedPoints (ClassicalPrestack.base k)).obj := (P.algebra, SingleObj.star _)
  refine ⟨⟨(⟨(ComposableArrows.mk₀ C', (toAnimated k).app _ R), ComposableArrows.ext₀ hC⟩, R), rfl⟩,
    rfl, dgPoint_ext ?_ ?_⟩
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (classicalPoints_singleRootPoints (singleRoot_partChains (X := X) n)) (op ⦋0⦌)) v).symm
    have hlift : ∀ (c : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) 0)
        (h : ∀ i, singleRoot k X (c.obj i)),
        c = ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P) →
        (ComposableArrows.mk₀ (sqrtSectionPoint (trivialIso k) P.algebra) : ComposableArrows _ 0) =
          (singleRoot k X).lift c h ⋙ singleRootToGerbe k X := by
      rintro c h rfl
      exact ComposableArrows.ext₀ (singleRootToGerbe_rootedOf P (h 0)).symm
    exact Eq.trans (ComposableArrows.ext₀ rfl) (hlift _ _ hP)
  · exact hv.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (algebra_singleRootPoints (singleRoot_partChains (X := X) n)) (op ⦋0⦌)) v).symm

/-- **A half-twisted sheaf over a colour of Hecke kind and a loop at which the twist is asked,
where the identity is not negation.** -/
theorem exists_isHalfTwisted_not_isNegationEdge_degenerate (n : ℕ)
    (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ x : (localHeckeSheaves k k X) _⦋0⦌, x.1 = heckeTuple n ∧ IsHalfTwisted x ∧
      ∃ e : (partPoints (partOperation (X := X)) x.1) _⦋1⦌,
        (pullback.fst (nerveMap (SubOperation.toOperation x.1)) partOperation).app _ e =
          (nerve (SubOperation FactorisationOperad.toFinPtd x.1)).σ 0
            ((nerve (SubOperation FactorisationOperad.toFinPtd x.1)).δ 1
              ((pullback.fst (nerveMap (SubOperation.toOperation x.1)) partOperation).app _ e)) ∧
        IsNegationLoop
          ((pullback.snd (nerveMap (SubOperation.toOperation x.1)) partOperation).app _ e) ∧
        ¬ Prestack.IsNegationEdge ((partAlgebra X x.1).app _ ((partPoints _ x.1).δ 1 e))
          (x.2.1.app _ ((partPoints _ x.1).δ 1 e))
          ((moduleFamily k).σ 0 (x.2.1.app _ ((partPoints _ x.1).δ 1 e))) := by
  obtain ⟨F, G, r, hF, hr, hG⟩ := exists_halfTwisted_signedSection (trivialIso k)
  obtain ⟨v, P, hv, hP⟩ := exists_groundPartPoint n x₀
  obtain ⟨z, hz, hgz⟩ := exists_signedPoint n hv hP
  have hhecke : singleRoot k X (TrivialGroupChain.rootedOf P) := by
    have h := singleRoot_partChains n v
    rwa [hP] at h
  obtain ⟨D⟩ := hhecke.1
  obtain ⟨e, hev, heq, hloop⟩ := exists_isNegationLoop_part (heckeSheaf X n F) v (by
    have h := (operation_partChains (heckeTuple n) v).symm.trans
      (congrArg (fun c : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) 0 =>
        c.left.chain.operation) hP)
    have h' := congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 => c.left)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation (heckeTuple n)))
        (g := partOperation (X := X))) (op ⦋0⦌)) v)
    exact (congrArg (fun ρ => (FactorisationOperation.colour ρ).isHecke) (h'.symm.trans h)).trans
      D.isHecke)
  refine ⟨heckeSheaf X n F, rfl, isHalfTwisted_heckeSheaf n hF, e, heq, hloop, ?_⟩
  rw [show (partPoints (partOperation (X := X)) (heckeSheaf X n F).1).δ 1 e = v from hev,
    show (partAlgebra X (heckeSheaf X n F).1).app _ v = _ from hv]
  have hval : (heckeSheaf X n F).2.1.app _ v = (Prestack.sectionMap _
      ((Prestack.underlyingPullback (deRhamMap (signedToGerbe (trivialIso k)))).app _ F)).app _ z :=
    by
    rw [sectionMap_underlyingPullback_app, hgz]
    rfl
  rw [hval]
  refine not_isNegationEdge_value r hr hz ?_
  rw [hG]
  refine (SignTwist.twist_app_zero _ _ _ z).trans ?_
  refine (congrArg ((freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _) hz).trans ?_
  exact (tupleVertex_tupleOf _).symm.trans rfl

end LanglandsTheory

end
