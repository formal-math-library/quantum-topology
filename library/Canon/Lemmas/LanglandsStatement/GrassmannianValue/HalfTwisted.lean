import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue

/-!
# Half-twisted sheaves on the Grassmannian

The pullback of a half-twisted sheaf on the local Hecke stack is a half-twisted D-module on the
Grassmannian: a crystal on the gerbe of square roots on which the change of sign of the root acts
by `-1`.

## Main definitions and results

* `LanglandsStatement.signLoops`: the loops of points that change the sign of the root;
* `LanglandsStatement.grassmannianRestriction_mem_negatedSheaves`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry

namespace LanglandsStatement

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The map to the local Hecke space keeps the chain of a point. -/
theorem RootedGrassmannianPoint.toHeckeSpace_toChains :
    toHeckeSpace k H X n ≫ automorphicPoints.toChains k H X =
      (fibreProduct (grassmannianGerbe k H X n).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫ nerveMap (toRooted k H X n) :=
  pullback.lift_snd _ _ _

variable [CharZero k]

variable (k H X n) in
/-- The loops of dg points of the Grassmannian that change the sign of the root. -/
def signLoops : Set ((Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
    SSet.{u + 1}) _⦋1⦌) :=
  {e | ∃ (A : (grassmannianGerbe k H X n).obj) (f : A ⟶ A) (a : (animatedAlgebras k) _⦋0⦌)
    (R : (DGAlgebra k) _⦋0⦌), RootedChainPoint.IsNegation f.hom.hom ∧
      e.1.1.1 = (ComposableArrows.mk₁ f, (animatedAlgebras k).σ 0 a) ∧ e.1.2 = (DGAlgebra k).σ 0 R}

/-- **Half-twisted sheaves go to half-twisted D-modules.** -/
theorem grassmannianRestriction_mem_negatedSheaves {M : (localHeckeSheaves k H X) _⦋0⦌}
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (h : IsHalfTwisted M) :
    grassmannianRestriction M hM ∈ (Prestack.negatedSheaves _ (signLoops k H X n)).obj _ := by
  obtain ⟨σ, s, hs⟩ := M
  obtain rfl : σ = _ := hM
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e ⟨A, f, a, R, hf, h₁, h₂⟩ => ?_
  have key := h ((grassmannianParts k H X n).app _ e) ?_ ?_
  · have hp : grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
        Prestack.dgPoints.algebra (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) := by
      rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd]
    have hs' : Prestack.sectionMap _ (grassmannianRestriction (n := n)
        (⟨ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)), ⟨s, hs⟩⟩ :
          (localHeckeSheaves k H X) _⦋0⦌) rfl) = grassmannianParts k H X n ≫ s :=
      Equiv.symm_apply_apply _ _
    rw [← SSet.δ_naturality_apply] at key
    unfold Prestack.IsNegatedBy
    rw [hs', ← hp]
    exact key
  · have hq : grassmannianParts k H X n ≫ pullback.fst _ _ =
        SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour n))) := pullback.lift_fst _ _ _
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋1⦌)) e
    refine Eq.trans hc (Eq.trans ?_ (congrArg _ (congrArg _ hc.symm)))
    rfl
  · have hz : grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
        (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ fst _ _ ≫
          RootedGrassmannianPoint.toHeckeSpace k H X n := by
      rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_fst]
    have hR : grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
        (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫
          snd _ _ := by
      rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd]
    let p := pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour n))))) (pullback.fst (automorphicPoints.toAlgebras
        k H X) (toAnimated k) ≫ automorphicPoints.toOperation k H X)
    have hz' : (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        (p.app _ ((grassmannianParts k H X n).app _ e)) =
          (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ e.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋1⦌)) e
    have hR' : (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        (p.app _ ((grassmannianParts k H X n).app _ e)) = e.1.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) e
    refine ⟨?_, ?_, A.obj.point, f.hom.hom, hf, ?_⟩
    · have hb : RootedGrassmannianPoint.toHeckeSpace k H X n ≫ (automorphicPoints k H X).hom =
          lift (SSet.const (ComposableArrows.mk₀ (identity (heckeColour n))))
            ((fibreProduct (grassmannianGerbe k H X n).pointsProjection
              (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _) := pullback.lift_fst _ _ _
      have ha : e.1.1.1.2 = (animatedAlgebras k).σ 0 a := congrArg (fun z => z.2) h₁
      have hv : (automorphicPoints k H X).hom.app _
          ((RootedGrassmannianPoint.toHeckeSpace k H X n).app _ e.1.1) =
            ((nerve _).σ 0 (ComposableArrows.mk₀ (identity (heckeColour n))),
              (animatedAlgebras k).σ 0 a) := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋1⦌)) e.1.1).trans ?_
        exact Prod.ext rfl ha
      have hd : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).σ 0
          (ComposableArrows.mk₀ (identity (heckeColour n)), a) =
            ((nerve _).σ 0 (ComposableArrows.mk₀ (identity (heckeColour n))),
              (animatedAlgebras k).σ 0 a) := rfl
      have hδ (w : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋0⦌) :
          (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).δ 1
            ((nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).σ 0 w) = w :=
        SSet.δ_comp_σ_succ_apply 0 w
      rw [hz', hv, ← hd]
      exact congrArg _ (hδ _).symm
    · rw [hR', h₂]
      exact congrArg _ (SSet.δ_comp_σ_succ_apply 0 R).symm
    · rw [hz']
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (RootedGrassmannianPoint.toHeckeSpace_toChains (k := k) (H := H) (X := X) (n := n))
          (op ⦋1⦌)) e.1.1).trans ?_
      refine Eq.trans (congrArg ((nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app (op ⦋1⦌))
        (congrArg (fun z => z.1) h₁ : e.1.1.1.1 = ComposableArrows.mk₁ f)) ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end LanglandsStatement

end
