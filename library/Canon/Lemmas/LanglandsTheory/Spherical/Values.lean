import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Spherical.ConstantEdge
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# Sheaves on the local Hecke spaces forget the frames

The pullback to the Grassmannian of a sheaf on the local Hecke spaces sees a point through its
chain of bundles with roots alone: two points over one algebra with isomorphic chains have values
with homology in the same degrees.  The same holds on the affine Grassmannian at a rational
point.

## Main results

* `LanglandsTheory.sectionValue_grassmannianRestriction`: the value at a dg point;
* `LanglandsTheory.valueVanishes_grassmannianRestriction_of_hom`: invariance under maps of chains
  with roots;
* `LanglandsTheory.sectionValue_dmodPullback`, `LanglandsTheory.valueVanishes_fibreRestriction_iff`:
  values at a point of the fibre.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory SSet LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory

/-- A simplex of a pullback from compatible simplices. -/
private theorem exists_simplex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) {d : ℕ} (a : A _⦋d⦌)
    (b : B _⦋d⦌) (h : f.app _ a = g.app _ b) :
    ∃ z : (pullback f g) _⦋d⦌,
      (pullback.fst f g).app _ z = a ∧ (pullback.snd f g).app _ z = b := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) ?_), ?_, ?_⟩
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Simplices of a pullback with the same two projections are equal. -/
private theorem simplex_eq {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {d : ℕ}
    {v w : (pullback f g) _⦋d⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  exacts [congrArg _ h₁, congrArg _ h₂]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

omit [CharZero k] in
/-- The part of the image of a point is the single one. -/
private theorem grassmannianParts_part
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    (pullback.fst (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)).app (op ⦋0⦌)
      ((grassmannianParts k H X n).app (op ⦋0⦌) y) =
      ComposableArrows.mk₀ (singlePart (heckeColour n)) := by
  have h : grassmannianParts k H X n ≫
      (pullback.fst (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) =
      SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour n))) := by
    rw [grassmannianParts]
    exact pullback.lift_fst _ _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y).trans (const_app_zero _ _)

omit [CharZero k] in
/-- The dg algebra of the image of a point is that of the point. -/
theorem grassmannianParts_algebra
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋0⦌)
      ((pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)).app (op ⦋0⦌)
        ((grassmannianParts k H X n).app (op ⦋0⦌) y)) =
      (Prestack.dgPoints.algebra _).app _ y := by
  have h : grassmannianParts k H X n ≫
      (pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) ≫
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) =
      (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ snd _ _ := by
    rw [grassmannianParts]
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y

omit [CharZero k] in
/-- The base of the image of a point is the identity operation with the animated algebra. -/
private theorem grassmannianParts_base
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    (automorphicPoints k H X).hom.app (op ⦋0⦌)
    ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋0⦌)
      ((pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)).app (op ⦋0⦌)
        ((grassmannianParts k H X n).app (op ⦋0⦌) y))) =
      (ComposableArrows.mk₀ (identity (heckeColour n)), y.1.1.1.2) := by
  have h : grassmannianParts k H X n ≫
      (pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) ≫
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)) =
      (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ fst _ _ ≫
        RootedGrassmannianPoint.toHeckeSpace k H X n := by
    rw [grassmannianParts]
    erw [pullback.lift_snd_assoc, pullback.lift_fst]
  refine (congrArg ((automorphicPoints k H X).hom.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show RootedGrassmannianPoint.toHeckeSpace k H X n ≫ (automorphicPoints k H X).hom = _ from
      pullback.lift_fst _ _ _) (op ⦋0⦌)) y.1.1).trans ?_
  exact Prod.ext (const_app_zero (Y := nerve FactorisationOperation.{u + 1})
    (ComposableArrows.mk₀ (identity (heckeColour.{u} n))) y.1.1) rfl

omit [CharZero k] in
/-- The chain of the image of a point is that of the point, with roots. -/
theorem grassmannianParts_chains
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    (automorphicPoints.toChains k H X).app (op ⦋0⦌)
    ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋0⦌)
      ((pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)).app (op ⦋0⦌)
        ((grassmannianParts k H X n).app (op ⦋0⦌) y))) =
      ComposableArrows.mk₀ ((RootedGrassmannianPoint.toRooted k H X n).obj
        (deRhamPointObject _ y)) := by
  have h : grassmannianParts k H X n ≫
      (pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
      (FactorisationOperad.single (heckeColour.{u} n)))))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) ≫
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)) =
      (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ fst _ _ ≫
        RootedGrassmannianPoint.toHeckeSpace k H X n := by
    rw [grassmannianParts]
    erw [pullback.lift_snd_assoc, pullback.lift_fst]
  refine (congrArg ((automorphicPoints.toChains k H X).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show RootedGrassmannianPoint.toHeckeSpace k H X n ≫ (automorphicPoints.toChains k H X) = _ from
      pullback.lift_snd _ _ _) (op ⦋0⦌)) y.1.1).trans ?_
  exact ComposableArrows.ext₀ rfl


variable (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))

omit [IsProper X.hom] in
/-- The value of a crystal is that of its section. -/
private theorem sectionValue_eq_section {W : ClassicalPrestack k}
    (K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
    (w : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionValue W.deRham K w = ((homVertexEquiv _ _).symm K.1.1.1).app _ w := by
  have e := congrArg (fun g : _ ⟶ moduleFamily k => g.app (op ⦋0⦌) w)
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((Prestack.QCoh W.deRham).ι ≫ (Prestack.QCohTensor W.deRham).ι ≫ fst _ _) K)
  refine Eq.trans ?_ e.symm
  change (Prestack.qcohEvaluation _).app (op ⦋0⦌) (w, K) =
    (Prestack.qcohEvaluation _).app (op ⦋0⦌)
      (w, (SSet.const (X := (Prestack.dgPoints _ : SSet.{u + 1})) K).app (op ⦋0⦌) w)
  rw [const_app_zero]

/-- The value of the crystal of a sheaf at a dg point of the Grassmannian is that of the sheaf at
the image of the point. -/
theorem sectionValue_grassmannianRestriction
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection _ (pullback.snd _ _) (moduleFamilyProj k) _ s)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionValue _ (grassmannianRestriction ⟨_, s, hs⟩ rfl) y =
      s.app _ ((grassmannianParts k H X n).app _ y) :=
  (sectionValue_eq_section _ _).trans
    (congrArg (fun g : _ ⟶ moduleFamily k => g.app (op ⦋0⦌) y) (Equiv.symm_apply_apply _ _))

/-- A map of the chains with roots of two points of the Grassmannian over one algebra, constant
on operations and algebras, carries vanishing of the homology of values from the one to the
other. -/
theorem valueVanishes_grassmannianRestriction_of_hom
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌}
    (halg : (Prestack.dgPoints.algebra _).app _ y = (Prestack.dgPoints.algebra _).app _ y')
    (φ : (RootedGrassmannianPoint.toRooted k H X n).obj (deRhamPointObject _ y) ⟶
      (RootedGrassmannianPoint.toRooted k H X n).obj (deRhamPointObject _ y'))
    {h₀ : _ = _} (hφ : (RootedChainPoint.toBase k H X).map φ = eqToHom h₀) {j : ℤ}
    (h : ValueVanishes _ (grassmannianRestriction M hM) y j) :
    ValueVanishes _ (grassmannianRestriction M hM) y' j := by
  revert hM
  obtain ⟨σ, s, hs⟩ := M
  rintro (rfl : σ = _) h
  unfold ValueVanishes at h ⊢
  rw [sectionValue_grassmannianRestriction] at h ⊢
  let G := grassmannianGerbe k H X n
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let N := nerve (SubOperation FactorisationOperad.toFinPtd
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))))
  let W := dgPointsOver (automorphicPoints.toAlgebras k H X)
  let R : (DGAlgebra k) _⦋0⦌ := (Prestack.dgPoints.algebra _).app _ y
  let p₀ : N _⦋0⦌ := ComposableArrows.mk₀ (singlePart (heckeColour n))
  let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  let b : S _⦋0⦌ := (ComposableArrows.mk₀ (identity (heckeColour n)), (toAnimated k).app _ R)
  -- the two base vertices
  have hA : y.1.1.1.2 = (toAnimated k).app _ R := y.2
  have hA' : y'.1.1.1.2 = (toAnimated k).app _ R :=
    y'.2.trans (congrArg (fun r => (toAnimated k).app (op ⦋0⦌) r) halg.symm)
  have hb : (reducedChains (k := k)).app _ b = (nerveMap (RootedChainPoint.toBase k H X)).app
      (op ⦋0⦌) (ComposableArrows.mk₀
        ((RootedGrassmannianPoint.toRooted k H X n).obj (deRhamPointObject _ y))) := by
    refine ComposableArrows.ext₀ ?_
    have := congrArg (fun F : (G.obj) ⥤ _ => F.obj (deRhamPointObject G y))
      (RootedGrassmannianPoint.toRooted_toBase k H X n)
    refine Eq.trans ?_ this.symm
    refine Prod.ext rfl ?_
    exact (congrArg (fun z => ((animatedAlgebras.reducedPiZero k).app _ z :
      ComposableArrows _ 0).left) hA.symm).trans
        (congrArg (fun z : ComposableArrows _ 0 => z.left) y.1.1.2).symm
  have hb₁ : (reducedChains (k := k)).app (op ⦋1⦌) (S.σ 0 b) =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
    rw [SSet.σ_naturality_apply, hb]
    refine (congrArg ((nerve (OperationWithAlgebra k)).σ 0) (ComposableArrows.ext₀ rfl :
      _ = ComposableArrows.mk₀ ((RootedChainPoint.toBase k H X).obj _))).trans ?_
    refine (nerve.σ₀_mk₀_eq _).trans (ComposableArrows.ext₁ rfl h₀ ?_)
    show 𝟙 _ = eqToHom rfl ≫ (RootedChainPoint.toBase k H X).map φ ≫ eqToHom h₀.symm
    rw [hφ]
    simp
  obtain ⟨z, hz, hc⟩ := exists_simplex _ _ _ _ hb₁
  obtain ⟨w, hw, hR⟩ := exists_simplex (automorphicPoints.toAlgebras k H X) (toAnimated k) z
    ((DGAlgebra k).σ 0 R)
    ((congrArg Prod.snd hz).trans (SSet.σ_naturality_apply (toAnimated k) 0 R).symm)
  have hp : (nerveMap (SubOperation.toOperation _)).app (op ⦋1⦌) (N.σ 0 p₀) = ω.app _ w := by
    refine (SSet.σ_naturality_apply _ 0 _).trans (Eq.trans ?_
      ((congrArg (fun t => (automorphicPoints.toOperation k H X).app _ t) hw).trans
        (congrArg Prod.fst hz)).symm)
    exact congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨e, hq, hr⟩ := exists_simplex _ _ _ _ hp
  let P := partPoints ω (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
  -- its ends
  have hend : ∀ (i : Fin 2) (v : (Prestack.dgPoints (ClassicalPrestack.deRham G) :
      SSet.{u + 1}) _⦋0⦌), v.1.1.1.2 = (toAnimated k).app _ R →
      (Prestack.dgPoints.algebra _).app _ v = R →
      (nerve (RootedChainPoint.{u, u + 1} k H X)).δ i (ComposableArrows.mk₁ φ) =
        ComposableArrows.mk₀ ((RootedGrassmannianPoint.toRooted k H X n).obj
          (deRhamPointObject G v)) →
      P.δ i e = (grassmannianParts k H X n).app _ v := by
    intro i v hv hvR hvc
    refine simplex_eq ?_ (simplex_eq (simplex_eq ?_ ?_) ?_)
    · refine ((SSet.δ_naturality_apply _ i e).trans (congrArg (N.δ i) hq)).trans
        (Eq.trans ?_ (grassmannianParts_part v).symm)
      fin_cases i
      · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
      · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
    · refine Eq.trans ?_ (grassmannianParts_base v).symm
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hr, hw]
      refine (SSet.δ_naturality_apply (automorphicPoints k H X).hom i z).trans ?_
      refine (congrArg (S.δ i) hz).trans ?_
      rw [hv]
      fin_cases i
      · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
      · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
    · refine Eq.trans ?_ (grassmannianParts_chains v).symm
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hr, hw]
      refine (SSet.δ_naturality_apply (automorphicPoints.toChains k H X) i z).trans ?_
      exact (congrArg ((nerve _).δ i) hc).trans hvc
    · refine Eq.trans ?_ (grassmannianParts_algebra v).symm
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hr, hR, hvR]
      fin_cases i
      · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
      · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
  let E : SSet.Edge (s.app _ ((grassmannianParts k H X n).app _ y))
      (s.app _ ((grassmannianParts k H X n).app _ y')) :=
    { edge := s.app _ e
      src_eq := (SSet.δ_naturality_apply s 1 e).symm.trans (congrArg (s.app _)
        (hend 1 y hA rfl (ComposableArrows.ext₀ rfl)))
      tgt_eq := (SSet.δ_naturality_apply s 0 e).symm.trans (congrArg (s.app _)
        (hend 0 y' hA' halg.symm (ComposableArrows.ext₀ rfl))) }
  have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) e
  refine homologyVanishes_of_constantEdge E (hs.2 e (Subsingleton.elim (α := Fin 1) _ _))
    (v := R) ?_ ?_ h
  · refine (congrArg Prod.fst hbase).trans ?_
    exact (congrArg ((pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _)
      hr).trans hR
  · refine (congrArg Prod.snd hbase).trans ?_
    refine (congrArg ((nerveMap (SubOperation.toFinPtd _)).app _) hq).trans ?_
    refine (SSet.σ_naturality_apply _ 0 _).trans (congrArg (NFin.{u + 1}.σ 0) ?_)
    exact ComposableArrows.ext₀ (congrArg FinPtd.of (leaves_singlePart _))

/-- Isomorphic chains with roots over one algebra: vanishing of homology at the two points is
equivalent. -/
theorem valueVanishes_grassmannianRestriction_iff
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌}
    (halg : (Prestack.dgPoints.algebra _).app _ y = (Prestack.dgPoints.algebra _).app _ y')
    (φ : (RootedGrassmannianPoint.toRooted k H X n).obj (deRhamPointObject _ y) ≅
      (RootedGrassmannianPoint.toRooted k H X n).obj (deRhamPointObject _ y'))
    {h₀ : _ = _} (hφ : (RootedChainPoint.toBase k H X).map φ.hom = eqToHom h₀) (j : ℤ) :
    ValueVanishes _ (grassmannianRestriction M hM) y j ↔
      ValueVanishes _ (grassmannianRestriction M hM) y' j := by
  refine ⟨valueVanishes_grassmannianRestriction_of_hom M hM halg φ.hom hφ,
    valueVanishes_grassmannianRestriction_of_hom M hM halg.symm φ.inv (h₀ := h₀.symm) ?_⟩
  rw [← cancel_epi ((RootedChainPoint.toBase k H X).map φ.hom), ← Functor.map_comp,
    φ.hom_inv_id, CategoryTheory.Functor.map_id, hφ, eqToHom_trans, eqToHom_refl]

omit [IsProper X.hom] in
/-- The value of a pullback of crystals at a point is the value at the image of the point. -/
theorem sectionValue_dmodPullback {Y Z : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionValue Y.deRham ((ClassicalPrestack.dmodPullback F).app _ G) y =
      Prestack.sectionValue Z.deRham G
        ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ y) := by
  let f := ClassicalPrestack.deRhamMap (k := k) F
  have hι : Prestack.pullback f ≫ (Prestack.QCohTensor Y.deRham).ι =
      (Prestack.QCohTensor Z.deRham).ι ≫
        (MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) G.1
  rw [sectionValue_eq_section, sectionValue_eq_section]
  have e₁ := (congrArg (fun z => (homVertexEquiv _ _).symm z.1) e).trans
    (homVertexEquiv_symm_pre_app (Prestack.dgPointsMap f) _)
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) y
  rw [NatTrans.comp_app_apply] at e₂
  rw [show ((ClassicalPrestack.dmodPullback F).app (op ⦋0⦌) G).1 =
    (Prestack.pullback f).app (op ⦋0⦌) G.1 from rfl]
  exact e₂

/-- The homology of the value of a sheaf on the affine Grassmannian at a rational point is that
at the point of the Grassmannian over the curve. -/
theorem valueVanishes_fibreRestriction_iff (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌) (j : ℤ) :
    ValueVanishes _ (fibreRestriction M hM x) y j ↔
      ValueVanishes _ (grassmannianRestriction M hM)
        ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion x))).app _ y) j :=
  iff_of_eq (congrArg (fun t => ∀ a, ((tupleOf t).obj a).toDGModule.HomologyVanishes j)
    (sectionValue_dmodPullback (grassmannianGerbeAt.inclusion x) _ y))

end LanglandsTheory

end
