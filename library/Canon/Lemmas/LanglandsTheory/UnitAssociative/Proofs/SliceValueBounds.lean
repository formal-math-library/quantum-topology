import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepTensorBound

/-!
# The bound on the slice of steps

A crystal on the chains of steps over a point of their whole whose pullback to the chains with
roots is that of a tensor product over the steps has, at the field points with steps of shapes `l`,
no values above `-⟨2ρ, l₀ + l₁⟩`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.forall_homologyVanishes_iff_of_classicalHom`: points over fields joined by a
  morphism;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_of_sliceSteps`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory CommDGAlgCat
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

section Field

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  (N : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)

/-- **Points over field algebras whose classical points are joined by a morphism have homology in
the same degrees.** -/
theorem forall_homologyVanishes_iff_of_classicalHom
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (hS : IsFieldAlgebra S) {y x : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R)
    (hx : (Prestack.dgPoints.algebra X.deRham).app _ x = algebraVertex S)
    (m : ClassicalPrestack.classicalPointAt y ⟶ ClassicalPrestack.classicalPointAt x) (n : ℤ) :
    (∀ a, ((Prestack.valueTuple X.deRham N y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Prestack.valueTuple X.deRham N x).obj a).toDGModule.HomologyVanishes n := by
  let _ : Field (X.p.obj (ClassicalPrestack.classicalPointAt x)) :=
    (isField_classicalPointAt hS hx).toField
  let g := AlgHom.id k (X.p.obj (ClassicalPrestack.classicalPointAt x))
  obtain ⟨T, ε, z, z', e, e', ψ, ψ', h, h', hT, hz, hz', hψ, hψ'⟩ :=
    exists_common_fieldExtension hy hx m (𝟙 _) _ g g
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := X.existsUnique_factor ψ ψ' (eqToHom (h.symm.trans h')) (by
    rw [hψ, hψ']
    simp only [Category.assoc, eqToHom_trans])
  obtain ⟨d, -⟩ := exists_invertible_edge_of_vertical (W := X) (x := z) (y := z')
    (b := ClassicalPrestack.classicalPointAt z) (nerveEquiv.symm_apply_apply _).symm
    (hz.trans hz'.symm) θ (h.symm.trans h') hθ
  exact (forall_homologyVanishes_iff_of_fieldEdge N e hy hz hR hT n).trans
    ((forall_homologyVanishes_iff_of_fieldEdge N d hz hz' hT hT n).trans
      (forall_homologyVanishes_iff_of_fieldEdge N e' hx hz' hS hT n).symm)

/-- Crystals with isomorphic pullbacks have homology in the same degrees at the two images of a
point. -/
theorem forall_homologyVanishes_iff_of_pullbackIso {A B B' : Prestack k} (f : A ⟶ B) (g : A ⟶ B')
    {N : Prestack.qcohHo.obj (op B)} {N' : Prestack.qcohHo.obj (op B')}
    (e : (Prestack.sheafPullback f).obj N ≅ (Prestack.sheafPullback g).obj N')
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {q : (Prestack.dgPoints A : SSet.{u + 1}) _⦋0⦌}
    (hq : (Prestack.dgPoints.algebra A).app _ q = algebraVertex R) (n : ℤ) :
    (∀ a, ((Prestack.valueTuple B N.as.as ((Prestack.dgPointsMap f).app _ q)).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Prestack.valueTuple B' N'.as.as ((Prestack.dgPointsMap g).app _ q)).obj
        a).toDGModule.HomologyVanishes n := by
  obtain ⟨N, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨N', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N'
  have h := Prestack.forall_homologyVanishes_iff_of_iso hq
    ((SSet.hoFunctor.map (Prestack.pointValue hq)).toFunctor.mapIso e) n
  have key : ∀ {C : Prestack k} (g : A ⟶ C) (P : (Prestack.QCoh C : SSet.{u + 1}) _⦋0⦌),
      (∀ a, ((Prestack.valueTuple A ((Prestack.underlyingPullback g).app _ P) q).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Prestack.valueTuple C P ((Prestack.dgPointsMap g).app _ q)).obj
        a).toDGModule.HomologyVanishes n := fun g P => by
    rw [Prestack.valueTuple_pullback]
  exact (key f _).symm.trans (h.trans (key g _))

end Field

namespace UnitAssociative

open LanglandsTheory.Translations (stepsOperation stepSlice)
open LanglandsTheory.Hecke (RootedFibre forgetObj sliceForget outputPart toOutputPart
  chainBase_exists_lift chainBase_existsUnique_factor)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
    (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : HopfAlgebra.IsReductive k H) {T : HopfAlgebra.BorelTorus k H Λ}
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)
  (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
  {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
    (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
  (θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hR hR' hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hR hR' hc hW _)).app _
        (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := 1))
          (isCorrespondenceSection_sectionAt F hF _)))) m.1)
  (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
    ((SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1))))
  (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)

include hH hFM hinert hperverse hdelta hθp hθ in
/-- **On the slice of steps the values at the field points with steps of shapes `l` vanish above
`-⟨2ρ, l₀ + l₁⟩`**, for a crystal with the pullback to the chains with roots of the tensor product
over the steps. -/
theorem forall_homologyVanishes_of_sliceSteps
    {M₀ : Prestack.qcohHo.obj (op (stepSlice 1 (forgetObj w)).deRham)}
    (j₀ : (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj
        (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
        ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation.{u} 1))).toFunctor ⋙ coyoneda.obj (op w))))).obj
          (SSet.hoObj m) ≅
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (sliceForget hR hR' chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) w))).obj M₀)
    {l : Fin 2 → (Λ →+ ℤ)} (hl : ∀ i, T.IsDominant (l i))
    {z : (stepSlice 1 (forgetObj w)).obj}
    {z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))) w).obj}
    (j : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
      (toOutputPart (stepsOperation.{u} 1)) w).obj z')
    (hz' : IsField z'.1.1.chain.algebra)
    (hsteps : ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i z'.1.1 G.obj.point ∧ HasPositionShape G.obj T (l i))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R)
    (hyz : ClassicalPrestack.classicalPointAt y = z)
    {n : ℤ} (hn : -((l 0 + l 1) T.twoRho) < n) :
    ∀ i, ((Prestack.valueTuple (stepSlice 1 (forgetObj w)).deRham M₀.as.as y).obj
      i).toDGModule.HomologyVanishes n := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation.{u} 1))
  let WR := sliceTotal TR w
  let φ := sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) w
  let t := ClassicalPrestack.elementsProj
    (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
    (TR.toFunctor ⋙ coyoneda.obj (op w))
  -- a dg point over `z'` with isomorphic algebras
  have hK : IsField (WR.p.obj z') := hz'
  have : IsDomain (WR.p.obj z') := hK.isDomain
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (WR.p.obj z')
  obtain ⟨q, ψ, h, hq, hψ⟩ := exists_dgPoint_of_classicalPoint (X := WR) ε
  have hS : IsFieldAlgebra (resolvedAlgebra (ofAlgebra k (WR.p.obj z' : Type u))) := by
    let _ : Field (WR.p.obj z') := hK.toField
    exact isFieldAlgebra_resolvedAlgebra _
  -- its images among the chains of steps and the chains with roots over the steps
  let x := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap φ)).app _ q
  have hx := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap φ) q).trans hq
  let v := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap t)).app _ q
  have hv := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap t) q).trans hq
  refine (forall_homologyVanishes_iff_of_classicalHom M₀.as.as hRf hS hy hx
    (eqToHom hyz ≫ j ≫ φ.map ψ ≫ eqToHom (classicalPointAt_dgPointsMap φ q).symm) n).2 ?_
  refine (forall_homologyVanishes_iff_of_pullbackIso _ _ j₀ hq n).1 ?_
  -- the chain of the image
  have hcl : ClassicalPrestack.classicalPointAt v = t.obj (ClassicalPrestack.classicalPointAt q) :=
    classicalPointAt_dgPointsMap t q
  let y' : z'.1.1 ⟶ (ClassicalPrestack.classicalPointAt v).1 :=
    (t.map ψ ≫ eqToHom hcl.symm).1
  have hsum : ∑ i, l i = l 0 + l 1 := Fin.sum_univ_two l
  refine forall_homologyVanishes_of_steps (p := 1) hR @hR' hc hW hH F hF hFM hinert hperverse hdelta
    θ hθp hθ hS hv y' ?_ ?_ hl hsteps (hsum ▸ hn)
  · refine IsHomLift.of_fac' _ _ _ (Prod.ext z'.1.2 rfl)
      (Prod.ext (ClassicalPrestack.classicalPointAt v).2 rfl) (Prod.ext ?_ ?_)
    · exact (fiber_map_fst (RootedChainPoint.toBase k H X) (t.map ψ ≫ eqToHom hcl.symm)).trans
        (by simp; rfl)
    · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · let V := operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1)
    have hmap : V.p.map (t.map ψ ≫ eqToHom hcl.symm) =
        eqToHom (t.w_obj z') ≫ (ε.hom ≫ eqToHom h) ≫
          eqToHom ((t.w_obj _).symm.trans (congrArg V.p.obj hcl.symm)) := by
      rw [Functor.map_comp, eqToHom_map,
        show V.p.map (t.map ψ) = _ from Functor.congr_hom t.w ψ, hψ]
      simp
    change IsIso (V.p.map (t.map ψ ≫ eqToHom hcl.symm))
    rw [hmap]
    infer_instance

end UnitAssociative

end LanglandsTheory

end
