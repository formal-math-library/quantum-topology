import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PointsOverAlgebras
import Canon.Lemmas.LanglandsStatement.HeckeTwist.ConstantLoops
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.GerbeProduct

/-!
# Inverse images along morphisms that forget automorphisms

A morphism of prestacks in groupoids that takes automorphisms of points to identities takes their
loops of dg points to constant loops.  So the inverse image of an invertible D-module is not negated
by these loops.  Hence D-modules pulled back from the base of a gerbe of square roots are not
twisted, and D-modules twisted by two lines are fixed, not negated, by the sign of both roots.

## Main results

* `LanglandsStatement.dmodPullback_notMem_negatedSheaves`: the inverse image is not negated.
* `LanglandsStatement.dmodPullback_notMem_halfTwistedProd`,
  `LanglandsStatement.dmodPullback_notMem_heckeTwisted`: it is not twisted by a line on the base.
* `LanglandsStatement.dmodPullback_notMem_negatedSheaves_negBoth`: the sign of both roots.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack ClassicalLanglands

noncomputable section

namespace LanglandsStatement

section Loops

variable {k : Type u} [CommRing k] {W W' : ClassicalPrestack k}

/-- At every dg point there is a loop of an automorphism of the points over their algebras. -/
theorem exists_mem_automorphismLoops {ν : ∀ P : W.obj, P ⟶ P} (hν : ∀ P, W.p.map (ν P) = 𝟙 _)
    (y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ e ∈ automorphismLoops ν, (Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 1 e = y := by
  obtain ⟨⟨⟨⟨p, a⟩, hpa⟩, R⟩, hy⟩ := y
  let P : W.obj := ComposableArrows.obj' p 0
  have h₁ : W.pointsProjection.app (op ⦋1⦌) (ComposableArrows.mk₁ (ν P)) =
      (nerve (CommAlgCat.{u} k)).σ 0 (W.pointsProjection.app (op ⦋0⦌) p) :=
    ComposableArrows.ext₁ rfl rfl (by
      change W.p.map (ν P) = 𝟙 _ ≫ W.p.map (p.map (𝟙 _)) ≫ 𝟙 _
      rw [hν, p.map_id, W.p.map_id, Category.comp_id, Category.comp_id])
  have he := (h₁.trans (congrArg ((nerve (CommAlgCat.{u} k)).σ 0) hpa)).trans
    (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) (0 : Fin 1) a).symm
  let e : (ClassicalPrestack.deRham W).points _⦋1⦌ := ⟨(_, (animatedAlgebras k).σ 0 a), he⟩
  have he' := (congrArg ((animatedAlgebras k).σ 0) hy).trans
    (SSet.σ_naturality_apply (toAnimated k) (0 : Fin 1) R).symm
  refine ⟨⟨(e, (DGAlgebra k).σ 0 R), he'⟩, ⟨P, a, R, rfl, rfl⟩, ?_⟩
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact ComposableArrows.ext₀ rfl
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R

/-- A morphism that takes the automorphisms to identities takes their loops to constant loops. -/
theorem dgPointsMap_automorphismLoop (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    {ν : ∀ P : W.obj, P ⟶ P} (hF : ∀ P, F.map (ν P) = 𝟙 _)
    {e : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ automorphismLoops ν) :
    (Prestack.dgPointsMap (deRhamMap F)).app _ e =
      (Prestack.dgPoints W'.deRham : SSet.{u + 1}).σ 0 ((Prestack.dgPointsMap (deRhamMap F)).app _
        ((Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 1 e)) := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ (ν P) ∧ b = (animatedAlgebras k).σ 0 a :=
    Prod.ext_iff.1 h₁
  obtain rfl : S = (DGAlgebra k).σ 0 R := h₂
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact ComposableArrows.ext₁ rfl rfl (by
      change F.map (ν P) = 𝟙 _ ≫ F.map (𝟙 P) ≫ 𝟙 _
      rw [hF, F.map_id, Category.comp_id, Category.comp_id])
  · exact (congrArg ((animatedAlgebras k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a)).symm
  · exact (congrArg ((DGAlgebra k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R)).symm

variable [Algebra ℚ k] {S S' : (Prestack.QCoh W'.deRham : SSet.{u + 1}) _⦋0⦌}
  {t : (Prestack.QCohTensor W'.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The inverse image of an invertible sheaf along a morphism that takes automorphisms to
identities is not negated by them**, over a prestack with a point over a non-zero algebra. -/
theorem dmodPullback_notMem_negatedSheaves (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    {ν : ∀ P : W.obj, P ⟶ P} (hF : ∀ P, F.map (ν P) = 𝟙 _)
    {l : Set ((Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌)} (hl : automorphismLoops ν ⊆ l)
    (P : W.obj) [Nontrivial (W.p.obj P)]
    (ht : InfinityCat.IsTensorOf (Prestack.qcohProj W'.deRham) ![S.1, S'.1] t)
    (ht₀ : InfinityCat.IsTensorOf (Prestack.qcohProj W'.deRham) ![] t) :
    (dmodPullback F).app _ S ∉ (Prestack.negatedSheaves W.deRham l).obj _ := fun h => by
  have hν (Q : W.obj) : W.p.map (ν Q) = 𝟙 _ := by
    have := Functor.congr_hom F.w.symm (ν Q)
    simpa [hF] using this
  obtain ⟨y, hy⟩ := exists_nontrivial_dgPoint P
  obtain ⟨e, he, rfl⟩ := exists_mem_automorphismLoops hν y
  have key : Prestack.IsNegatedBy W'.deRham S ((Prestack.dgPointsMap (deRhamMap F)).app _ e) :=
    (vertex_mem_fullSubcomplex_iff _).1 h e (hl he)
  rw [dgPointsMap_automorphismLoop F hF he] at key
  exact Prestack.not_isNegatedBy_σ (h₀ := hy) ht ht₀ key

end Loops

section Product

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- The product of the gerbe of square roots of a line with a prestack, over that of the base. -/
abbrev squareRootGerbeProdProj :
    ((squareRootGerbe L).prod T).toBasedCategory ⥤ᵇ (W.prod T).toBasedCategory :=
  (SatakeTheory.Tori.prodToGerbe L T).comp (squareRootGerbeProj _)

/-- Negating a root twice is the identity. -/
theorem prodNeg_comp_prodNeg (P : ((squareRootGerbe L).prod T).obj) :
    prodNeg L T P ≫ prodNeg L T P = 𝟙 P :=
  FiberProductPoint.Hom.ext (SquareRootPoint.Hom.ext (Category.comp_id _)
    (AddMonoidHom.ext fun _ => neg_neg _)) (Category.comp_id _)

variable [Algebra ℚ k] {S S' : (Prestack.QCoh (W.prod T).deRham : SSet.{u + 1}) _⦋0⦌}
  {t : (Prestack.QCohTensor (W.prod T).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The inverse image from the base of an invertible D-module is not half-twisted.** -/
theorem dmodPullback_notMem_halfTwistedProd (P : ((squareRootGerbe L).prod T).obj)
    [Nontrivial (((squareRootGerbe L).prod T).p.obj P)]
    (ht : InfinityCat.IsTensorOf (Prestack.qcohProj (W.prod T).deRham) ![S.1, S'.1] t)
    (ht₀ : InfinityCat.IsTensorOf (Prestack.qcohProj (W.prod T).deRham) ![] t) :
    (dmodPullback (squareRootGerbeProdProj L T)).app _ S ∉ (halfTwistedProd L T).obj _ :=
  dmodPullback_notMem_negatedSheaves _ (fun _ => FiberProductPoint.Hom.ext rfl rfl) subset_rfl P
    ht ht₀

end Product

section Hecke

variable {k : CommRingCat.{u}} {X G : Over (AlgebraicGeometry.Spec k)} [GrpObj G]
  [AlgebraicGeometry.IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {H : ClassicalPrestack k} (ρ : StackLine H)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The gerbe of pairs of roots over the base change of the Hecke stack. -/
abbrev heckeGerbeProj :
    (heckeGerbe L ρ r g).toBasedCategory ⥤ᵇ (heckeBaseChange X G ι g).toBasedCategory :=
  SatakeTheory.HeckeKernel.fiberProductMapFst ((fiberProductFst _ _).comp (squareRootGerbeProj _))
    (heckePoints X G ι) g

variable [Algebra ℚ k]

/-- **The inverse image from the Hecke stack of an invertible D-module is not twisted.** -/
theorem dmodPullback_notMem_heckeTwisted (P : (heckeGerbe L ρ r g).obj)
    [Nontrivial ((heckeGerbe L ρ r g).p.obj P)]
    {S S' : (Prestack.QCoh (heckeBaseChange X G ι g).deRham : SSet.{u + 1}) _⦋0⦌}
    {t : (Prestack.QCohTensor (heckeBaseChange X G ι g).deRham : SSet.{u + 1}) _⦋0⦌}
    (ht : InfinityCat.IsTensorOf (Prestack.qcohProj _) ![S.1, S'.1] t)
    (ht₀ : InfinityCat.IsTensorOf (Prestack.qcohProj _) ![] t) :
    (dmodPullback (heckeGerbeProj L ρ r g)).app _ S ∉ (heckeTwisted L ρ r g).obj _ :=
  dmodPullback_notMem_negatedSheaves _ (ν := heckeGerbeNegFst L ρ r g)
    (fun _ => FiberProductPoint.Hom.ext rfl rfl) Set.subset_union_left P ht ht₀

/-- **The negation of both roots does not negate** the inverse image along the map over `h'` of an
invertible D-module. -/
theorem dmodPullback_notMem_negatedSheaves_negBoth (P : (heckeGerbe L ρ r g).obj)
    [Nontrivial ((heckeGerbe L ρ r g).p.obj P)]
    (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
      (L.pullback (heckeModified X G ι)))
    {S S' : (Prestack.QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌}
    {t : (Prestack.QCohTensor ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌}
    (ht : InfinityCat.IsTensorOf (Prestack.qcohProj _) ![S.1, S'.1] t)
    (ht₀ : InfinityCat.IsTensorOf (Prestack.qcohProj _) ![] t) :
    (dmodPullback (heckeGerbeTarget L ρ r g φ)).app _ S ∉
      (Prestack.negatedSheaves (heckeGerbe L ρ r g).deRham (automorphismLoops fun Q =>
        heckeGerbeNegFst L ρ r g Q ≫ heckeGerbeNegSnd L ρ r g Q)).obj _ :=
  dmodPullback_notMem_negatedSheaves _ (fun Q => by
    rw [Functor.map_comp, heckeGerbeTarget_map_negFst, heckeGerbeTarget_map_negSnd]
    exact prodNeg_comp_prodNeg L T _) subset_rfl P ht ht₀

end Hecke

end LanglandsStatement

end
