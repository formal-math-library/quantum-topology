import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleLifts
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundleOfPoint

/-!
# Restriction from the lifted vertices lifts deformations over a chart

Over an ordinary algebra, at a diagram on the lifted vertices whose bundle is met by a family with
surjective scaled Čech map, restriction to the common vertices lifts deformations over `T ⊕ N`.

## Main results

* `LanglandsSpectral.PoleChart.surjective_relFibre_map_secondToLifted`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat
open HopfAlgebra (PointDerivation adjointCoact antipode)
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}
  (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
  (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (chartFamilies H P.C).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  {n : ℕ} {d : Fin n → Fin n → H} {e : Module.Basis (Fin n) k (PointDerivation k H)}
  (he : ∀ j, adjointCoact k H (e j) = ∑ i, e i ⊗ₜ d i j)
  (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))

/-- Restriction from the lifted to the common vertices. -/
abbrev secondRestriction (Z : DerivedGeometry.Prestack k) :=
  diagramRestrict (F := IsLiftedVertex.ι ⋙ P.poleDiagram) Z secondToLifted
    (rfl : _ = (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).ι ⋙
      P.poleDiagram)

include hψ hfX hwX he hc in
/-- **Restriction to the common vertices lifts deformations** at a point over an ordinary algebra
whose bundle is met by a family with surjective scaled Čech map. -/
theorem surjective_relFibre_map_secondToLifted (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] {c₀ b : ChartFamily H P.C} (u₀ : c₀ ⟶ b)
    (hsurj : Function.Surjective (c₀.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g))
    (hb : b.base = CommAlgCat.of k T)
    (y : Δ[0] ⟶ pullback (diagramStack (IsLiftedVertex.ι ⋙ P.poleDiagram) BG).obj.hom
      (SSet.const (X := Δ[0]) (discretePoint (CommAlgCat.of k T))))
    (h : SSet.π₀.mk (SSet.yonedaEquiv (fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX hb)) =
      SSet.π₀.mk (SSet.yonedaEquiv (y ≫
        SSet.overFibreMap (P.liftedBundle BG) (discretePoint (CommAlgCat.of k T))))) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map
      (discreteEdge_app_one (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N))) y
      (P.secondRestriction BG))) := by
  obtain ⟨fP, hfP, hwP⟩ :=
    DiagramPoint.exists_isDiagramFamily_values (IsLiftedVertex.ι ⋙ P.poleDiagram) hψ
  obtain ⟨s, hs⟩ := (hwP (nerveEquiv.symm (CommAlgCat.of k T))).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv y))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  obtain ⟨a, ha, rfl⟩ := exists_fibrePointOfObj_eq z
  obtain ⟨R, tors, iso⟩ := a
  change R = CommAlgCat.of k T at ha
  subst ha
  let a : DiagramPoint H (liftedAlgebras P) := ⟨CommAlgCat.of k T, tors, iso⟩
  have hpt : SSet.π₀.mk (SSet.yonedaEquiv (DiagramPoint.point fP a)) =
      SSet.π₀.mk (SSet.yonedaEquiv y) := by
    refine Eq.trans (congrArg SSet.π₀.mk ?_) hs
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv
      (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [DiagramPoint.point_fst]
    exact (fibreFamilyPoint_fst (r := DiagramPoint.algebra H (liftedAlgebras P)) fP (y := a)
      rfl).symm
  have hbundle : SSet.π₀.mk (SSet.yonedaEquiv
        (fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX hb)) =
      SSet.π₀.mk (SSet.yonedaEquiv (DiagramPoint.point fP a ≫
        SSet.overFibreMap (P.liftedBundle BG) (discretePoint a.base))) := by
    refine h.trans ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg _ hpt.symm
  obtain ⟨χ₀, θ₀, hθ₀⟩ := P.exists_bundleValues_hom hfX hfP hwX u₀ a hb hbundle
  let ι : CommAlgCat.of k T ⟶ CommAlgCat.of k (TrivSqZeroExt T N) :=
    CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k T N)
  exact DiagramPoint.surjective_relFibre_map_restrict hψ secondToLifted hfP a
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N))
    (exists_lift_deformation he a _ ι
      (CommAlgCat.hom_ext (AlgHom.ext fun t ↦ TrivSqZeroExt.fst_inl N t))
      ⟨2, TrivSqZeroExt.kerIdeal_sq T N⟩ c₀ χ₀ θ₀ hθ₀ hc hsurj) y hpt

end LanglandsSpectral.PoleChart

end
