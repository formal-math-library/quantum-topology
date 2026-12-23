import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TrivialDeterminant
import Canon.Lemmas.ClassicalLanglands.Connection.ChartDerivatives
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Assembly
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupObj
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.CurveCohomology
import Canon.Lemmas.LanglandsSpectral.RK1.CurveTransport
import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.CurveRestriction
import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.FrameTangents
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.CurveBase
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.RigidifiedBijection
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.RigidifiedPoints
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackTorsor
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.JacobianTorsor
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.RigidifiedTerminal

/-!
# The universal extension of a curve and the formal section over it

A pointed smooth projective curve `(X, x)` has a Jacobian `J` and a commutative group `V` with a
torsor of `𝔾ₘ` on `J × V` with an addition and a formal section, whose inverse image on `X × V`
with the connection of the formal section, rigidified at `x`, is the terminal rigidified local
system of rank one.

Original citation: Mazur, Messing, Universal extensions and one dimensional crystalline cohomology.
See more: Laumon, Transformation de Fourier généralisée, arXiv:alg-geom/9603004, §2, Théorème
(2.1.2), Théorème (2.2.1); Cais, Canonical extensions of Néron models of Jacobians, arXiv:0909.1849.

## Main results

* `LanglandsSpectral.exists_universalExtension_curve`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open ClassicalLanglands.Picard
open scoped MonObj

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open Scheme.Modules (pullbackPushforwardAdjunction)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **The universal extension of a curve with its formal section.**  The Jacobian has a dual
`(D, Pd)`, the moduli `V` of line bundles with connection on the Jacobian lies affinely over `D`,
and the line of the torsor on `J × V` is the inverse image of the Poincaré bundle; the dual is the
Jacobian, compatibly with the universal bundle on the curve. -/
theorem exists_universalExtension_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (C : TwoChartCover X.hom) (J : Over (Spec (CommRingCat.of k)))
      (r : (picardDegreeFunctor x 0).RepresentableBy J),
      letI := jacobianGrpObj C x r
      ∃ (_ : IsAbelianVariety J) (_ : IsCommMonObj J) (_ : Smooth J.hom)
        (D : Over (Spec (CommRingCat.of k))) (_ : GrpObj D) (_ : IsAbelianVariety D)
        (Pd : RigidifiedLineBundle η[J] D) (Fr : InvariantFrame J) (V : Over D.left)
        (_ : GrpObj ((Over.map D.hom).obj V))
        (P₀ : ConnectionLineBundle J ((Over.map D.hom).obj V))
        (e : (connectionFunctor Fr Pd.bundle.2).RepresentableBy V)
        (φ₀ : (Scheme.Modules.pullback (J ◁ point V).left).obj Pd.bundle.1 ≅ P₀.obj)
        (E : SchemeTorsor (multiplicativeGroup k) (J ⊗ (Over.map D.hom).obj V))
        (e₀ : (Over.map D.hom).obj V ⟶ E.tot) (Φ : E.Addition e₀) (S : Φ.FormalSection)
        (P : SchemeTorsor (multiplicativeGroup k) (X ⊗ (Over.map D.hom).obj V))
        (m : SchemeTorsor.MapOver (Autoduality.curveMap r ▷ (Over.map D.hom).obj V) P E)
        (c : P.ConnectionAlongFst) (σ : (Over.map D.hom).obj V ⟶ P.tot),
        (IsDualAbelianVariety J D Pd ∧ Pd.IsTensorLaw ∧
          topologicalKrullDim J.left = Fr.rank ∧
          (FrameDerivative.ofConnection P₀.connection).congrIso φ₀ = e.homEquiv (𝟙 V) ∧
          IsMonHom (point V) ∧ Flat (point V).left ∧ IsAffineHom (point V).left ∧
          Nonempty (E.characterLine ≅
            (Scheme.Modules.pullback (J ◁ point V).left).obj Pd.bundle.1) ∧
          Nonempty (curveBundle (Autoduality.curveMap r) Pd.bundle.1 (point V) ≅
            P.characterLine) ∧
          ∃ (φ : D ≅ J) (U : RigidifiedLineBundle x J), IsMonHom φ.hom ∧
            (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U ∧
            ∀ (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ D),
              Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
                (Scheme.Modules.pullback (Autoduality.curveMap r ▷ T).left).obj
                  ((Scheme.Modules.pullback (J ◁ a).left).obj Pd.bundle.1))) ∧
        e₀ ≫ E.proj = lift 1 (𝟙 ((Over.map D.hom).obj V)) ∧ IsCurveConnection S m c ∧
        IsCommMonObj ((Over.map D.hom).obj V) ∧
        (letI := CurveBridge.isIntegral X.hom; letI := functionFieldAlgebra X.hom
          SmoothOfRelativeDimension (2 * genus k X.left.functionField)
            ((Over.map D.hom).obj V).hom) ∧
        ConnectedSpace ((Over.map D.hom).obj V).left ∧
        σ ≫ P.proj = sectionAlong x ((Over.map D.hom).obj V) ∧
        ∀ (T : Over (Spec (CommRingCat.of k))) (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
          (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong x T →
          ∃! h : T ⟶ (Over.map D.hom).obj V, ∃! n : SchemeTorsor.MapOver (X ◁ h) Q P,
            n.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
              (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ n.hom = h ≫ σ := by
  let _ : HasDerivedCategory X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{u} (CommRingCat.of k)) := HasDerivedCategory.standard _
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨C⟩ : Nonempty (TwoChartCover X.hom) := by
    have := CurveBridge.isCurveField X.hom
    obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := X.left.functionField)
    exact ⟨(exists_twoChartCover X.hom ht).choose⟩
  obtain ⟨J, r, j, hj, -, hju, hsm⟩ := C.exists_picardScheme x (d := 0)
  refine ⟨C, J, r, ?_⟩
  let := jacobianGrpObj C x r
  have hJs : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  obtain ⟨hproper, hconn⟩ : IsProper J.hom ∧ ConnectedSpace J.left := by
    obtain ⟨g, hg⟩ := C.exists_pointMap x r
    have : Nonempty J.left := ⟨(r.homEquiv.symm
      (⟨C.classAt x (1 : C.toTwoChartCurve.BundleClass k), (C.classAt_mem_iff x _ 0).2
        fun K _ _ _ _ ↦ by rw [map_one, add_zero]⟩ :
        (picardDegreeFunctor x 0).obj (op (specOver k k)))).left (IsLocalRing.closedPoint k)⟩
    exact C.isProper_and_connectedSpace x g r
      (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hg
  have hav : IsAbelianVariety J :=
    have := GeometricallyReduced.of_smooth J.hom
    have : IsAlgebraicVariety J.hom := {}
    have : IsGroupVariety J := {}
    { connectedSpace := hconn }
  have hJc : IsCommMonObj J := isCommMonObj_jacobianGrpObj C x r
  have : IsIntegral J.left := IsAbelianVariety.isIntegral J
  let f := Autoduality.curveMap r
  obtain ⟨U, hU'⟩ := Quotient.exists_rep (r.homEquiv (𝟙 J)).1
  have hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U := hU'.symm
  have hμ := nonempty_pullback_mul_iso C x r hU
  have hf := Autoduality.nonempty_tensor_curveMap_iso r hU
  obtain ⟨D, iD, Q, hQ, hT, hD, φ, hφhom, hφ⟩ :=
    Autoduality.exists_isDualAbelianVariety_jacobian C f r hU hj hju hμ hf
  -- the moduli of connections and their bundle on the curve
  have hdim : topologicalKrullDim J.left =
      (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension J.hom _
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  have hgenus : (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 =
      genus k X.left.functionField :=
    C.finrank_cohomologyModule_unit.symm.trans
      (CurveBridge.genus_eq_finrank_cohomology_one X.hom).symm
  obtain ⟨U₀, hU₀, ε₀, n, hb, hε⟩ := exists_cotangentChart (G := J)
  let := ε₀.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(J.left, U₀) k :=
    IsScalarTower.of_algebraMap_eq' ε₀.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(J.left, U₀))) ⟶ J :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(J.left, U₀) j₀ = 1 := hε
  have := IsAbelianVariety.smooth D
  have := IsAbelianVariety.isIntegral D
  let F := cotangentFrame b j₀ h₀
  obtain ⟨V, i, P₀, eV, φ₀, -, -, hcomm, hsmV, hconnV, hπ, hflat, -, haff, -, -, -, -, hφ₀⟩ :=
    exists_connectionModuli_representableBy F hdim hQ hT
  obtain ⟨C₀, hC₀φ⟩ := exists_connectionAlong_of_iso φ₀ P₀.connection
  have hC₀ : FrameDerivative.ofConnection (F := F) C₀ = eV.homEquiv (𝟙 V) := by
    refine Eq.trans ?_ hφ₀
    refine FrameDerivative.ext (funext fun l => funext fun W => AddMonoidHom.ext fun s => ?_)
    have hinv : Function.LeftInverse (fun z => (φ₀.inv.app W).hom z) (φ₀.hom.app W).hom := fun z =>
      congrArg (fun m => (Scheme.Modules.Hom.app m W).hom z) φ₀.hom_inv_id
    exact hinv.injective ((hC₀φ ⊤ W _ (F.field l) s).trans
      (FrameDerivative.app_congrIso_op φ₀
        (FrameDerivative.ofConnection (F := F) P₀.connection) l W s).symm)
  obtain ⟨C₀', hC₀', -⟩ :=
    existsUnique_pullbackConnection b j₀ h₀ f (curveHom f Q.bundle.1 (point V))
      (Q.bundle.2.pullback _) C₀
  have huniv : ∀ (T : Over (Spec (CommRingCat.of k))) (N : (X ⊗ T).left.Modules), N.IsInvertible →
      Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
        SheafOfModules.unit T.left.ringCatSheaf) →
      ∀ C' : ConnectionAlong (fst X T) (snd X T) N,
        ∃! h : T ⟶ (Over.map D.hom).obj V,
          ∃ χ : curveBundle f Q.bundle.1 (point V) ⟶
              (Scheme.Modules.pushforward (X ◁ h).left).obj N,
            IsIso (((pullbackPushforwardAdjunction (X ◁ h).left).homEquiv _ _).symm χ) ∧
              IsHorizontal C₀' C' (X ◁ h) (whiskerLeft_fst X h) χ := by
    intro T N hN hx C'
    refine existsUnique_map_of_connection b j₀ h₀ f
      (C.exists_ofFn_prod_eq x f r (C.classAt_mul_eq_of_tensorLaw r hU hμ)
        (C.classAt_div_eq_of_abelJacobi r hU hf)) Q.bundle.2 eV ?_ ?_ x ?_
      (surjective_app_snd_left x T ⊤) hC₀ hC₀' hN hx C'
    · rw [hdim, hgenus]
    · intro z
      obtain ⟨W, -, hzW, hW⟩ := exists_connectionAlong_chart F (isUnit_iff_ne_zero.2 two_ne_zero)
        Q.bundle.2 ⟨Q.rigidification⟩ hQ.hasPicZeroFibres z
      exact ⟨W, hzW, fun j hj => hW j hj⟩
    · exact fun hN hx hd => existsUnique_point_of_rigidified r hU φ hφ hN hx hd
  let W := (Over.map D.hom).obj V
  let π : W ⟶ D := point V
  obtain ⟨E, e₀, ⟨ψE⟩, he₀, ⟨Φ⟩⟩ := hQ.exists_torsor_addition hT π
  have hx := nonempty_pullback_sectionAlong_curveBundle_iso_unit
    (comp_abelJacobi_eq_unit r hU hμ hf) Q π
  have hM : (curveBundle f Q.bundle.1 π).IsInvertible := Q.bundle.2.pullback _
  obtain ⟨P, c, CP, σ, ψ, hσ, hCP, hψ⟩ :=
    SchemeTorsor.exists_rigidified_of_connection x hM hx C₀'
  -- the map to the torsor on the Jacobian
  let L := (Scheme.Modules.pullback (J ◁ π).left).obj Q.bundle.1
  let ψL : E.characterLine ≅ L := ψE
  have : IsIso (((pullbackPushforwardAdjunction (f ▷ W).left).homEquiv L
      (curveBundle f Q.bundle.1 π)).symm (curveHom f Q.bundle.1 π)) :=
    isIso_curveHom f Q.bundle.1 π
  let a : (Scheme.Modules.pullback (f ▷ W).left).obj E.characterLine ≅ P.characterLine :=
    (Scheme.Modules.pullback (f ▷ W).left).mapIso ψL ≪≫
      asIso (((pullbackPushforwardAdjunction (f ▷ W).left).homEquiv L
        (curveBundle f Q.bundle.1 π)).symm (curveHom f Q.bundle.1 π)) ≪≫ ψ
  let ν := (pullbackPushforwardAdjunction (f ▷ W).left).homEquiv E.characterLine P.characterLine
    a.hom
  have : IsIso (((pullbackPushforwardAdjunction (f ▷ W).left).homEquiv E.characterLine
      P.characterLine).symm ν) := by
    rw [Equiv.symm_apply_apply]
    infer_instance
  obtain ⟨m, hm, -⟩ := SchemeTorsor.existsUnique_mapOver_of_lineHom ν
  -- the connection on the Jacobian and its formal section
  have : IsLocallyNoetherian J.left := LocallyOfFiniteType.isLocallyNoetherian J.hom
  have : IsNoetherianRing Γ(J.left, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  obtain ⟨CE₀, -⟩ := exists_connectionAlong_of_iso ψL C₀
  have := SchemeTorsor.isIso_adjoint_bundleComparison m
  obtain ⟨CE, hCE, -⟩ := existsUnique_connection_of_isPullbackConnection b j₀ h₀ f
    (SchemeTorsor.bundleComparison m (FDComod.character k (1 : ℤ)))
    (C.exists_ofFn_prod_eq x f r (C.classAt_mul_eq_of_tensorLaw r hU hμ)
      (C.classAt_div_eq_of_abelJacobi r hU hf))
    (SchemeTorsor.isInvertible_characterLine E) (SchemeTorsor.isInvertible_characterLine P)
    (by rw [hdim, hgenus]) CE₀ CP
  obtain ⟨χ, G, hG⟩ := exists_tangentFrame_cotangentFrame b j₀ h₀
  obtain ⟨S, hS⟩ := exists_connectionSection G hG
    (FrameDerivative.ofConnection (F := cotangentFrame b j₀ h₀) CE) he₀ Φ
  refine ⟨hav, hJc, hJs, D, iD, hD, Q, F, V, i, P₀, eV, φ₀, E, e₀, Φ, S, P, m, c, σ, ⟨hQ,
    hT, hdim.trans (congrArg _ (F.rank_eq hdim).symm), hφ₀, hπ, hflat, haff, ⟨ψL⟩, ⟨ψ⟩, φ, U,
    hφhom, hU, hφ⟩, he₀, ?_,
    hcomm, hgenus ▸ hsmV, hconnV, hσ, fun T Q' c' σ' hσ' => ?_⟩
  · intro T _ _ z p hp h
    exact hS.transportPoint_pointAlong hG he₀ hCE hCP z p hp h
  · obtain ⟨h, ⟨n', hn⟩, huniq⟩ :=
      SchemeTorsor.existsUnique_classifyingMap hCP hσ hσ' ψ hψ (huniv T) c'
    refine ⟨h, ⟨n', hn, fun n'' hn'' => ?_⟩, fun h' ⟨n'', hn'', _⟩ => huniq h' ⟨n'', hn''⟩⟩
    exact SchemeTorsor.rigidifiedMap_eq hσ' (surjective_app_snd_left x T ⊤)
      (hn''.2.trans hn.2.symm)

end LanglandsSpectral

end
