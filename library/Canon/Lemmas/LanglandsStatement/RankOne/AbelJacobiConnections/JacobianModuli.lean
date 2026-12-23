import Canon.Lemmas.ClassicalLanglands.Connection.ChartDerivatives
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.RigidifiedBijection
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.RigidifiedPoints

/-!
# The moduli of connections on the Jacobian classify connections on the curve

Let `J` be the Jacobian of a pointed curve `(X, x)` with dual `(D, Q)` through which the
Abel-Jacobi map `f` induces the identification of `D` with `J`. The moduli scheme `V` of line
bundles with connection on `J` carries a line bundle with connection along `X` on `X × V` whose
pullbacks give each line bundle with connection along `X` on each `X × T`, trivial along `x`,
exactly once.

## Main results

* `ClassicalLanglands.exists_connectionModuli_curve`: the bijection.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X J D : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [GrpObj J]
  [IsAbelianVariety J] [GrpObj D] [IsAbelianVariety D] (C : TwoChartCover X.hom)
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (f : X ⟶ J)
  (r : (picardDegreeFunctor x 0).RepresentableBy J) {U : RigidifiedLineBundle x J}
  (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include C hU in
/-- **Line bundles with connection on the curve are points of the moduli on the Jacobian.** -/
theorem exists_connectionModuli_curve
    (hμ : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ J),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj U.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj U.bundle.1)))
    (hf : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      Nonempty (Scheme.Modules.tensorObj
          ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj U.bundle.1)
          (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
        Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left))
    {Q : RigidifiedLineBundle η[J] D} (hQ : IsDualAbelianVariety J D Q) (hT : Q.IsTensorLaw)
    (φ : D ≅ J)
    (hφ : ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ D),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
        (Scheme.Modules.pullback (f ▷ S).left).obj
          ((Scheme.Modules.pullback (J ◁ a).left).obj Q.bundle.1)))
    {g : ℕ} (hg : topologicalKrullDim J.left = g)
    (hgX : letI := CurveBridge.isIntegral X.hom; letI := functionFieldAlgebra X.hom
      g = genus k X.left.functionField) :
    ∃ (V : Over D.left) (_ : GrpObj ((Over.map D.hom).obj V))
      (P : ConnectionLineBundle J ((Over.map D.hom).obj V))
      (φ₀ : (Scheme.Modules.pullback (J ◁ point V).left).obj Q.bundle.1 ≅ P.obj)
      (C₀ : ConnectionAlong (fst J _) (snd J _)
        ((Scheme.Modules.pullback (J ◁ point V).left).obj Q.bundle.1))
      (C₀' : ConnectionAlong (fst X _) (snd X _) (curveBundle f Q.bundle.1 (point V))),
      P.IsUniversal ∧ P.IsTensorLaw ∧ IsCommMonObj ((Over.map D.hom).obj V) ∧
        SmoothOfRelativeDimension (2 * g) ((Over.map D.hom).obj V).hom ∧
        ConnectedSpace ((Over.map D.hom).obj V).left ∧ IsMonHom (point V) ∧
        P.IsForgetfulMap Q (point V) ∧ P.HasOneFormKernel (point V) ∧
        (∀ (W : (J ⊗ (Over.map D.hom).obj V).left.Opens) (U : J.left.Opens)
          (hW : W ≤ (fst J _).left ⁻¹ᵁ U) (R : vectorFields J U) s,
          (φ₀.hom.app W).hom (C₀.act hW R s) = P.connection.act hW R ((φ₀.hom.app W).hom s)) ∧
        ∀ (T : Over (Spec (CommRingCat.of k))) (N : (X ⊗ T).left.Modules), N.IsInvertible →
          Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
            SheafOfModules.unit T.left.ringCatSheaf) →
          ∀ C' : ConnectionAlong (fst X T) (snd X T) N,
            ∃! h : T ⟶ (Over.map D.hom).obj V,
              ∃ χ : curveBundle f Q.bundle.1 (point V) ⟶
                  (Scheme.Modules.pushforward (X ◁ h).left).obj N,
                IsIso (((pullbackPushforwardAdjunction (X ◁ h).left).homEquiv _ _).symm χ) ∧
                  IsHorizontal C₀' C' (X ◁ h) (whiskerLeft_fst X h) χ := by
  have : IsCommMonObj J := IsAbelianVariety.isCommMonObj J
  have := IsAbelianVariety.smooth J
  have := IsAbelianVariety.isIntegral J
  have := IsAbelianVariety.smooth D
  have := IsAbelianVariety.isIntegral D
  have := CurveBridge.isIntegral X.hom
  obtain ⟨U₀, hU₀, ε, n, ⟨b⟩, hε⟩ := exists_cotangentChart (G := J)
  let := ε.toRingHom.toAlgebra
  have : IsScalarTower k Γ(J.left, U₀) k :=
    IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(J.left, U₀))) ⟶ J :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(J.left, U₀) j₀ = 1 := hε
  let F := cotangentFrame b j₀ h₀
  obtain ⟨V, i, P, e, φ₀, hP, hlaw, hcomm, hsm, hconn, hπ, -, -, -, -, hπQ, hker, -, hφ₀⟩ :=
    exists_connectionModuli_representableBy F hg hQ hT
  obtain ⟨C₀, hC₀φ⟩ := exists_connectionAlong_of_iso φ₀ P.connection
  have hC₀ : FrameDerivative.ofConnection (F := F) C₀ = e.homEquiv (𝟙 V) := by
    refine Eq.trans ?_ hφ₀
    refine FrameDerivative.ext (funext fun l => funext fun W => AddMonoidHom.ext fun s => ?_)
    have hinv : Function.LeftInverse (fun z => (φ₀.inv.app W).hom z) (φ₀.hom.app W).hom := fun z =>
      congrArg (fun m => (Scheme.Modules.Hom.app m W).hom z) φ₀.hom_inv_id
    exact hinv.injective ((hC₀φ ⊤ W _ (F.field l) s).trans
      (FrameDerivative.app_congrIso_op φ₀
        (FrameDerivative.ofConnection (F := F) P.connection) l W s).symm)
  obtain ⟨C₀', hC₀', -⟩ :=
    existsUnique_pullbackConnection b j₀ h₀ f (curveHom f Q.bundle.1 (point V))
      (Q.bundle.2.pullback _) C₀
  refine ⟨V, i, P, φ₀, C₀, C₀', hP, hlaw, hcomm, hsm, hconn, hπ, hπQ, hker,
    fun W U hW R s => hC₀φ U W hW R s, fun T N hN hx C' => ?_⟩
  refine existsUnique_map_of_connection b j₀ h₀ f
    (C.exists_ofFn_prod_eq x f r (C.classAt_mul_eq_of_tensorLaw r hU hμ)
      (C.classAt_div_eq_of_abelJacobi r hU hf)) Q.bundle.2 e ?_ ?_ x ?_
    (surjective_app_snd_left x T ⊤) hC₀ hC₀' hN hx C'
  · rw [hg, hgX]
  · intro z
    obtain ⟨W, -, hzW, hW⟩ := exists_connectionAlong_chart F (isUnit_iff_ne_zero.2 two_ne_zero)
      Q.bundle.2 ⟨Q.rigidification⟩ hQ.hasPicZeroFibres z
    exact ⟨W, hzW, fun j hj => hW j hj⟩
  · exact fun hN hx hd => existsUnique_point_of_rigidified r hU φ hφ hN hx hd

end ClassicalLanglands

end
