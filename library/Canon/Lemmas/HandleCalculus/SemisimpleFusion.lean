/-
Facts about semisimple fusion algebras.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.BallMinusTwoBalls
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Lemmas.Bordism.EuclideanDomain
import Canon.Lemmas.Bordism.EulerCharGluing
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Mathlib.Algebra.DualNumber

/-!
# Semisimple fusion algebras: choices, invertible theories, nilpotents

The thickened circle and the pants times the circle over a given identification of the boundary
are unique up to equivalence, so an algebra that realises the fusion algebra decides its
semisimplicity.  All Euler characteristic theories, which are invertible, are semisimple at
`S² × S¹`; over a ring that is not semisimple, such as the dual numbers, the colouring theory with
one colour is not.

## Main results

* `HandleCalculus.FusionAlgebra.mk_eq_mk_of_isThickenedCircle`,
  `HandleCalculus.FusionAlgebra.mk_eq_mk_of_isPantsTimesCircle`: one class each.
* `HandleCalculus.FusionAlgebra.iff_isSemisimpleRing`: any algebra realising it decides.
* `HandleCalculus.FusionAlgebra.hasSemisimpleFusionAlgebra_eulerTQFT`: invertible theories.
* `HandleCalculus.FusionAlgebra.not_hasSemisimpleFusionAlgebra_colouring_dualNumber`: nilpotents.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicTopology
open BordismB (ClosedOrientedManifold TQFT IsThickenedCircle IsPantsTimesCircle eulerTQFT)
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace HandleCalculus.FusionAlgebra

/-- The ball less two balls. -/
private abbrev pants : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 1 \ (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
    Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {W W' : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
  {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
  {κ : W'.carrier → EuclideanSpace ℝ (Fin 3) × Circle} {P P' : BordismB (Y.sum Y) Y}
  {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
  {κ' : P'.carrier → EuclideanSpace ℝ (Fin 3) × Circle}

/-- All thickened circles with one identification of the boundary have one class. -/
theorem mk_eq_mk_of_isThickenedCircle (h : IsThickenedCircle W e ι)
    (h' : IsThickenedCircle W' e κ) :
    (BordismB.Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y) = BordismB.Hom.mk W' :=
  BordismB.Hom.mk_eq_mk (h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm)
    (fun x => isEmptyElim (show (ClosedOrientedManifold.empty 3).carrier from x))
    fun y => (h.2.2 y).trans (h'.2.2 y).symm)

/-- All pants times the circle with one identification of the boundary have one class. -/
theorem mk_eq_mk_of_isPantsTimesCircle (h : IsPantsTimesCircle P e ι')
    (h' : IsPantsTimesCircle P' e κ') :
    (BordismB.Hom.mk P : Y ⊗ Y ⟶ Y) = BordismB.Hom.mk P' :=
  BordismB.Hom.mk_eq_mk (h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm)
    (Sum.rec (fun y => (h.2.2.1 y).trans (h'.2.2.1 y).symm)
      fun y => (h.2.2.2.1 y).trans (h'.2.2.2.1 y).symm)
    fun y => (h.2.2.2.2 y).trans (h'.2.2.2.2 y).symm)

/-- **An algebra realising the fusion algebra decides its semisimplicity**: for one identification
`e`, the condition of `HasSemisimpleFusionAlgebra` on all bordisms over `e` holds exactly when
such an algebra is semisimple. -/
theorem iff_isSemisimpleRing {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}
    {A : Type u} [CommRing A] [Algebra k A] (ψ : Z.obj Y ≃ₗ[k] A)
    (hW : IsThickenedCircle W e ι) (hP : IsPantsTimesCircle P e ι')
    (h1 : ψ ((ε Z.toFunctor ≫ Z.map (BordismB.Hom.mk W :
      𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (hm : ∀ x y : Z.obj Y, ψ ((μ Z.toFunctor Y Y ≫
      Z.map (BordismB.Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y) :
    (∀ (V : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (η : V.carrier → EuclideanSpace ℝ (Fin 3) × Circle) (Q : BordismB (Y.sum Y) Y)
      (η' : Q.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      IsThickenedCircle V e η → IsPantsTimesCircle Q e η' →
        ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
          φ ((ε Z.toFunctor ≫ Z.map (BordismB.Hom.mk V :
            𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
          (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫
            Z.map (BordismB.Hom.mk Q : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
          IsSemisimpleRing R) ↔ IsSemisimpleRing A := by
  refine ⟨fun h => ?_, fun hA V η Q η' hV hQ => ?_⟩
  · obtain ⟨R, _, _, φ, g1, gm, hR⟩ := h W ι P ι' hW hP
    let f : R ≃ₐ[k] A := AlgEquiv.ofLinearEquiv (φ.symm.trans ψ)
      (by rw [LinearEquiv.trans_apply, ← g1, φ.symm_apply_apply]; exact h1)
      fun x y => by
        have h' := gm (φ.symm x) (φ.symm y)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at h'
        rw [LinearEquiv.trans_apply, ← h', φ.symm_apply_apply]
        exact hm _ _
    exact f.toRingEquiv.isSemisimpleRing
  · rw [mk_eq_mk_of_isThickenedCircle hV hW, mk_eq_mk_of_isPantsTimesCircle hQ hP]
    exact ⟨A, inferInstance, inferInstance, ψ, h1, hm, hA⟩

/-- A bordism embedded onto the product of a space of finite homology type with the circle has
Euler characteristic zero. -/
private theorem eulerCharacteristic_eq_zero {m : ℕ} {M N : ClosedOrientedManifold m}
    (V : BordismB M N) {η : V.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hi : Function.Injective η)
    (hc : Continuous η) {A : Set (EuclideanSpace ℝ (Fin 3))} (hr : Set.range η = A ×ˢ Set.univ)
    {n : ℕ} (hA : IsHomologyFinite A n) : eulerCharacteristic V.carrier = 0 := by
  let f : V.carrier ≃ₜ Circle × A :=
    (((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      (Homeomorph.Set.prod A Set.univ)).trans
        (((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ Circle)).trans
          (Homeomorph.prodComm A Circle))
  rw [eulerCharacteristic_eq_of_homotopyEquiv f.toHomotopyEquiv]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero hA).2

/-- The ball less two balls has homology of finite type. -/
private theorem exists_isHomologyFinite_pants : ∃ n, IsHomologyFinite pants n := by
  obtain ⟨V, η, hη, -, hr, -⟩ := BordismB.exists_spaceBallMinusTwoBalls
  obtain ⟨n, hn⟩ := BordismB.exists_isHomologyFinite V
  exact ⟨n, hn.of_homotopyEquiv (((BordismB.isEmbedding_of_isSmoothDomain hη).toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm.toHomotopyEquiv)⟩

/-- **The invertible theories.**  Every Euler characteristic theory has a semisimple fusion
algebra, the line: both bordisms and the boundary have Euler characteristic zero. -/
theorem hasSemisimpleFusionAlgebra_eulerTQFT (c ℓ : ℂ) :
    (eulerTQFT 3 c ℓ).HasSemisimpleFusionAlgebra := by
  intro Y e W ι P ι' he hW hP
  have hY : eulerCharacteristic Y.carrier = 0 := by
    rw [eulerCharacteristic_eq_of_homotopyEquiv
      (e.toHomeomorph.trans (Homeomorph.prodComm _ Circle)).toHomotopyEquiv]
    exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (Manifold.isHomologyFinite_sphere 2)).2
  have hW0 : eulerCharacteristic W.carrier = 0 := eulerCharacteristic_eq_zero W hW.1.1
    hW.1.2.1.continuous hW.2.1 (isHomologyFinite_of_convex (convex_closedBall _ _))
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_pants
  have hP0 : eulerCharacteristic P.carrier = 0 :=
    eulerCharacteristic_eq_zero P hP.1.1 hP.1.2.1.continuous hP.2.1 hn
  have hw : BordismB.eulerWeight c ℓ W = 1 := by
    simp [BordismB.eulerWeight, hW0, hY,
      show eulerCharacteristic (𝟙_ (ClosedOrientedManifold 3)).carrier = 0 from
        ClosedOrientedManifold.eulerCharacteristic_empty 3]
  have hp : BordismB.eulerWeight c ℓ P = 1 := by
    simp [BordismB.eulerWeight, hP0, hY, ClosedOrientedManifold.eulerCharacteristic_sum]
  refine ⟨ℂ, inferInstance, Algebra.id ℂ, LinearEquiv.refl ℂ ℂ, ?_, fun x y => ?_, inferInstance⟩
  · show BordismB.eulerWeight c ℓ W * 1 = (1 : ℂ)
    rw [hw, one_mul]
  · show BordismB.eulerWeight c ℓ P * ((show ℂ from x) * (show ℂ from y)) = _
    rw [hp, one_mul]
    rfl

open BordismB.Colouring in
/-- The fusion algebra of the colouring theory with one colour is the ground ring. -/
theorem isSemisimpleRing_of_colouring (k : Type u) [CommRing k]
    (h : (BordismB.colouringTQFT k Unit 3).HasSemisimpleFusionAlgebra) : IsSemisimpleRing k := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := BordismB.exists_thickenedCircle
  obtain ⟨P, ι', k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := BordismB.exists_pantsTimesCircle
  have hW : IsThickenedCircle W BordismB.SphereCircle.prod ι := ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩
  have hP : IsPantsTimesCircle P BordismB.SphereCircle.prod ι' :=
    ⟨⟨k₁, k₂, k₃, k₄⟩, k₅, k₆, k₇, k₈⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  have : ConnectedSpace BordismB.SphereCircle.manifold.carrier :=
    BordismB.SphereCircle.prod.symm.surjective.connectedSpace
    BordismB.SphereCircle.prod.symm.continuous
  have : ConnectedSpace W.carrier := BordismB.connectedSpace_of_range W h₂.continuous h₁ <| by
    rw [h₅]
    exact ((convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 zero_le_one)).prod
      isConnected_univ
  obtain ⟨R, _, _, φ, g1, -, hs⟩ := h _ BordismB.SphereCircle.prod W ι P ι'
    BordismB.SphereCircle.preserves_prod hW hP
  let g : k ≃ₗ[k] R := (LinearEquiv.funUnique Unit k k).symm.trans
    ((evalConst k Unit BordismB.SphereCircle.manifold).symm.trans φ)
  have hg : g 1 = 1 := by
    rw [← g1]
    show φ ((evalConst k Unit BordismB.SphereCircle.manifold).symm fun _ => 1) = _
    refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
    funext a
    exact (map_unit_apply_const (keepsConst_mk W) a).symm
  have hc : ⇑(algebraMap k R) = ⇑g := funext fun a => by
    rw [Algebra.algebraMap_eq_smul_one, ← hg, ← map_smul, smul_eq_mul, mul_one]
  exact (RingEquiv.ofBijective (algebraMap k R) (hc ▸ g.bijective)).symm.isSemisimpleRing

/-- **What fails, with nilpotents.**  Over the dual numbers of a field, a finite-dimensional
algebra with a nilpotent, the colouring theory with one colour has a fusion algebra which is not
semisimple. -/
theorem not_hasSemisimpleFusionAlgebra_colouring_dualNumber (k : Type u) [Field k] :
    ¬ (BordismB.colouringTQFT (DualNumber k) Unit 3).HasSemisimpleFusionAlgebra := fun h => by
  have := isSemisimpleRing_of_colouring (DualNumber k) h
  have h0 : (DualNumber.eps : DualNumber k) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  simpa using congrArg TrivSqZeroExt.snd h0

end HandleCalculus.FusionAlgebra
