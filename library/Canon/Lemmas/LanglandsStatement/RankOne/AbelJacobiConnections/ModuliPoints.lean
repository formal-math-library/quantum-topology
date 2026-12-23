import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionUniversal
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.LocalExistence

/-!
# Connections on the curve are points of the moduli of connections

Let `V` over `B` represent the derivatives along the frame on the pullbacks of a module `M` on
`G × B`. The connection on `X × V` pulled back from the universal one is universal: a connection
along `X` on the pullback of `M` to `X × T` at a point `y` of `B` is its pullback by exactly one
lift of `y` to `V`.

## Main results

* `ClassicalLanglands.exists_universal_curveConnection`: the connection on `X × V`.
* `ClassicalLanglands.existsUnique_point_of_connection`: its universality.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {G B X T : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsCommMonObj G] {M : (G ⊗ B).left.Modules} {y : T ⟶ B}
  {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G) (hM : M.IsInvertible) {V : Over B.left}
  (e : (connectionFunctor (cotangentFrame b j₀ h₀) hM).RepresentableBy V)

/-- The universal derivatives are those of a connection, and it pulls back to the curve. -/
theorem exists_universal_curveConnection :
    ∃ (C₀ : ConnectionAlong (fst G _) (snd G _)
        ((Scheme.Modules.pullback (G ◁ point V).left).obj M))
      (C₀' : ConnectionAlong (fst X _) (snd X _) (curveBundle f M (point V))),
      FrameDerivative.ofConnection C₀ = e.homEquiv (𝟙 V) ∧
        IsPullbackConnection b j₀ h₀ f (curveHom f M (point V)) C₀ C₀' := by
  let a₀ : FrameDerivative (cotangentFrame b j₀ h₀)
    ((Scheme.Modules.pullback (G ◁ point V).left).obj M) := e.homEquiv (𝟙 V)
  obtain ⟨C₀, hC₀, -⟩ :=
    (cotangentFrame b j₀ h₀).existsUnique_connection a₀.op a₀.isDerivativeAlong a₀.comm
  obtain ⟨C₀', hC₀', -⟩ :=
    existsUnique_pullbackConnection b j₀ h₀ f (curveHom f M (point V)) (hM.pullback _) C₀
  exact ⟨C₀, C₀', FrameDerivative.ext (funext hC₀), hC₀'⟩

variable [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left]
  [IsAbelianVariety G] [IsIntegral G.left] [Smooth G.hom] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ z : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ z i ≫ f).prod = a)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- **A connection on the curve is the pullback of the universal one at exactly one lift of the
point.** -/
theorem existsUnique_point_of_connection
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ))
    (hloc : ∀ z : B.left, ∃ W : B.left.Opens, z ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        Nonempty (ConnectionAlong (fst G U) (snd G U)
          ((Scheme.Modules.pullback (G ◁ j).left).obj M)))
    {C₀ : ConnectionAlong (fst G _) (snd G _)
      ((Scheme.Modules.pullback (G ◁ point V).left).obj M)}
    {C₀' : ConnectionAlong (fst X _) (snd X _) (curveBundle f M (point V))}
    (hC₀ : FrameDerivative.ofConnection C₀ = e.homEquiv (𝟙 V))
    (hC₀' : IsPullbackConnection b j₀ h₀ f (curveHom f M (point V)) C₀ C₀')
    (C' : ConnectionAlong (fst X T) (snd X T) (curveBundle f M y)) :
    ∃! g : T ⟶ (Over.map B.hom).obj V, ∃ hg : g ≫ point V = y,
      IsHorizontal C₀' C' (X ◁ g) (whiskerLeft_fst X g) (curveTransition f M hg) := by
  obtain ⟨Y, rfl, hY⟩ := exists_point_eq y
  rw [eqToHom_refl, Category.id_comp] at hY
  subst hY
  obtain ⟨C, hC, huniq⟩ :=
    existsUnique_connection_curveBundle b j₀ h₀ f hgen hM hdim hloc C'
  let a : FrameDerivative (cotangentFrame b j₀ h₀)
    ((Scheme.Modules.pullback (G ◁ point Y).left).obj M) := FrameDerivative.ofConnection C
  have he : ∀ g : Y ⟶ V, e.homEquiv g =
      restrictDerivatives (cotangentFrame b j₀ h₀) hM g (e.homEquiv (𝟙 V)) := fun g =>
    e.homEquiv_eq g
  refine ⟨(Over.map B.hom).map (e.homEquiv.symm a), ⟨map_comp_point _, ?_⟩, ?_⟩
  · refine isHorizontal_curveBundle hM (map_comp_point _) hC₀' hC ?_
    have h := isPullbackDerivative_restrictDerivatives (cotangentFrame b j₀ h₀) hM
      (e.homEquiv.symm a) (e.homEquiv (𝟙 V))
    rw [← he, Equiv.apply_symm_apply] at h
    rw [hC₀]
    exact h
  · rintro g ⟨hg, hhor⟩
    obtain ⟨g₀, rfl⟩ : ∃ g₀ : Y ⟶ V, (Over.map B.hom).map g₀ = g :=
      ⟨Over.homMk g.left (congrArg CommaMorphism.left hg), Over.OverMorphism.ext rfl⟩
    refine congrArg _ (e.homEquiv.eq_symm_apply.2 ?_)
    obtain ⟨D, hD⟩ := exists_isPullbackDerivative_connection (cotangentFrame b j₀ h₀) hM hg C₀
    obtain ⟨D', hD', -⟩ :=
      existsUnique_pullbackConnection b j₀ h₀ f (curveHom f M (point Y)) (hM.pullback _) D
    obtain rfl : D' = C' := eq_of_isHorizontal_baseChange _ _ (hM.pullback _)
      (isHorizontal_curveBundle hM hg hC₀' hD' hD) hhor
    obtain rfl : D = C := huniq D hD'
    rw [hC₀] at hD
    rw [he]
    exact restrictDerivatives_eq _ hM g₀ hD

end ClassicalLanglands

end
