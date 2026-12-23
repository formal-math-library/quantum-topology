import Canon.Lemmas.FiniteGauge.FieldTheory
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Amplitude
import Canon.Published2.FiniteGauge.StateTensor
import Canon.Published2.FiniteGauge.StateUnit
import Canon.Published2.FiniteGauge.TheoryFunctor

/-!
# The functor of Dijkgraaf–Witten theory

The proofs build Dijkgraaf–Witten theory as the functor `FiniteGauge.dwFunctor` from surfaces and
bordisms to vector spaces, for a cocycle given as a function of three group elements. It is the
functor `Published2.FiniteGauge.theoryFunctor` in dimension two, and its comparison maps for the
empty surface and for disjoint unions are the official ones.

## Main statements

* `Published2.Links.FiniteGauge.theoryFunctorIso`: the natural isomorphism of the two functors.
* `Published2.Links.FiniteGauge.dwUnitIso_hom_apply`,
  `Published2.Links.FiniteGauge.dwTensorIso_hom_apply`: the comparison maps.
-/

open CategoryTheory MonoidalCategory BordismB groupCohomology
open scoped TensorProduct

noncomputable section

namespace Published2.Links.FiniteGauge

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α)

/-- **The functor of the proofs is the official one**: the identifications of the state spaces are
natural in the bordism. -/
def theoryFunctorIso :
    Published2.FiniteGauge.theoryFunctor (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
      hα.isMulCocycleOf ≅ _root_.FiniteGauge.dwFunctor α hα :=
  NatIso.ofComponents (fun S => (stateEquiv hα S).toModuleIso) fun {S S'} f => by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    rw [_root_.FiniteGauge.dwFunctor_map_mk]
    refine ModuleCat.hom_ext ?_
    have h := Published2.FiniteGauge.classAmplitude_mk_eq
      ((isAmplitude_iff_eq_amplitude hα W _).2 rfl)
    refine (congrArg (fun F => (stateEquiv hα S').toLinearMap ∘ₗ F) h).trans ?_
    refine LinearMap.ext fun x => ?_
    exact (stateEquiv hα S').apply_symm_apply _

/-- The comparison of the proofs for the empty surface is the official one. -/
theorem dwUnitIso_hom_apply (z : ℂ) :
    (_root_.FiniteGauge.dwUnitIso α hα).hom z =
      stateEquiv hα (ClosedOrientedManifold.empty 2) (Published2.FiniteGauge.stateUnitEquiv
        (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf _ z) :=
  Subtype.ext (funext fun τ => funext fun y =>
    _root_.FiniteGauge.StateSpace₃.unitEquiv_apply z τ y)

/-- The comparison of the proofs for a disjoint union of surfaces is the official one. -/
theorem dwTensorIso_hom_apply {S S' : ClosedOrientedManifold 2}
    (t : _root_.FiniteGauge.StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
        hα.isMulCocycleOf S ⊗[ℂ]
      _root_.FiniteGauge.StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
        hα.isMulCocycleOf S') :
    (_root_.FiniteGauge.dwTensorIso α hα S S').hom
        (TensorProduct.map (stateEquiv hα S).toLinearMap (stateEquiv hα S').toLinearMap t) =
      stateEquiv hα (S.sum S') (Published2.FiniteGauge.stateTensorEquiv
        (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S S' t) := by
  change _root_.FiniteGauge.StateSpace₃.tensorEquiv α hα S S' _ = _
  induction t with
  | zero => simp only [map_zero]
  | add t t' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul f f' =>
    refine Subtype.ext (funext fun τ => funext fun y => ?_)
    obtain ⟨y₁, y₂, rfl⟩ := _root_.FiniteGauge.exists_eq_singularChainPush_add 2 y
    exact (_root_.FiniteGauge.StateSpace₃.tensorEquiv_tmul_apply _ _ τ y₁ y₂).trans
      (Published2.FiniteGauge.productState_apply f f' τ y₁ y₂).symm

end Published2.Links.FiniteGauge
