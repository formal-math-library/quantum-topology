import Canon.FurtherTheory.StolzTeichner.FieldTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.FreeFamily

/-!
# Partition functions

The value of a field theory at a family of closed surfaces is a map from the sections of the twist
to the functions on the parameter space.

## Main definitions

* `FurtherTheory.ModuleSheaf.IsFreeOn.coordinate`: the coordinate with respect to a free generator.
* `FurtherTheory.FieldTheory.partition Φ B`: the partition function at a closed surface `B`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

namespace ModuleSheaf

variable {S : CSManifold.{u}} {V V' W : ModuleSheaf S}

section Coordinate

variable {v : V.sections ⊤} (hv : V.IsFreeOn v) (hp : V.parity ⊤ v = v)

include hv in
theorem IsFreeOn.bijective (U : Opens S.space) :
    Function.Bijective ((smulHom V v hp).linearMap U) := by
  let := S.functionsTopology U
  exact (hv U).bijective

/-- The coordinate of the sections with respect to an even free generator. -/
def IsFreeOn.coordinate : Hom (.id S) V (functionsSheaf S) :=
  .ofLinear (fun U => (LinearEquiv.ofBijective _ (hv.bijective hp U)).symm)
    (fun U => by
      let := S.functionsTopology U
      refine (hv U).homeomorph.symm.continuous.congr fun x => (hv.bijective hp U).1 ?_
      exact ((hv U).homeomorph.apply_symm_apply x).trans
        (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hv.bijective hp U)) x).symm)
    (fun {U U'} h x => by
      let e := fun U => LinearEquiv.ofBijective _ (hv.bijective hp U)
      refine (hv.bijective hp U).1 (((e U).apply_symm_apply _).trans ?_)
      exact (congrArg (V.restrict h) ((e U').apply_symm_apply x)).symm.trans
        ((smulHom V v hp).natural h _).symm)
    fun U x => by
      let e := LinearEquiv.ofBijective _ (hv.bijective hp U)
      refine (hv.bijective hp U).1 ((e.apply_symm_apply _).trans ?_)
      exact (congrArg (V.parity U) (e.apply_symm_apply x)).symm.trans
        ((smulHom V v hp).app_parity U _).symm

theorem IsFreeOn.coordinate_smul {U : Opens S.space} (x : V.sections U) :
    (show S.functions U from (hv.coordinate hp).app U x) • V.restrict le_top v = x :=
  (LinearEquiv.ofBijective _ (hv.bijective hp U)).apply_symm_apply x

end Coordinate

end ModuleSheaf

namespace FieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {T : Twist.{u} K Z} {g : C^∞⟮I, X; K, Z⟯} (Φ : FieldTheory T I X g) {S : CSManifold.{u}}
  {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
  (h₁ : IsEmpty A₁.1.core.space)

theorem parity_unit (A : Collar.Over I X S) (h : IsEmpty A.1.core.space) :
    (Φ.obj A).parity ⊤ (Φ.unit A h) = Φ.unit A h :=
  (Φ.map_flip (Bordism.Over.flip _) rfl ⊤ _).symm.trans (Φ.map_unit _ h h)

/-- The value of a field theory at a family of closed surfaces, as a map from the sections of the
twist to the functions. -/
def partition : ModuleSheaf.Hom (.id S) ((T.pullback g).obj B) (functionsSheaf S) :=
  ((Φ.isFreeOn_unit A₁ h₁).coordinate (Φ.parity_unit A₁ h₁)).comp
    ((Φ.act B).applyRight (Φ.unit A₀ h₀) (Φ.parity_unit A₀ h₀))

theorem partition_smul {U : Opens S.space} (x : ((T.pullback g).obj B).sections U) :
    (show S.functions U from (Φ.partition B h₀ h₁).app U x) • (Φ.obj A₁).restrict le_top
      (Φ.unit A₁ h₁) = (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) :=
  (Φ.isFreeOn_unit A₁ h₁).coordinate_smul (Φ.parity_unit A₁ h₁) _

end FieldTheory

end FurtherTheory

end
