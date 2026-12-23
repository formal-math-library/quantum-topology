import Canon.FurtherTheory.StolzTeichner.FieldTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTwist

/-!
# Values of field theories at closed surfaces

A field theory twisted by the constant twist gives a function on the parameter space to each family
of closed surfaces with a map to the target.

## Main definitions

* `FurtherTheory.FieldTheory.IsClosedValue`: the value of a field theory at closed surfaces.

## Main results

* `FurtherTheory.FieldTheory.IsClosedValue.map`: values are natural in the parameter space.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {S' S : CSManifold.{u}}

namespace FieldTheory

variable {g : C^∞⟮I, X; K, Z⟯}

/-- The function `r` is the value of a field theory at a family of closed surfaces. -/
def IsClosedValue (Φ : FieldTheory (constantTwist.{u} K Z) I X g) (M : EuclideanFamily S)
    (hM : IsProperMap M.proj) (u : M.total.SmoothMap I X) (r : S.functions ⊤) : Prop :=
  (Φ.act (closedOver M hM u)).app ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance) = r • Φ.unit (emptyOver I X S) inferInstance

variable {Φ Ψ : FieldTheory (constantTwist.{u} K Z) I X g} {M : EuclideanFamily S}
  {hM : IsProperMap M.proj} {u : M.total.SmoothMap I X} {r : S.functions ⊤}

variable (Φ M hM u) in
theorem existsUnique_closedValue : ∃! r, Φ.IsClosedValue M hM u r := by
  let := S.functionsTopology ⊤
  have e := Φ.isFreeOn_unit (emptyOver I X S) inferInstance ⊤
  rw [(Φ.obj _).restrict_refl] at e
  obtain ⟨r, hr⟩ := e.surjective ((Φ.act (closedOver M hM u)).app ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance))
  exact ⟨r, hr.symm, fun r' hr' => e.injective (hr'.symm.trans hr.symm)⟩

/-- Isomorphic field theories have the same values. -/
theorem IsClosedValue.iso (h : Φ.IsClosedValue M hM u r) (e : Φ.Iso Ψ) :
    Ψ.IsClosedValue M hM u r := by
  have k := e.hom_act (closedOver M hM u) ⊤ (1 : S.functions ⊤)
    (Φ.unit (emptyOver I X S) inferInstance)
  rw [h, e.hom_unit] at k
  exact k.symm.trans (((e.hom _).app_smul ⊤ r _).trans (congrArg (r • ·) (e.hom_unit _ _)))

/-- Values are natural in the parameter space. -/
theorem IsClosedValue.map (h : Φ.IsClosedValue M hM u r) {f : Hom S' S} {M' : EuclideanFamily S'}
    {hM' : IsProperMap M'.proj} {u' : M'.total.SmoothMap I X} (φ : EuclideanFamily.Isometry f M' M)
    (hφ : ∀ s, BijOn φ.map (M'.proj ⁻¹' {s}) (M.proj ⁻¹' {f s})) (hu : u.comp φ.map = u') :
    Φ.IsClosedValue M' hM' u' (f.onGlobal r) := by
  let χ := closedOverMap (hM' := hM') (hM := hM) φ hφ hu
  have k := Φ.map_act χ χ.source χ.target rfl rfl ⊤ (1 : S.functions ⊤) (Φ.unit _ inferInstance)
  rw [h, Φ.map_unit χ.source inferInstance inferInstance, (Φ.map χ.target).app_smul,
    Φ.map_unit χ.target inferInstance inferInstance] at k
  refine (congrArg (fun a => (Φ.act (closedOver M' hM' u')).app ⊤ a _)
    (map_one (f.pullback ⊤).toAlgHom).symm).trans (k.symm.trans ?_)
  exact congrArg (fun a : S'.functions ⊤ => a • Φ.unit (emptyOver I X S') inferInstance)
    (S'.restrict_refl ⊤ _).symm

end FieldTheory

end FurtherTheory

end
