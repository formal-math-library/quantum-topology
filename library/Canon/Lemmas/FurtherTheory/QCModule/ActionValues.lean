import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# Values of functors and actions, up to equivalence

Equivalences detect equivalent objects, naturally equivalent functors have equivalent values, and
a module category is not one from the other side: over the reverse of a monoidal
infinity-category each object would act without identifying inequivalent objects.

## Main results

* `FurtherTheory.ModuleObjects.vertexIso_of_isLeftTensored_reversedMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.ModuleObjects

open InfinityCat

variable {A B C M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- An equivalence detects equivalent objects. -/
theorem vertexIso_of_isEquivalence {U : A ⟶ B} (hU : InfinityCat.IsEquivalence U) {x y : A _⦋0⦌}
    (h : B.VertexIso (U.app _ x) (U.app _ y)) : A.VertexIso x y := by
  have := isEquivalence_hoFunctor_map hU
  exact ⟨(hoFunctor.map U).toFunctor.preimageIso h.some⟩

/-- Naturally equivalent functors have equivalent values. -/
theorem vertexIso_app [Quasicategory A] [Quasicategory B] {F G : A ⟶ B}
    (h : AreNaturallyEquivalent F G) (x : A _⦋0⦌) : B.VertexIso (F.app _ x) (G.app _ x) :=
  ⟨h.nonempty_iso_hoFunctor.some.app ((hoFunctor.obj.equiv A).symm x)⟩

/-- A functor of two variables keeps equivalences of the second variable. -/
theorem vertexIso_app_pair (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌} (h : B.VertexIso x y) :
    C.VertexIso (T.app _ (a, x)) (T.app _ (a, y)) := by
  have key : ∀ y : B _⦋0⦌, (lift (SSet.const a) (𝟙 B)).app _ y = (a, y) := fun y =>
    Prod.ext ((congrArg (fun t : ⦋0⦌ ⟶ ⦋0⦌ => A.map t.op a)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 ⦋0⦌))).trans (A.map_id_apply _ a)) rfl
  have := nonempty_hoIso_map (lift (SSet.const a) (𝟙 B) ≫ T) h
  rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply, key, key] at this

/-- **A module has one side.**  If the module category `r` over `p` were also one over the reverse
of `p`, then each object of `A` would act on the objects of the module without identifying two
inequivalent ones. -/
theorem vertexIso_of_isLeftTensored_reversedMonoidal (hM : IsCoCartesianFibration (r ≫ p))
    (h : IsLeftTensored (reversedMonoidal p) r)
    {m d : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hd : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) d)
    {z z' : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (hr : r.app _ z.1 = r.app _ z'.1)
    (hz : (tensoredUnderlying p r : SSet.{u}).VertexIso (d.app _ z) (d.app _ z')) :
    (tensoredUnderlying p r : SSet.{u}).VertexIso (m.app _ z) (m.app _ z') := by
  have := hM.1
  have := quasicategory_nDelta_one.{u}
  have hq : ∀ I, Quasicategory (fibre (r ≫ p) (NDelta.pt I) : SSet.{u}) := fun I =>
    quasicategory_fibre (r ≫ p) _
  have := hq fun _ => ⦋1⦌
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := hq fun _ => ⦋0⦌
  obtain ⟨F, hF, hE⟩ := RightTensored.segal h 1
  have hFd := hF.areNaturallyEquivalent hM (congrArg Edge.edge RightTensored.edgeOf_δ_one) hd
  obtain ⟨i⟩ := vertexIso_app hFd z
  obtain ⟨i'⟩ := vertexIso_app hFd z'
  have key : ∀ a a' : (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌, a = a' →
      ((fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⊗
        (tensoredUnderlying p r : SSet.{u})).VertexIso (a, F.app _ z) (a', F.app _ z') := by
    rintro a _ rfl
    exact vertexIso_app_pair (𝟙 _) a ⟨i ≪≫ hz.some ≪≫ i'.symm⟩
  exact nonempty_hoIso_map m (vertexIso_of_isEquivalence hE (key _ _ (Subtype.ext hr)))

end FurtherTheory.ModuleObjects
