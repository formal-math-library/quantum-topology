import Canon.Lemmas.InfinityCat.LocalAlongHomotopy
import Canon.Lemmas.InfinityCat.LocalOver

/-!
# Locality along diagrams that invert the arrows from an initial object

A diagram on the nerve of a category with an initial object that inverts all arrows from it is
naturally equivalent to a constant one.  Over it left fibrations are local along the nerve of
every functor that preserves a terminal object, both shapes being contractible.

## Main results

* `InfinityCat.areNaturallyEquivalent_const_of_isInitial`: the comparison with the constant diagram.
* `InfinityCat.isLocalOver_nerveMap_of_isInitial`: locality.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {B : SSet.{max u v}}

/-- A diagram that inverts the arrows from an initial object is naturally equivalent to a constant
diagram. -/
theorem areNaturallyEquivalent_const_of_isInitial {d : D} (hd : IsInitial d) (φ : nerve D ⟶ B)
    (h : ∀ a, IsInvertibleEdge ((nerve.edgeMk (hd.to a)).map φ)) :
    AreNaturallyEquivalent (SSet.const (φ.app _ (nerveEquiv.symm d))) φ := by
  let τ : (Functor.const D).obj d ⟶ 𝟭 D :=
    { app := fun a => hd.to a, naturality := fun _ _ _ => hd.hom_ext _ _ }
  refine ⟨nerveHomotopy τ ≫ φ, ?_, ?_, fun a => ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) (ι₀_nerveHomotopy τ))).trans ?_
    exact SSet.const_comp (nerveEquiv.symm d) φ
  · rw [← Category.assoc, ι₁_nerveHomotopy]
    exact Category.id_comp φ
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    refine isInvertibleEdge_of_edge_eq ?_ (h a)
    change _ = SSet.yonedaEquiv ((lift _ _ ≫ nerveHomotopy τ) ≫ φ)
    rw [SSet.yonedaEquiv_comp, component_nerveHomotopy]
    rfl

/-- Over a constant diagram, left fibrations are local along the nerve of a functor that preserves
a terminal object. -/
theorem isLocalOver_nerveMap_const (F : C ⥤ D) {c : C} (hc : IsTerminal c)
    (hF : IsTerminal (F.obj c)) {W : Over B} (hW : leftFibrations W.hom) (b : B _⦋0⦌) :
    IsLocalOver W (nerveMap F) (SSet.const b) := by
  let τ : 𝟭 C ⟶ (Functor.const C).obj c := { app := fun a => hc.from a }
  let τ' : 𝟭 D ⟶ (Functor.const D).obj c ⋙ F :=
    { app := fun a => hF.from a, naturality := fun _ _ _ => hF.hom_ext _ _ }
  exact isLocalAlong_of_homotopyInverse hW _
    (Over.homMk (nerveMap ((Functor.const D).obj c)) (SSet.comp_const _ _))
    (nerveHomotopy τ) (ι₀_nerveHomotopy τ) (ι₁_nerveHomotopy τ) rfl
    (nerveHomotopy τ') (ι₀_nerveHomotopy τ') (ι₁_nerveHomotopy τ') rfl

/-- **Diagrams that invert the arrows from an initial object.**  Over such a diagram, left
fibrations are local along the nerve of a functor that preserves a terminal object. -/
theorem isLocalOver_nerveMap_of_isInitial [Quasicategory B] (F : C ⥤ D) {c : C} (hc : IsTerminal c)
    (hF : IsTerminal (F.obj c)) {d : D} (hd : IsInitial d) {W : Over B}
    (hW : leftFibrations W.hom) (φ : nerve D ⟶ B)
    (h : ∀ a, IsInvertibleEdge ((nerve.edgeMk (hd.to a)).map φ)) :
    IsLocalOver W (nerveMap F) φ :=
  IsLocalAlong.of_areNaturallyEquivalent _ hW (areNaturallyEquivalent_const_of_isInitial hd φ h)
    (isLocalOver_nerveMap_const F hc hF hW _)

end InfinityCat
