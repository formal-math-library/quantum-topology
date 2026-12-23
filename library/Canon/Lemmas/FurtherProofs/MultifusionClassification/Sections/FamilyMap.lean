import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.EquivariantFunctor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Families of objects of a superspace

A functor from `Q` to `V` gives a map of the nerves, and a string of functors a homotopy of them. So
a map from the nerve of `V` to a space `Y` gives a map from the nerve of the category of functors to
the space of maps from the nerve of `Q` to `Y`. Here all functors and maps are equivariant.

## Main definitions

* `familyValue e`: the map to the space of strictly equivariant maps.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] {τ : IdInvolution Q}
  {θ : IdInvolution V}

/-- Equivariant functors carry the powers of one involution to those of the other. -/
theorem EquivariantFunctor.map_pow (F : EquivariantFunctor τ θ) (z : Parity.{max w v}) (q : Q) :
    F.obj.map (τ.pow z q) = θ.pow z (F.obj.obj q) := by
  unfold IdInvolution.pow
  split
  · exact F.obj.map_id q
  · exact F.property q

/-- The value of a string of functors at a string of objects. -/
abbrev stringValue {m n : SimplexCategory} (b : m ⟶ n)
    (F : ComposableArrows (EquivariantFunctor τ θ) n.len) (x : ComposableArrows Q m.len) :
    ComposableArrows V m.len :=
  Functor.prod' x (b.toOrderHom.monotone.functor ⋙ F ⋙ ObjectProperty.ι _) ⋙
    evaluationUncurried Q V

/-- The values of a string of equivariant functors are equivariant. -/
theorem stringValue_smul {m n : SimplexCategory} (b : m ⟶ n)
    (F : ComposableArrows (EquivariantFunctor τ θ) n.len)
    (z : ComposableArrows ParityCat.{max w v} m.len) (x : ComposableArrows Q m.len) :
    stringValue b F (Functor.prod' z x ⋙ τ.actFunctor) =
      Functor.prod' z (stringValue b F x) ⋙ θ.actFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change (F.obj (b.toOrderHom i)).obj.map (x.map f ≫ τ.pow (z.map f) (x.obj j)) ≫
        (F.map _).hom.app (x.obj j) =
      ((F.obj (b.toOrderHom i)).obj.map (x.map f) ≫ (F.map _).hom.app (x.obj j)) ≫
        θ.pow (z.map f) _
    rw [Functor.map_comp, EquivariantFunctor.map_pow, Category.assoc, Category.assoc,
      θ.pow_naturality]

/-- A map from the nerve of `V` gives a map from the nerve of the category of equivariant functors
to a space of strictly equivariant maps. -/
noncomputable def familyValue {Y : Superspace.{max w v}} (e : θ.superspace ⟶ Y) :
    (nerve (EquivariantFunctor τ θ) : SSet.{max w v}) ⟶
      (equivariantHom BZTwo.X τ.superspace.X Y.X).toSSet where
  app n := ↾fun F => ⟨{
      app := fun c b => ↾fun x => e.hom.app c (stringValue b.unop F x)
      naturality := fun {c d} φ b => by
        ext x
        exact NatTrans.naturality_apply e.hom φ (stringValue b.unop F x) },
    fun c b z x => (congrArg (e.hom.app c) (stringValue_smul b.unop F z x)).trans
      (congrArg (fun m => m.app c (z, stringValue b.unop F x))
        (IsModHom.smul_hom (A := BZTwo.{max w v}.X) (f := e.hom)))⟩
  naturality _ _ _ := rfl

end FurtherProofs.MultifusionClassification
