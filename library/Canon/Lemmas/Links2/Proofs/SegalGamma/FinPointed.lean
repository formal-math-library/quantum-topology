import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index

/-!
# Two skeletal categories of finite pointed sets

`Canon.SegalGamma` and the official `CategoryTheory.FinPointed` are both skeletal categories of
finite pointed sets: the first records a pointed map by its values away from the base point, the
second takes the pointed maps themselves.  They are isomorphic, and the isomorphism carries the
Segal maps `⟨m⟩ ⟶ ⟨1⟩` of the one to those of the other.

## Main results

* `toFinPointed`, `ofFinPointed`: the two functors; `toFinPointed_comp_ofFinPointed` and
  `ofFinPointed_comp_toFinPointed`: they are inverse to each other.
* `toFinPointed_map_proj`: `Canon.SegalGamma.proj` goes to `CategoryTheory.FinPointed.proj`.
-/

open CategoryTheory

namespace Published2.Links.SegalGamma

/-- The pointed maps of `⟨m⟩` to `⟨n⟩` are given by their values away from the base point. -/
theorem finPointed_hom_ext {a b : FinPointed} {f g : a ⟶ b}
    (h : ∀ i, f.hom.toFun (some i) = g.hom.toFun (some i)) : f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => exact f.hom.map_point.trans g.hom.map_point.symm
    | some i => exact h i))

/-- The functor from the one category of finite pointed sets to the other. -/
def toFinPointed : Canon.SegalGamma ⥤ FinPointed where
  obj X := FinPointed.of X.card
  map f := FinPointed.ofPartial f.toFun
  map_id _ := finPointed_hom_ext fun _ => rfl
  map_comp _ _ := finPointed_hom_ext fun _ => rfl

/-- The functor in the other direction: it restricts a pointed map to the points other than the
base point. -/
def ofFinPointed : FinPointed ⥤ Canon.SegalGamma where
  obj n := ⟨n⟩
  map f := ⟨fun i => f.hom.toFun (some i)⟩
  map_id _ := rfl
  map_comp f g := Canon.SegalGamma.Hom.ext (funext fun i => by
    change g.hom.toFun (f.hom.toFun (some i)) = (f.hom.toFun (some i)).bind _
    cases f.hom.toFun (some i) with
    | none => exact g.hom.map_point
    | some j => rfl)

/-- The functors are inverse to each other. -/
theorem toFinPointed_comp_ofFinPointed : toFinPointed ⋙ ofFinPointed = 𝟭 Canon.SegalGamma :=
  rfl

/-- The functors are inverse to each other. -/
theorem ofFinPointed_comp_toFinPointed : ofFinPointed ⋙ toFinPointed = 𝟭 FinPointed :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (finPointed_hom_ext fun _ => rfl)

/-- The isomorphism of the two categories of finite pointed sets takes the Segal map that keeps the
point `β` of `⟨m⟩` alone to the official one. -/
theorem toFinPointed_map_proj (m : ℕ) (β : Fin m) :
    toFinPointed.map (Canon.SegalGamma.proj m β) = FinPointed.proj m β :=
  rfl

end Published2.Links.SegalGamma
