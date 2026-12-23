import Canon.FactorizationHomology.Models.Push
import Canon.Published2.ManifoldPush.Hom

/-!
# Pushes of finite families of manifolds

The proofs on factorization homology push a finite family of manifolds along a map of pointed finite
sets, by disjoint unions, and have a canonical morphism from the family to its push.  For every
family and every map these are the official push `Published2.ManifoldPush.push` and the official
morphism `Published2.ManifoldPush.pushHom`.

## Main results

* `Published2.Links.FactorizationHomology.push_eq`: the pushes agree.
* `Published2.Links.FactorizationHomology.pushHom_eq`: the canonical morphisms agree.
-/

universe u

open FactorizationHomology

namespace Published2.Links.FactorizationHomology

variable {n l : ℕ} (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l))

/-- **The pushes agree**, for every finite family and every map of pointed finite sets. -/
theorem push_eq : MfldOp.Fam.push X α = ManifoldPush.push X α :=
  rfl

/-- **The canonical morphisms from a family to its push agree.** -/
theorem pushHom_eq : MfldOp.Fam.pushHom X α = ManifoldPush.pushHom X α := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext ?_))
  rintro (⟨i, x⟩ | x)
  · cases h : α i with
    | none => exact (MfldOp.Fam.pushMap_inl X α none h x).trans (ManifoldPush.pushMap_none h x).symm
    | some j =>
      exact (MfldOp.Fam.pushMap_inl X α (some j) h x).trans (ManifoldPush.pushMap_some h x).symm
  · rfl

end Published2.Links.FactorizationHomology
