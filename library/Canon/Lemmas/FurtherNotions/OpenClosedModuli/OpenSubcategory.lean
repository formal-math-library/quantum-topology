/-
The chains on the moduli spaces of surfaces without closed boundaries form a full subcategory.
-/
import Canon.FurtherNotions.OpenClosedModuli.OpenInclusion

/-!
# Surfaces without closed boundaries as a full subcategory

## Main results

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.exists_equivalence_comp_ι_eq_openInclusion`: the
  inclusion `O^d_Λ → OC^d_Λ` is that of the full subcategory of the objects without circles.
-/

universe u

open CategoryTheory StatementNotions.OpenModuli

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- **The inclusion `O^d_Λ → OC^d_Λ` is that of the full subcategory** of the objects without closed
boundaries: it is an equivalence onto this subcategory, bijective on objects, followed by the
inclusion of the subcategory. -/
theorem exists_equivalence_comp_ι_eq_openInclusion :
    ∃ e : ModuliChains K d L ≌
        ObjectProperty.FullSubcategory
          fun X : OpenClosedChains K d L => X.boundary.numClosed = 0,
      Function.Bijective e.functor.obj ∧
        e.functor ⋙ ObjectProperty.ι _ = (openInclusion K d L).toFunctor := by
  have h (X : ModuliChains K d L) : ((openInclusion K d L).toFunctor.obj X).boundary.numClosed = 0 :=
    X.boundary.2
  have : (openInclusion K d L).toFunctor.Faithful := ⟨fun h => chain.symm.injective h⟩
  have : (openInclusion K d L).toFunctor.Full := ⟨fun g => ⟨openChain.symm (chain g), rfl⟩⟩
  let F := ObjectProperty.lift (fun X : OpenClosedChains K d L => X.boundary.numClosed = 0) _ h
  have hobj : Function.Bijective F.obj := by
    refine ⟨fun X Y h => ?_, fun X => ⟨⟨⟨X.obj.boundary, X.property⟩⟩, rfl⟩⟩
    obtain ⟨⟨α, hα⟩⟩ := X
    obtain ⟨⟨β, hβ⟩⟩ := Y
    obtain rfl : α = β := congrArg (fun Z => Z.obj.boundary) h
    rfl
  have : F.EssSurj := ⟨fun X => (hobj.2 X).elim fun Y h => ⟨Y, ⟨eqToIso h⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence, hobj, rfl⟩

end FurtherNotions.OpenClosedModuli.OpenClosedChains
