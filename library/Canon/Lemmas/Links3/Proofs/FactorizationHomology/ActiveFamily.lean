import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding

/-!
# Active families of rectilinear embeddings

A family of rectilinear embeddings of discs has an index map, a map of finite pointed sets. The
family is active in the sense of `Canon.RectilinearFamily.IsActive`, no disc being sent to the base
point, exactly when its index map is an active map of finite pointed sets in the official sense.

## Main results

* `Published3.Links.ActiveFamily.isActive_iff`
-/

open CategoryTheory

namespace Published3.Links.ActiveFamily

/-- **Active families.** A family of rectilinear embeddings is active exactly when its index map is
an active map of finite pointed sets. -/
theorem isActive_iff {n l : ℕ} {X Y : Canon.SegalGamma} (f : Canon.RectilinearFamily n X Y l) :
    f.IsActive ↔ FinPointed.IsActive (FinPointed.ofPartial f.map.toFun) :=
  ⟨fun h i hi => i.rec (fun _ => rfl) (fun i hi => (h i hi).elim) hi,
    fun h i hi => Option.some_ne_none i (h (some i) hi)⟩

end Published3.Links.ActiveFamily
