import Canon.Lemmas.TensorCat.VecG.SubgroupModular
import Canon.Published.VecG.SupportedOn

/-!
# Graded vector spaces supported on a subgroup

`Published.VecG.supportedOn S` takes any subset `S` of a group `G`, and
`TensorCat.VecG.supportedOn H` takes a subgroup `H` of a commutative group. They agree for
subgroups, and only for them.

## Main results

* `Published.Links.SupportedOn.supportedOn_eq`: the two classes of objects agree.
* `Published.Links.SupportedOn.supportedOn_eq_iff`: they agree for subgroups only.
-/

open TensorCat

universe u v

namespace Published.Links.SupportedOn

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- **Graded vector spaces supported on a subgroup.** For a subgroup `H`, the class of objects
`TensorCat.VecG.supportedOn H` is the class `Published.VecG.supportedOn H`. -/
theorem supportedOn_eq (H : Subgroup G) :
    TensorCat.VecG.supportedOn (k := k) (ω := ω) H = Published.VecG.supportedOn (H : Set G) :=
  rfl

/-- The class `Published.VecG.supportedOn S` of a subset `S` is `TensorCat.VecG.supportedOn H` only
if `S` is the subgroup `H`. -/
theorem supportedOn_eq_iff (S : Set G) (H : Subgroup G) :
    Published.VecG.supportedOn (k := k) (ω := ω) S = TensorCat.VecG.supportedOn H ↔ S = H := by
  refine ⟨fun h => Set.ext fun g => ?_, fun h => by rw [h, supportedOn_eq]⟩
  have h1 := VecG.supportedOn_single_iff (k := k) (ω := ω) H g
  rw [← h] at h1
  exact ⟨fun hg => h1.1 fun _ => hg, fun hg => h1.2 hg PUnit.unit⟩

end Published.Links.SupportedOn
