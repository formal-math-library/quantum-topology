/-
Subgroups that are their own centralisers, and those that meet no fibre class.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Flats and bare tori

A flat of a group is a subgroup that is its own centraliser and not cyclic.  In the group of a
closed three-manifold the flats are the groups of tori.  A bare torus is a flat that meets no fibre
class: it lies between two pieces that are not Seifert manifolds.

## Main definitions

* `UniversalPairing.IsFlat`: the flats.
* `UniversalPairing.IsBareTorus`: the bare tori.

## Main results

* `UniversalPairing.IsFlat.map`, `UniversalPairing.IsBareTorus.map`: isomorphisms keep them.
-/

namespace UniversalPairing

variable {G H : Type*} [Group G] [Group H]

/-- **A flat**: a subgroup that is its own centraliser and not cyclic. -/
structure IsFlat (T : Subgroup G) : Prop where
  /-- The subgroup is its own centraliser. -/
  centralizer_eq : Subgroup.centralizer (T : Set G) = T
  /-- The subgroup is not cyclic. -/
  not_isCyclic : ¬ IsCyclic T

/-- **A bare torus**: a flat that meets no fibre class. -/
structure IsBareTorus (T : Subgroup G) : Prop extends IsFlat T where
  /-- No fibre class meets the subgroup. -/
  not_meets : ∀ c : PowerClass G, IsFibreClass c → ¬ c.Meets T

/-- Isomorphisms keep flats. -/
theorem IsFlat.map {T : Subgroup G} (hT : IsFlat T) (e : G ≃* H) :
    IsFlat (T.map e.toMonoidHom) where
  centralizer_eq := by
    ext h
    obtain ⟨g, rfl⟩ := e.surjective h
    have key : e g ∈ T.map e.toMonoidHom ↔ g ∈ T := Subgroup.mem_map_iff_mem e.injective
    rw [key, Subgroup.mem_centralizer_iff]
    refine ⟨fun h => hT.centralizer_eq.le fun t ht => e.injective ?_, ?_⟩
    · rw [map_mul, map_mul]
      exact h (e t) ⟨t, ht, rfl⟩
    · rintro h _ ⟨t, ht, rfl⟩
      exact (map_mul e t g).symm.trans
        ((congrArg e (hT.centralizer_eq.ge h t ht)).trans (map_mul e g t))
  not_isCyclic h := hT.not_isCyclic
    (isCyclic_of_surjective (T.equivMapOfInjective e.toMonoidHom e.injective).symm
      (MulEquiv.surjective _))

/-- A class meets a subgroup when its image meets that of the subgroup. -/
theorem PowerClass.Meets.map {c : PowerClass G} {T : Subgroup G} (h : c.Meets T) (f : G →* H) :
    (c.map f).Meets (T.map f) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨f t, ⟨t, ht, rfl⟩, rfl⟩

/-- Isomorphisms keep bare tori. -/
theorem IsBareTorus.map {T : Subgroup G} (hT : IsBareTorus T) (e : G ≃* H) :
    IsBareTorus (T.map e.toMonoidHom) where
  toIsFlat := hT.toIsFlat.map e
  not_meets c hc := by
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact hT.not_meets (.mk t) ((isFibreClass_map_equiv_iff e).1 hc) ⟨t, ht, rfl⟩

/-- The fibre classes are the classes whose images are fibre classes. -/
theorem preimage_isFibreClass (e : G ≃* H) :
    PowerClass.map e.toMonoidHom ⁻¹' {c | IsFibreClass c} = {c | IsFibreClass c} :=
  Set.ext fun _ => isFibreClass_map_equiv_iff e

end UniversalPairing
