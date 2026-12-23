/-
Preservation of orientation is a local condition on injective maps.
-/
import Canon.Lemmas.TopManifold.PreservesOnOpen

/-!
# Preservation of orientation near the points

`TopManifold.Orientation.PreservesOn` asks for an injective map.  Near the points nothing is lost:
a map preserves orientation on a set exactly when it is injective on the interior points in the
interior of the set and every such point has an open neighbourhood on which it preserves
orientation.  So "every point has a neighbourhood on which `f` preserves orientation" is the
condition for maps which fold sheets together, coverings among them, and it agrees with
`PreservesOn` for all injective maps.

## Main results

* `FurtherNotions.LocalPreservation.preservesOn_iff`: preservation is injectivity and preservation near
  the points.
-/

open AlgebraicTopology Set Topology TopManifold

universe u

namespace FurtherNotions.LocalPreservation

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {o : Orientation n M} {o' : Orientation n N} {f : M → N} {U : Set M}

/-- **Preservation of orientation is injectivity and preservation near the points.** -/
theorem preservesOn_iff [T1Space M] :
    o.PreservesOn o' f U ↔ InjOn f (interior U ∩ manifoldInterior n M) ∧
      ∀ x ∈ interior U ∩ manifoldInterior n M, ∃ V, IsOpen V ∧ x ∈ V ∧ o.PreservesOn o' f V := by
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => ?_, fun x hx =>
      ⟨interior U, isOpen_interior, hx.1, Orientation.preservesOn_interior.2 h⟩⟩
    obtain ⟨hm, -, hi, -⟩ := h
    exact congrArg (fun p => (p.1 : M)) (@hi ⟨⟨x, hx.2⟩, hx.1⟩ ⟨⟨y, hy.2⟩, hy.1⟩ (Subtype.ext hxy))
  · rintro ⟨hinj, h⟩
    choose! V hV hxV hP using h
    have hP' := fun x hx => (Orientation.preservesOn_iff_of_isOpen (hV x hx)).1 (hP x hx)
    have hm : ∀ x : ↥(manifoldInterior n M), (x : M) ∈ interior U → f x ∈ manifoldInterior n N :=
      fun x hx => (hP' x ⟨hx, x.2⟩).1 x (hxV x ⟨hx, x.2⟩)
    let W := {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U}
    let g : W → ↥(manifoldInterior n N) := fun x => ⟨f x.1, hm x.1 x.2⟩
    -- the common part of `W` and a neighbourhood
    let Q (x : W) := {y : W // (y.1 : M) ∈ V x.1}
    have hQ (x : W) : IsOpenEmbedding (Subtype.val : Q x → W) :=
      ((hV x.1 ⟨x.2, x.1.2⟩).preimage (continuous_subtype_val.comp
        continuous_subtype_val)).isOpenEmbedding_subtypeVal
    let q (x : W) : Q x := ⟨x, hxV x.1 ⟨x.2, x.1.2⟩⟩
    let j (x : W) (y : Q x) : {y : ↥(manifoldInterior n M) // (y : M) ∈ V x.1} := ⟨y.1.1, y.2⟩
    have hj (x : W) : Continuous (j x) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hji (x : W) : Function.Injective (j x) := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (·.1) hab))
    have hg : Continuous g := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨hm', hc, -, -⟩ := hP' x.1 ⟨x.2, x.1.2⟩
      exact ((hQ x).continuousAt_iff (x := q x) (g := g)).1 (hc.comp (hj x)).continuousAt
    have hgi : Function.Injective g := fun x y hxy => Subtype.ext (Subtype.ext
      (hinj ⟨x.2, x.1.2⟩ ⟨y.2, y.1.2⟩ (congrArg Subtype.val hxy)))
    refine ⟨hm, hg, hgi, fun x => ?_⟩
    obtain ⟨hm', hc, hi, hα⟩ := hP' x.1 ⟨x.2, x.1.2⟩
    obtain ⟨α, hα, hfα⟩ := hα (j x (q x))
    have hjo : IsOpenEmbedding (j x) := IsOpenEmbedding.of_comp _
      ((hV x.1 ⟨x.2, x.1.2⟩).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
      ((isOpen_interior.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp (hQ x))
    obtain ⟨β, rfl⟩ := (homologyAlong.bijective_map ℤ (j x) hjo (q x) n).2 α
    refine ⟨(homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
      (q x) n).hom β, ?_, ?_⟩
    · refine (homologyAlong.map_map ℤ (Subtype.val : Q x → W) continuous_subtype_val
        Subtype.val_injective (Subtype.val : W → _) continuous_subtype_val Subtype.val_injective
        (q x) n β).trans (Eq.trans ?_ hα)
      exact (homologyAlong.map_map ℤ (j x) hjo.continuous hjo.injective Subtype.val
        continuous_subtype_val Subtype.val_injective (q x) n β).symm
    · refine (homologyAlong.map_map ℤ (Subtype.val : Q x → W) continuous_subtype_val
        Subtype.val_injective g hg hgi (q x) n β).trans (Eq.trans ?_ hfα)
      exact (homologyAlong.map_map ℤ (j x) hjo.continuous hjo.injective _ hc hi (q x) n β).symm

end FurtherNotions.LocalPreservation
