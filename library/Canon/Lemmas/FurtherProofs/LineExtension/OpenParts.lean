/-
Open parts of a stack.
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pieces

/-!
# Open parts of a stack

A property of the objects of a stack is open if the base of each object has an open set, such that
an object over it has the property exactly when its base maps to this open set.

## Main results

* `LineExtension.exists_opensRange_eq`: the restriction of an object to an open part of its base.
* `LineExtension.exists_part`: the largest part of an object with an open property.
* `LineExtension.preimage_part`: the inverse images of the open sets of an open property.
-/

universe u w

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor CategoryTheory.Functor.IsFiberedInGroupoids

namespace LineExtension

variable {B : Scheme.{u}} {Y : Type w} [Category.{u} Y] {p : Y ⥤ Over B} [p.IsFiberedInGroupoids]

/-- The restriction of an object to an open part of its base. -/
theorem exists_opensRange_eq (y : Y) (V : (p.obj y).left.Opens) :
    ∃ (z : Y) (m : z ⟶ y) (_ : IsOpenImmersion (p.map m).left), (p.map m).left.opensRange = V := by
  let f : Over.mk (V.ι ≫ (p.obj y).hom) ⟶ p.obj y := Over.homMk V.ι
  let ε : (p.obj (restrict p y f)).left ≅ V.toScheme :=
    (Over.forget B).mapIso (eqToIso (restrict_obj p y f))
  have hk : (p.map (restrictMap p y f)).left = ε.hom ≫ V.ι :=
    congrArg CommaMorphism.left (map_restrictMap p y f)
  have hk' : IsOpenImmersion (p.map (restrictMap p y f)).left := by
    rw [hk]
    infer_instance
  refine ⟨_, restrictMap p y f, hk', TopologicalSpace.Opens.ext ?_⟩
  rw [Scheme.Hom.coe_opensRange, hk, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso, V.opensRange_ι]

variable {P : ObjectProperty Y} {U : ∀ y, (p.obj y).left.Opens}
  (hU : ∀ {z y} (f : z ⟶ y), P z ↔ (p.map f).left ⁻¹ᵁ U y = ⊤)

include hU

omit [p.IsFiberedInGroupoids] in
/-- An open property is inherited along maps. -/
theorem property_of_hom {z y : Y} (f : z ⟶ y) (hy : P y) : P z := by
  have h := (hU (𝟙 y)).1 hy
  rw [p.map_id] at h
  have h : U y = ⊤ := h
  rw [hU f, h]
  rfl

/-- The inverse images of the open sets of an open property are these open sets. -/
theorem preimage_part {z y : Y} (f : z ⟶ y) : (p.map f).left ⁻¹ᵁ U y = U z :=
  eq_of_forall_le_iff fun V ↦ by
    obtain ⟨c, m, hm, rfl⟩ := exists_opensRange_eq (p := p) z V
    have h (W : (p.obj z).left.Opens) :
        (p.map m).left.opensRange ≤ W ↔ (p.map m).left ⁻¹ᵁ W = ⊤ :=
      ⟨fun h ↦ top_unique fun q _ ↦ h ⟨q, rfl⟩, fun h ↦ by
        rintro _ ⟨q, rfl⟩
        exact h.ge trivial⟩
    rw [h, h, ← hU, hU (m ≫ f), p.map_comp]
    rfl

/-- The largest part of an object with an open property. -/
theorem exists_part (y : Y) : ∃ (a : P.FullSubcategory) (m : a.obj ⟶ y),
    IsOpenImmersion (p.map m).left ∧ Set.range (p.map m).left = U y ∧
      ∀ {z} (f : z ⟶ y), P z → ∃ g : z ⟶ a.obj, g ≫ m = f := by
  obtain ⟨a, m, hm, hr⟩ := exists_opensRange_eq (p := p) y (U y)
  have hr' : Set.range (p.map m).left = U y := congrArg SetLike.coe hr
  refine ⟨⟨a, (hU m).2 (hr ▸ Scheme.Hom.preimage_opensRange _)⟩, m, hm, hr', fun f hz ↦
    exists_lift_of_range_subset (p := p) m f ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hr'.ge (((hU f).1 hz).ge trivial)

end LineExtension
