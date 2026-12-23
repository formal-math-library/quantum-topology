/-
The reduced mapping cone in the two parts of the library.
-/
import Canon.Other.Proofs.Lemmas.Topology.BasedMappingCone
import Canon.Published2.MappingCone.Maps

/-!
# Reduced mapping cones

For a map `f : X → Y` of based spaces the spaces `Canon.MappingCone` and
`Published2.MappingCone.reducedMappingCone f` are quotients of the disjoint union of `X × [0, 1]`
and `Y` by the same relation.  So they are homeomorphic, and their structure maps correspond.

## Main definitions

* `Published2.Links.MappingCone.homeomorph f`: the homeomorphism of the two cones.

## Main results

* `Published2.Links.MappingCone.coneRel_iff`: the gluing relations are the same.
* `Published2.Links.MappingCone.homeomorph_ofTarget`, `homeomorph_ofLine`: the inclusion of `Y` and
  the map from the cylinder on `X` correspond.
* `Published2.Links.MappingCone.glue_homeomorph`: the maps out of the cones correspond.
-/

open CategoryTheory unitInterval

namespace Published2.Links.MappingCone

open Published2.MappingCone

variable {X Y : PointedTopCat.{0}} (f : X ⟶ Y)

/-- The gluing relations of the two mapping cones of a map of based spaces are the same. -/
theorem coneRel_iff (u v : X.right × I ⊕ Y.right) :
    Canon.coneRel f.right.hom X.pt Y.pt u v ↔ PointedTopCat.HomotopyCofiberRel f u v := by
  constructor
  · rintro ⟨a, τ, rfl, ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
    exacts [.base a, .apex a, .basepoint τ]
  · rintro (a | a | τ)
    exacts [⟨a, 0, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨a, 1, rfl, .inr ⟨.inl rfl, rfl⟩⟩,
      ⟨X.pt, τ, rfl, .inr ⟨.inr rfl, rfl⟩⟩]

/-- The two mapping cones of a map of based spaces are homeomorphic. -/
def homeomorph : Canon.MappingCone f.right.hom X.pt Y.pt ≃ₜ (reducedMappingCone f).right where
  toFun := Quot.map id fun u v => (coneRel_iff f u v).1
  invFun := Quot.map id fun u v => (coneRel_iff f u v).2
  left_inv := by
    rintro ⟨u⟩
    rfl
  right_inv := by
    rintro ⟨u⟩
    rfl
  continuous_toFun := continuous_quot_map _ continuous_id
  continuous_invFun := continuous_quot_map _ continuous_id

/-- The inclusions of the target in the two mapping cones correspond. -/
theorem homeomorph_ofTarget (y : Y.right) :
    homeomorph f (Canon.MappingCone.ofTarget f.right.hom X.pt Y.pt y) = (inclusion f).right y :=
  rfl

/-- The maps from the cylinder on the source to the two mapping cones correspond. -/
theorem homeomorph_ofLine (p : X.right × I) :
    homeomorph f (Canon.MappingCone.ofLine f.right.hom X.pt Y.pt p) = cylinderMap f p :=
  rfl

/-! ### Maps out of the cones -/

variable {f} {Z : Type} [TopologicalSpace Z] {g : C(Y.right, Z)} {H : C(X.right × I, Z)}

/-- A map out of a based space as a based map: the base point of its target is the image of the
base point. -/
def basedMap (g : C(Y.right, Z)) : Y ⟶ PointedTopCat.of Z (g Y.pt) :=
  Under.homMk (TopCat.ofHom g) (by
    ext ⟨⟩
    rfl)

/-- A map from the cylinder as a based null-homotopy. -/
def nullHomotopy (h₀ : ∀ a, H (a, 0) = g (f.right a)) (h₁ : ∀ a, H (a, 1) = g Y.pt)
    (hb : ∀ τ, H (X.pt, τ) = g Y.pt) :
    ContinuousMap.BasedHomotopy (f ≫ basedMap g).right.hom
      (.const _ (PointedTopCat.of Z (g Y.pt)).pt) X.pt (PointedTopCat.of Z (g Y.pt)).pt where
  toContinuousMap := H.comp .prodSwap
  map_zero_left := h₀
  map_one_left := h₁
  prop' τ a ha := by
    obtain rfl := Set.mem_singleton_iff.1 ha
    exact hb τ

/-- The map that `g` and `H` give out of one mapping cone is the map that they give out of the
other. -/
theorem glue_homeomorph (h₀ : ∀ a, H (a, 0) = g (f.right a)) (h₁ : ∀ a, H (a, 1) = g Y.pt)
    (hb : ∀ τ, H (X.pt, τ) = g Y.pt) (c : Canon.MappingCone f.right.hom X.pt Y.pt) :
    (glue f (basedMap g) (nullHomotopy h₀ h₁ hb)).right (homeomorph f c) =
      Canon.MappingCone.desc g H h₀ h₁ hb c := by
  obtain ⟨u | y⟩ := c <;> rfl

end Published2.Links.MappingCone
