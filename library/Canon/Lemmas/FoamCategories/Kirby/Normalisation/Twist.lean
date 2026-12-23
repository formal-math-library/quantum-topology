/-
A functor followed by one of several others, chosen object by object.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Twisted functors

A functor that is zero between objects of different labels can be followed by another functor for
each label.

## Main definitions

* `CategoryTheory.Functor.twist`: the functor with these values.

## Main results

* `CategoryTheory.Functor.twist_linear`: it is linear where the given functors are.
* `CategoryTheory.Functor.nonempty_iso_of_twist`: fully faithful functors lose nothing.
-/

namespace CategoryTheory.Functor

variable {C D ι : Type*} [Category C] [Category D] [Preadditive D] [DecidableEq ι]
  (F : ι → D ⥤ D) [∀ i, (F i).Additive] (s : C → ι) {G G' : C ⥤ D}
  (hG : ∀ {X Y : C} (f : X ⟶ Y), s X ≠ s Y → G.map f = 0)
  (hG' : ∀ {X Y : C} (f : X ⟶ Y), s X ≠ s Y → G'.map f = 0)

/-- The functor `G`, followed by `F i` on the objects with the label `i`. -/
abbrev twist : C ⥤ D where
  obj X := (F (s X)).obj (G.obj X)
  map {X Y} f := if h : s X = s Y then (F (s X)).map (G.map f) ≫ eqToHom (by rw [h]) else 0
  map_id X := by simp
  map_comp {X Y Z} f g := by
    by_cases hXY : s X = s Y
    · by_cases hYZ : s Y = s Z
      · have h := Functor.congr_hom (congrArg F hXY) (G.map g)
        simp [hXY, hYZ, h]
      · simp [hXY, hYZ]
    · by_cases hXZ : s X = s Z
      · simp [hXZ, hG f hXY]
      · simp [hXY, hXZ]

/-- A twisted functor is linear where the given functors are. -/
theorem twist_linear {k E : Type*} [Ring k] [CategoryTheory.Linear k D] [∀ i, (F i).Linear k]
    [Category E] [Preadditive E] [CategoryTheory.Linear k E] (L : E ⥤ C) [(L ⋙ G).Additive]
    [(L ⋙ G).Linear k] :
    (L ⋙ twist F s hG).Additive ∧ (L ⋙ twist F s hG).Linear k := by
  have : (L ⋙ twist F s hG).Additive := ⟨fun {X Y f g} => by
    have h : G.map (L.map (f + g)) = G.map (L.map f) + G.map (L.map g) := (L ⋙ G).map_add
    by_cases hXY : s (L.obj X) = s (L.obj Y)
    · simp [hXY, h]
    · simp [hXY]⟩
  refine ⟨this, ⟨fun {X Y} f c => ?_⟩⟩
  have h : G.map (L.map (c • f)) = c • G.map (L.map f) := (L ⋙ G).map_smul c f
  by_cases hXY : s (L.obj X) = s (L.obj Y)
  · simp [hXY, h]
  · simp [hXY]

/-- Functors with isomorphic twists by fully faithful functors are isomorphic. -/
theorem nonempty_iso_of_twist [∀ i, (F i).Full] [∀ i, (F i).Faithful]
    (e : twist F s hG ≅ twist F s hG') : Nonempty (G ≅ G') := by
  refine ⟨NatIso.ofComponents (fun X => (F (s X)).preimageIso (e.app X)) fun {X Y} f => ?_⟩
  by_cases hXY : s X = s Y
  · apply (F (s X)).map_injective
    have h := e.hom.naturality f
    simp only [dif_pos hXY, Category.assoc] at h
    have h' := Functor.congr_hom (congrArg F hXY) ((F (s Y)).preimage (e.hom.app Y))
    simp [h', reassoc_of% h]
  · simp [hG f hXY, hG' f hXY]

end CategoryTheory.Functor
