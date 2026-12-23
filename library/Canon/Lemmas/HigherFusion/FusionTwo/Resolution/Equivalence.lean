import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Extension

/-!
# Extensions of equivalences

The extension of an equivalence to the standard resolutions is an equivalence.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

namespace Word

/-- An equivalence between the values of two words, as one between the words. -/
def equivalence {x y : D.Word i j} (e : Bicategory.Equivalence x.1 y.1) :
    Bicategory.Equivalence x y where
  hom := gen e.hom
  inv := gen e.inv
  unit := isoMk e.unit
  counit := isoMk e.counit
  left_triangle := Iso.ext (congrArg Iso.hom e.left_triangle :)

end Word

open Word

/-- The extension of an equivalence is an equivalence. -/
theorem isEquivalence_extend (F : D.resolution.left ⟶ D') (h : (Functor.fn F i j).IsEquivalence) :
    (Functor.fn (extend F) i j).IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := h.1 x y
    exact { faithful := ⟨fun h => ((Functor.fn F i j).map x y).map_injective h⟩
            full := ⟨fun θ => ((Functor.fn F i j).map x y).map_surjective θ⟩
            essSurj := ⟨fun p =>
              ⟨_, ⟨isoMk (((Functor.fn F i j).map x y).objObjPreimageIso p.1)⟩⟩⟩ }
  · obtain ⟨b, ⟨e⟩⟩ := h.2 c.1
    exact ⟨b, ⟨equivalence (x := map F b) (y := c) e⟩⟩

/-- Strict functors with the same composite with the functor of values are equal. -/
theorem counit_comp_injective {F G : D ⟶ D'} (h : D.counit ≫ F = D.counit ≫ G) : F = G := by
  obtain ⟨F, Φ, _, _, _, _, _⟩ := F
  obtain ⟨G, Ψ, _, _, _, _, _⟩ := G
  obtain rfl : F = G := funext fun i => funext fun j => funext fun x =>
    congrArg (fun H : D.resolution.left ⟶ D' => Functor.obj H i j (of x)) h
  obtain rfl : Φ = Ψ := funext fun i => funext fun j => LinearTwoFun.ext_map <|
    funext fun x => funext fun y => by
      have h' := congr_arg_heq
        (fun H : D.resolution.left ⟶ D' => (Functor.fn H i j).map (of x) (of y)) h
      have h'' : (Functor.fn D.counit i j).map (of x) (of y) ⋙ (Φ i j).map x y =
          (Functor.fn D.counit i j).map (of x) (of y) ⋙ (Ψ i j).map x y := eq_of_heq h'
      exact CategoryTheory.Functor.ext
        (fun p => Functor.congr_obj h'' (gen (x := of x) (y := of y) p))
        fun p q θ => Functor.congr_hom h'' (X := gen (x := of x) (y := of y) p)
          (Y := gen (x := of x) (y := of y) q) θ
  rfl

end HigherFusion.LinearGrayCat
