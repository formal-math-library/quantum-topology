import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.MappingClasses
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Full faithfulness of maps of products

The arrows of a product are the families of arrows of the factors, so a map of products with
fully faithful components is fully faithful.

See more: Lurie, *Higher topos theory*, Section 1.2.10.

## Main results

* `InfinityCat.isFullyFaithful_of_fan`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A map carries mapping spaces to mapping spaces between any names of the images. -/
theorem exists_mapSpace_push {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : f.app _ x = x') (hy : f.app _ y = y') :
    ∃ m : X.mapSpace x y ⟶ Y.mapSpace x' y',
      ∀ {A : SSet.{u}} (g : A ⟶ X.mapSpace x y),
        mapSpace.arrows (g ≫ m) = mapSpace.arrows g ≫ f := by
  subst hx hy
  exact ⟨mapSpaceMap f x y, fun g => arrows_comp_mapSpaceMap f g⟩

variable {ι : Type v} {Z Z' : ι → SSet.{u}} {c : Fan Z} {c' : Fan Z'}

/-- A map to a mapping space of a product is a family of maps to those of the factors. -/
theorem exists_mapSpace_fan (hc : IsLimit c) (x y : c.pt _⦋0⦌) :
    ∃ m : ∀ i, c.pt.mapSpace x y ⟶ (Z i).mapSpace ((c.proj i).app _ x) ((c.proj i).app _ y),
      (∀ (i : ι) {A : SSet.{u}} (g : A ⟶ c.pt.mapSpace x y),
        mapSpace.arrows (g ≫ m i) = mapSpace.arrows g ≫ c.proj i) ∧
      (∀ {A : SSet.{u}} (f : ∀ i, A ⟶ (Z i).mapSpace ((c.proj i).app _ x) ((c.proj i).app _ y)),
        ∃ g, ∀ i, g ≫ m i = f i) ∧
      ∀ {A : SSet.{u}} {g g' : A ⟶ c.pt.mapSpace x y}, (∀ i, g ≫ m i = g' ≫ m i) → g = g' := by
  choose m hm using fun i => exists_mapSpace_push (c.proj i) (x := x) (y := y) rfl rfl
  refine ⟨m, fun i A g => hm i g, fun {A} f => ?_, fun {A g g'} h => ?_⟩
  · refine ⟨mapSpace.ofArrows (Fan.IsLimit.lift hc fun i => mapSpace.arrows (f i))
      (Fan.IsLimit.hom_ext hc _ _ fun i => ?_) (Fan.IsLimit.hom_ext hc _ _ fun i => ?_),
      fun i => mapSpace.hom_ext ?_⟩
    · rw [Category.assoc, Fan.IsLimit.fac, mapSpace.lift_const_zero_comp_arrows, const_comp]
    · rw [Category.assoc, Fan.IsLimit.fac, mapSpace.lift_const_one_comp_arrows, const_comp]
    · rw [hm, mapSpace.arrows_ofArrows, Fan.IsLimit.fac]
  · exact mapSpace.hom_ext (Fan.IsLimit.hom_ext hc _ _ fun i => by rw [← hm, ← hm, h i])

/-- A product of quasicategories is a quasicategory. -/
theorem quasicategory_of_fan [∀ i, Quasicategory (Z i)] (hc : IsLimit c) : Quasicategory c.pt where
  hornFilling' _ _ σ₀ h0 hn := by
    choose σ hσ using fun i => Quasicategory.hornFilling' (σ₀ ≫ c.proj i) h0 hn
    exact ⟨Fan.IsLimit.lift hc σ, Fan.IsLimit.hom_ext hc _ _ fun i => by
      rw [Category.assoc, Fan.IsLimit.fac, hσ]⟩

/-- A map of products whose components are fully faithful is fully faithful. -/
theorem isFullyFaithful_of_fan [∀ i, Quasicategory (Z i)] [∀ i, Quasicategory (Z' i)]
    (hc : IsLimit c) (hc' : IsLimit c') {F : c.pt ⟶ c'.pt}
    {f : ∀ i, Z i ⟶ Z' i} (hF : ∀ i, F ≫ c'.proj i = c.proj i ≫ f i)
    (h : ∀ i, IsFullyFaithful (f i)) : IsFullyFaithful F := by
  have := quasicategory_of_fan hc
  have := quasicategory_of_fan hc'
  refine isFullyFaithful_iff.2 fun x y => ?_
  obtain ⟨m, hm, hlift, hext⟩ := exists_mapSpace_fan hc x y
  obtain ⟨m', hm', hlift', hext'⟩ := exists_mapSpace_fan hc' (F.app _ x) (F.app _ y)
  have hz : ∀ (i : ι) (z : c.pt _⦋0⦌),
      (f i).app _ ((c.proj i).app _ z) = (c'.proj i).app _ (F.app _ z) := fun i z =>
    (congrArg (fun φ : c.pt ⟶ Z' i => φ.app _ z) (hF i)).symm
  choose n hn using fun i => exists_mapSpace_push (f i) (x := (c.proj i).app _ x)
    (y := (c.proj i).app _ y) (hz i x) (hz i y)
  have hsq : ∀ i, mapSpaceMap F x y ≫ m' i = m i ≫ n i := fun i => mapSpace.hom_ext <| by
    rw [hm', hn, ← Category.id_comp (m i), hm, ← Category.id_comp (mapSpaceMap F x y),
      arrows_comp_mapSpaceMap, Category.assoc, Category.assoc, hF]
  have hne : ∀ i, InfinityFoundations.IsHomotopyEquivalence (n i) := fun i => by
    have key : ∀ {x' y' : (Z' i) _⦋0⦌} (hx : (f i).app _ ((c.proj i).app _ x) = x')
        (hy : (f i).app _ ((c.proj i).app _ y) = y')
        (k : (Z i).mapSpace ((c.proj i).app _ x) ((c.proj i).app _ y) ⟶ (Z' i).mapSpace x' y'),
        (∀ {A : SSet.{u}} (g : A ⟶ (Z i).mapSpace ((c.proj i).app _ x) ((c.proj i).app _ y)),
          mapSpace.arrows (g ≫ k) = mapSpace.arrows g ≫ f i) →
        InfinityFoundations.IsHomotopyEquivalence k := by
      rintro _ _ rfl rfl k hk
      have e : mapSpaceMap (f i) ((c.proj i).app _ x) ((c.proj i).app _ y) = k :=
        mapSpace.hom_ext <| by
          rw [← Category.id_comp k, hk, ← Category.id_comp (mapSpaceMap (f i) _ _),
            arrows_comp_mapSpaceMap]
      exact e ▸ isFullyFaithful_iff.1 (h i) _ _
    exact key (hz i x) (hz i y) (n i) (hn i)
  choose g h₁ h₂ using hne
  obtain ⟨G, hG⟩ := hlift fun i => m' i ≫ g i
  refine ⟨G, ⟨?_⟩, ⟨?_⟩⟩
  · let H := fun i => (h₁ i).some
    let K := (hlift fun i => (m i) ▷ Δ[1] ≫ (H i).h).choose
    have hK : ∀ i, K ≫ m i = (m i) ▷ Δ[1] ≫ (H i).h :=
      (hlift fun i => (m i) ▷ Δ[1] ≫ (H i).h).choose_spec
    exact
      { h := K
        h₀ := show ι₀ ≫ K = mapSpaceMap F x y ≫ G from hext fun i => by
          rw [Category.assoc, hK, ι₀_comp_assoc, SSet.Homotopy.h₀, Category.assoc, hG,
            reassoc_of% hsq]
        h₁ := show ι₁ ≫ K = 𝟙 _ from hext fun i => by
          rw [Category.assoc, hK, ι₁_comp_assoc, SSet.Homotopy.h₁, Category.comp_id,
            Category.id_comp]
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  · let H := fun i => (h₂ i).some
    let K := (hlift' fun i => (m' i) ▷ Δ[1] ≫ (H i).h).choose
    have hK : ∀ i, K ≫ m' i = (m' i) ▷ Δ[1] ≫ (H i).h :=
      (hlift' fun i => (m' i) ▷ Δ[1] ≫ (H i).h).choose_spec
    exact
      { h := K
        h₀ := show ι₀ ≫ K = G ≫ mapSpaceMap F x y from hext' fun i => by
          rw [Category.assoc, hK, ι₀_comp_assoc, SSet.Homotopy.h₀, Category.assoc, hsq,
            reassoc_of% hG]
        h₁ := show ι₁ ≫ K = 𝟙 _ from hext' fun i => by
          rw [Category.assoc, hK, ι₁_comp_assoc, SSet.Homotopy.h₁, Category.comp_id,
            Category.id_comp]
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }

end InfinityCat
