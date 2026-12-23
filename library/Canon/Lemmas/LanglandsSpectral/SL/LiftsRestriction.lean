import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.LanglandsSpectral.SL.StructureArrowsClasses

/-!
# Restriction of lifts of a map with universal structure arrows

Let lifts of `z` over the base and over `j` be the morphisms out of `B` to the unit in sections
over the base and over the source of `j`.  Then restriction of lifts along `j` is restriction of
these morphisms, so it is bijective on classes as soon as restriction of sections along `j` is
bijective on these morphisms.  For an affine morphism this says that lifts do not change along a
map with fully faithful pullback of algebras.

## Main results

* `LanglandsSpectral.StructureArrows.bijective_mapπ₀_precomp`: the statement.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.sectionsAt SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K T X : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {G : K ⊗ X ⟶ D} {G' : T ⊗ X ⟶ D}
  {t : X _⦋0⦌} {P : SSet.{u}} {z : P ⟶ K} {v : K ⟶ D} {B : K ⟶ E} {j : T ⟶ K}

/-- **Lifts restrict as morphisms of sections do.**  If lifts over the base and over `j` are
classes of morphisms and restriction along `j` is bijective on these morphisms, restriction along
`j` is bijective on classes of lifts. -/
theorem bijective_mapπ₀_precomp [Quasicategory (sectionsAt p G t : SSet.{u})]
    [Quasicategory (sectionsAt p G' t : SSet.{u})] (m : P ⟶ sectionArrows p B (v ≫ s))
    (hm : m ≫ sectionArrows.proj p B (v ≫ s) = z)
    (hwK : HigherCat.IsWeakEquivalence (mapOver.postcomp (𝟙 K) m hm))
    (hwT : HigherCat.IsWeakEquivalence (mapOver.postcomp j m hm))
    {F : (sectionsAt p G t : SSet.{u}) ⟶ (sectionsAt p G' t : SSet.{u})}
    (hF : T ◁ F ≫ family p G' t = j ▷ _ ≫ family p G t)
    {x y : (sectionsAt p G t : SSet.{u}) _⦋0⦌} (hx : B = value p G t x)
    (hy : v ≫ s = value p G t y)
    (hff : Function.Bijective fun f : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G t : SSet.{u})) x ⟶
          Truncated.HomotopyCategory.mk y =>
      (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp j (Category.comp_id j) z)) := by
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_bijective_lifts (j := 𝟙 K) (x := x) (y := y) m hm hwK
    ((Category.id_comp _).trans hx) ((Category.id_comp _).trans hy)
  obtain ⟨Ψ', hΨ', hΨe'⟩ := exists_bijective_lifts (j := j) (x := F.app _ x) (y := F.app _ y) m hm
    hwT ((congrArg (j ≫ ·) hx).trans (value_app hF x).symm)
    ((congrArg (j ≫ ·) hy).trans (value_app hF y).symm)
  have key : Ψ' ∘ SSet.mapπ₀ (mapOver.precomp j (Category.comp_id j) z) =
      (fun f => (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f) ∘ Ψ := by
    funext c
    obtain ⟨g, rfl⟩ := π₀.mk_surjective c
    obtain ⟨d, hd, hdΨ⟩ := hΨe g
    obtain ⟨d', hd', hdΨ'⟩ := hΨe' ((mapOver.precomp j (Category.comp_id j) z).app _ g)
    rw [Function.comp_apply, Function.comp_apply, SSet.mapπ₀_mk, hdΨ', hdΨ]
    have hv : mapOverVertex ((mapOver.precomp j (Category.comp_id j) z).app _ g) =
        j ≫ mapOverVertex g := by
      change lift (𝟙 T) _ ≫ j ▷ _ ≫ g.1 = j ≫ lift (𝟙 K) _ ≫ g.1
      rw [← Category.assoc j, ← Category.assoc (lift (𝟙 T) _)]
      refine congrArg (· ≫ g.1) ?_
      rw [lift_whiskerRight, comp_lift, comp_const]
      exact congrArg (lift · _) ((Category.id_comp j).trans (Category.comp_id j).symm)
    have he : cylinder d' = cylinder (d.map F) := by
      rw [hd', cylinder_map hF, hd, hv, Category.assoc, sectionArrows.arrow_comp,
        ← BraidedCategory.braiding_naturality_left_assoc]
    have hdd : d'.edge = (d.map F).edge :=
      (Equiv.apply_symm_apply _ _).symm.trans (edge_eq (d.map F) he)
    rw [show d' = d.map F from Edge.ext hdd]
    rfl
  refine (Function.Bijective.of_comp_iff' hΨ' _).1 ?_
  rw [key]
  exact hff.comp hΨ

end LanglandsSpectral.StructureArrows

end
