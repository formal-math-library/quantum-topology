/-
Lemmas only: morphisms of one isotopy class act alike on the vacua up to a scalar.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.SectionImage

/-!
# Morphisms of one isotopy class

A morphism of labelled marked surfaces is an isotopy class of diffeomorphisms with an integer.  The
integer enters the action on the vacua only by a power of a fixed scalar, so morphisms with the same
isotopy class act alike up to a scalar.

## Main result

* `LevelVacua.IsVacuaIdentification.exists_map_eq_smul`
-/

open BordismB BordismB.MarkedSurface CategoryTheory FarTopology.ConformalBlocks

noncomputable section

namespace LevelVacua

variable {D : LevelData} {V : BordismB.ModularFunctor D.Label} {e : SectionIdentification V}

/-- The image of a section under a morphism of the same isotopy class. -/
theorem IsSectionImage.of_isotopyClass_eq {X Y : Labeled D.Label} {f g : X ⟶ Y}
    (h : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass) {Φ : sectionSpace X}
    {Ψ : sectionSpace Y} (hΨ : IsSectionImage g Φ Ψ) :
    IsSectionImage f Φ (Complex.exp ((Real.pi : ℂ) * Complex.I * D.centralCharge *
      (g.toMorphism.weight - f.toMorphism.weight) / 4) • Ψ) := by
  rintro φ hφ m c c' _ hc ⟨Λ, hΛ, rfl⟩
  rw [h] at hΛ
  have h1 := (isPushforward_iff _).1 (hΨ φ (hφ.trans h) m c c' _ hc ⟨Λ, hΛ, rfl⟩)
  refine (isPushforward_iff _).2 ?_
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, h1, ← map_smul, smul_smul, frameFactor,
    frameFactor, ← Complex.exp_add]
  congr 4
  ring

/-- **Morphisms of one isotopy class** act alike up to a scalar. -/
theorem IsVacuaIdentification.exists_map_eq_smul (hV : IsVacuaIdentification V e)
    {X Y : Labeled D.Label} {f g : X ⟶ Y}
    (h : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass) :
    ∃ c : ℂ, ∀ x, V.map f x = c • V.map g x :=
  ⟨_, fun x => (e Y).injective (((existsUnique_isSectionImage f (e X x)).unique (hV.1 X Y f x)
    ((hV.1 X Y g x).of_isotopyClass_eq h)).trans (map_smul (e Y) _ _).symm)⟩

end LevelVacua
