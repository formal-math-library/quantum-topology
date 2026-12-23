import Canon.Lemmas.InfinityCat.CoherentCore
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.LeftFibrationPowers
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence

/-!
# Invertible maps of left fibrations

A morphism of a simplicial category is invertible in the coherent nerve when it has an inverse up to
edges of the mapping objects.  For left fibrations over `S` these are the maps over `S` that are
weak equivalences on all fibres.

## Main results

* `CoherentNerve.isInvertibleEdge_nerveEdge_iff_exists_inverse`
* `SSet.LFib.isInvertibleEdge_nerveEdge_iff`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory InfinityCat

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The class of the edge of an identity is an identity. -/
theorem homMk_nerveEdge_id (X : C) :
    Truncated.HomotopyCategory.homMk (nerveEdge (𝟙 X)).toTruncated = 𝟙 _ := by
  obtain h : nerveEdge (𝟙 X) = SSet.Edge.id (objVertex X) := SSet.Edge.ext (nerveEdge_id X)
  rw [h]
  exact Truncated.HomotopyCategory.homMk_id _

/-- A morphism is invertible in the coherent nerve exactly when it has an inverse up to edges of
the mapping objects. -/
theorem isInvertibleEdge_nerveEdge_iff_exists_inverse [Quasicategory (SimplicialNerve C)] {X Y : C}
    (f : X ⟶ Y) : IsInvertibleEdge (nerveEdge f) ↔ ∃ g : Y ⟶ X,
      (∃ s : (sHom X X) _⦋1⦌, (sHom X X).δ 1 s = homEquiv' X X (f ≫ g) ∧
        (sHom X X).δ 0 s = homEquiv' X X (𝟙 X)) ∧
      ∃ t : (sHom Y Y) _⦋1⦌, (sHom Y Y).δ 1 t = homEquiv' Y Y (𝟙 Y) ∧
        (sHom Y Y).δ 0 t = homEquiv' Y Y (g ≫ f) := by
  rw [isInvertibleEdge_nerveEdge_iff_isIso]
  simp only [← homMk_nerveEdge_eq_iff, FurtherNotions.homMk_nerveEdge_comp, homMk_nerveEdge_id]
  constructor
  · intro h
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := SimplicialNerve C) (x := objVertex Y)
      (y := objVertex X) (inv (Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated))
    obtain ⟨g, hg⟩ := exists_nerveEdge_eq e
    obtain rfl : nerveEdge g = e := SSet.Edge.ext hg
    exact ⟨g, by rw [he, IsIso.hom_inv_id], by rw [he, IsIso.inv_hom_id]⟩
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨_, h₁.symm, h₂⟩

end CoherentNerve

namespace SSet.LFib

variable {S : SSet.{u}}

instance kanComplex_sHom (X Y : LFib S) : KanComplex (sHom X Y) :=
  kanComplex_overSHom X.obj Y.obj Y.property

variable {X Y : LFib S}

/-- Maps of left fibrations that are homotopic over the base are homotopic on every fibre. -/
theorem homotopyClass_fibreMap_eq {f g : X ⟶ Y} (H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left)
    (hH : H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom) (h₀ : ι₀ ≫ H = f.hom.left)
    (h₁ : ι₁ ≫ H = g.hom.left) (b : S _⦋0⦌) :
    HigherCat.HomotopyClass.mk (fibreMap f b) = HigherCat.HomotopyClass.mk (fibreMap g b) := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk
    (pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc, pullback.condition])) ?_ ?_)
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀, fibreMap, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, fibreMap, pullback.lift_snd,
        Category.comp_id]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁, fibreMap, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, fibreMap, pullback.lift_snd,
        Category.comp_id]

/-- A map of left fibrations is invertible in the coherent nerve exactly when it is a weak
equivalence on every fibre. -/
theorem isInvertibleEdge_nerveEdge_iff (f : X ⟶ Y) :
    InfinityCat.IsInvertibleEdge (CoherentNerve.nerveEdge f) ↔ fibrewiseWeakEquivalences S f := by
  rw [CoherentNerve.isInvertibleEdge_nerveEdge_iff_exists_inverse]
  constructor
  · rintro ⟨g, ⟨s, hs₁, hs₀⟩, t, ht₁, ht₀⟩ b
    obtain ⟨H, hH, H₀, H₁⟩ := exists_homotopy_of_sHomEdge s hs₁ hs₀
    obtain ⟨K, hK, K₀, K₁⟩ := exists_homotopy_of_sHomEdge t ht₁ ht₀
    refine HigherCat.isWeakEquivalence_of_homotopyInverse (fibreMap f b) (fibreMap g b) ?_ ?_
    · rw [← fibreMap_comp, ← fibreMap_id]
      exact homotopyClass_fibreMap_eq H hH H₀ H₁ b
    · rw [← fibreMap_comp, ← fibreMap_id]
      exact (homotopyClass_fibreMap_eq K hK K₀ K₁ b).symm
  · intro h
    obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
      leftFibrations.exists_inverse_over X.property Y.property f.hom.left (Over.w f.hom) h
    exact ⟨ObjectProperty.homMk (Over.homMk g hg),
      exists_sHomEdge_of_mapOverHomotopy Φ hΦ hΦ₀ hΦ₁,
      exists_sHomEdge_of_mapOverHomotopy Ψ hΨ hΨ₀ hΨ₁⟩

end SSet.LFib

end
