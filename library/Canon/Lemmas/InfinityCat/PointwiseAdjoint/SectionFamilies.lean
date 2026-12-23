import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Families of coCartesian sections over a parameter

Maps to the fibre of the coCartesian sections over a vertex of the parameters are the maps of two
variables over the base map with coCartesian edges at each vertex.

## Main results

* `InfinityCat.fibreSections.family`, with `family_comp` and `hom_ext`.
* `InfinityCat.fibreSections.exists_family_eq`: maps of two variables give maps to the fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.fibreSections

variable {A X S Z T T' : SSet.{u}} {q : X ⟶ S} {g : A ⊗ Z ⟶ S} {t : Z _⦋0⦌}

/-- The map of two variables of a map to coCartesian sections over a vertex. -/
def family (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) : A ⊗ T ⟶ X :=
  MonoidalClosed.uncurry
    ((φ ≫ (fibre (coCartesianSectionsProj q g) t).ι) ≫ (coCartesianSections q g).ι ≫ fst _ _)

/-- The map of two variables is natural in the parameter. -/
theorem family_comp (k : T' ⟶ T) (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) :
    family (k ≫ φ) = A ◁ k ≫ family φ := by
  rw [family, family, Category.assoc k, Category.assoc k, MonoidalClosed.uncurry_natural_left]

/-- The sections at a vertex are constant in the parameter. -/
theorem ι_comp_snd (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) :
    (φ ≫ (fibre (coCartesianSectionsProj q g) t).ι) ≫ (coCartesianSections q g).ι ≫ snd _ _ =
      SSet.const t := by
  rw [Category.assoc]
  exact (congrArg (φ ≫ ·) (fibre_ι_comp (coCartesianSectionsProj q g) t)).trans (comp_const _ _)

/-- The map of two variables lies over the base map at the vertex. -/
theorem family_over (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) :
    family φ ≫ q = fst A T ≫ CartesianMonoidalCategory.lift (𝟙 A) (SSet.const t) ≫ g := by
  rw [family, uncurry_coCartesianSections_comp, ι_comp_snd, ← Category.assoc (fst A T)]
  refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The map of two variables has coCartesian edges at each vertex. -/
theorem isCoCartesianEdge_family (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u}))
    (e : A _⦋1⦌) (y : T _⦋0⦌) : IsCoCartesianEdge q ((family φ).app _ (e, T.σ 0 y)) :=
  isCoCartesianEdge_uncurry_coCartesianSections _ e y

/-- Maps to the fibre are determined by their maps of two variables. -/
theorem hom_ext {φ ψ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})}
    (h : family φ = family ψ) : φ = ψ :=
  (cancel_mono (fibre (coCartesianSectionsProj q g) t).ι).1
    (coCartesianSections_hom_ext h ((ι_comp_snd φ).trans (ι_comp_snd ψ).symm))

/-- A map of two variables over the base map with coCartesian edges at each vertex is that of a
map to the fibre. -/
theorem exists_family_eq (Φ : A ⊗ T ⟶ X)
    (hΦ : Φ ≫ q = fst A T ≫ CartesianMonoidalCategory.lift (𝟙 A) (SSet.const t) ≫ g)
    (hΦe : ∀ (e : A _⦋1⦌) (y : T _⦋0⦌), IsCoCartesianEdge q (Φ.app _ (e, T.σ 0 y))) :
    ∃ φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u}), family φ = Φ := by
  obtain ⟨k, hk, hk'⟩ := exists_hom_coCartesianSections Φ (SSet.const t) (by
    rw [hΦ, ← Category.assoc]
    exact congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))) hΦe
  refine ⟨Subcomplex.lift k (range_le_fibre _ _ _ hk'), ?_⟩
  rw [family, Subcomplex.lift_ι, hk]

end InfinityCat.fibreSections
