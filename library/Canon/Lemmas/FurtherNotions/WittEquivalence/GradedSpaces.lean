import Canon.Lemmas.Center.TrivialMugerCenter
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.FurtherNotions.WittEquivalence.UnitSums
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# Vector spaces among graded vector spaces

The finite-dimensional vector spaces embed in those graded by an abelian group `G`, as the spaces of
degree one.  The image is the Müger centre exactly when the pairing of degrees by the double
braiding is nondegenerate.  In the Drinfeld centre of the graded vector spaces the image is the
Müger centre whenever `G` is finite.

## Main results

* `TensorCat.VecG.essImage_trivialInclusion_eq_iff`: the image in graded vector spaces.
* `TensorCat.VecG.hasTrivialMugerCenter_drinfeldCenter`: the Müger centre of the Drinfeld centre.
* `TensorCat.VecG.exists_not_essImage`: no functor from vector spaces to the Drinfeld centre is
  essentially surjective, if `G` is not trivial.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe u v

namespace TensorCat.VecG

/-- The finite-dimensional vector spaces, in the matrix model. -/
abbrev Trivial (k : Type u) [Field k] :=
  VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The inclusion of vector spaces in graded vector spaces as those of degree one. -/
abbrev trivialInclusion : Trivial k ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ) :=
  pushforward (AbelianCocycleHom.ofSubsingleton 1 ζ).toCocycleHom

/-- Every vector space is a finite direct sum of copies of the unit. -/
theorem exists_unit_sum (X : Trivial k) : ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (Trivial k)),
    Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  exists_bicone_unit X fun _ => rfl

/-- Vector spaces are the Müger centre of graded vector spaces exactly when the pairing of degrees
by the double braiding is nondegenerate. -/
theorem essImage_trivialInclusion_eq_iff :
    (trivialInclusion ζ).essImage = mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 :=
  (essImage_eq_mugerCenter_iff exists_unit_sum _).trans hasTrivialMugerCenter_iff

/-- A line of nontrivial degree is not isomorphic to a vector space of degree one. -/
theorem not_essImage_trivialInclusion {g : G} (hg : g ≠ 1) :
    ¬ (trivialInclusion ζ).essImage (single k _ g) := fun h => by
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := (essImage_iff_unit_sum exists_unit_sum _ _).mp h
  exact hg (deg_eq_one_of_iso_bicone_unit hb i PUnit.unit)

/-- The Drinfeld centre of the graded vector spaces has trivial Müger centre. -/
theorem hasTrivialMugerCenter_drinfeldCenter [Fintype G] :
    HasTrivialMugerCenter (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  let _ : RigidCategory (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
    IsMultitensor.rigidCategory k _
  have := IsLocallyFinite.hasFiniteBiproducts k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
  exact DrinfeldCenter.hasTrivialMugerCenter_of_isSplitSemisimple
    (isSplitSemisimple_single (k := k)) 1 (Iso.refl _)

/-- A functor from vector spaces to the Drinfeld centre of the graded vector spaces does not reach
every object, if the group is not trivial. -/
theorem exists_not_essImage [Nontrivial G]
    (F : Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) [F.Monoidal]
    [F.Additive] : ∃ Y, ¬ F.essImage Y := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨(DrinfeldCenter.ofBraided _).obj (single k (mulAbelianCocycles₃.toCocycle ζ) g),
    fun hY => hg ?_⟩
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := (essImage_iff_unit_sum exists_unit_sum (F ⋙
    DrinfeldCenter.forget _) (single k (mulAbelianCocycles₃.toCocycle ζ) g)).mp
      ⟨hY.witness, ⟨(DrinfeldCenter.forget _).mapIso hY.getIso⟩⟩
  exact deg_eq_one_of_iso_bicone_unit hb i PUnit.unit

end TensorCat.VecG
