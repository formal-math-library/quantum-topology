import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Uniqueness of colimits in the nerve of a category

The colimit cocones on a diagram in the nerve of a category, indexed by an arbitrary simplicial
set, have isomorphic vertices, and every object isomorphic to the vertex of a colimit cocone is
the vertex of a colimit cocone on the same diagram.

## Main results

* `InfinityCat.IsColimitCocone.nonempty_iso_of_nerve`: two colimit cocones on one diagram have
  isomorphic vertices.
* `InfinityCat.IsColimitCocone.exists_of_iso_nerve`: an object isomorphic to the vertex of a
  colimit cocone is the vertex of a colimit cocone on the same diagram.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- Two colimit cocones on the same diagram in the nerve of a category have isomorphic
vertices: each family of legs factors uniquely through the other. -/
theorem IsColimitCocone.nonempty_iso_of_nerve {h h' : K ⊗ Δ[1] ⟶ nerve D} {a a' : D}
    (hc : IsColimitCocone h (nerveEquiv.symm a)) (hc' : IsColimitCocone h' (nerveEquiv.symm a'))
    (hp : ι₀ ≫ h' = ι₀ ≫ h) : Nonempty (a ≅ a') := by
  obtain ⟨b, α, hb, hα, hcomp⟩ := exists_legs_of_cocone h rfl _ hc.1
  obtain rfl : a = b := nerveEquiv.symm.injective hb
  obtain ⟨b', α', hb', hα', hcomp'⟩ := exists_legs_of_cocone h' hp _ hc'.1
  obtain rfl : a' = b' := nerveEquiv.symm.injective hb'
  have U := (isColimitCocone_nerve_iff_of_legs h rfl hc.1 hα).1 hc
  have U' := (isColimitCocone_nerve_iff_of_legs h' hp hc'.1 hα').1 hc'
  obtain ⟨f, hf, -⟩ := U a' α' hcomp'
  obtain ⟨g, hg, -⟩ := U' a α hcomp
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact (U a α hcomp).unique (fun k => by rw [← Category.assoc, hf, hg])
      (fun k => Category.comp_id _)
  · exact (U' a' α' hcomp').unique (fun k => by rw [← Category.assoc, hg, hf])
      (fun k => Category.comp_id _)

/-- An object isomorphic to the vertex of a colimit cocone in the nerve of a category is the
vertex of a colimit cocone on the same diagram, whose legs are the given legs followed by the
isomorphism. -/
theorem IsColimitCocone.exists_of_iso_nerve {h : K ⊗ Δ[1] ⟶ nerve D} {a a' : D}
    (hc : IsColimitCocone h (nerveEquiv.symm a)) (e : a ≅ a') :
    ∃ h' : K ⊗ Δ[1] ⟶ nerve D, ι₀ ≫ h' = ι₀ ≫ h ∧ IsColimitCocone h' (nerveEquiv.symm a') := by
  obtain ⟨b, α, hb, hα, hcomp⟩ := exists_legs_of_cocone h rfl _ hc.1
  obtain rfl : a = b := nerveEquiv.symm.injective hb
  have U := (isColimitCocone_nerve_iff_of_legs h rfl hc.1 hα).1 hc
  have hcomp' : ∀ {k k' : K _⦋0⦌} (s : Edge k k'),
      nerve.homEquiv (s.map (ι₀ ≫ h)) ≫ α k' ≫ e.hom = α k ≫ e.hom := fun s => by
    rw [← Category.assoc, hcomp s]
  obtain ⟨h', hp', hx', hl'⟩ := exists_cocone_of_legs (ι₀ ≫ h) a' (fun k => α k ≫ e.hom) hcomp'
  refine ⟨h', hp', (isColimitCocone_nerve_iff_of_legs h' hp' hx' hl').2 fun b β hβ => ?_⟩
  obtain ⟨f, hf, hf'⟩ := U b β hβ
  refine ⟨e.inv ≫ f, fun k => ?_, fun g hg => ?_⟩
  · rw [Category.assoc, e.hom_inv_id_assoc, hf]
  · rw [← hf' (e.hom ≫ g) fun k => by rw [← Category.assoc, hg], e.inv_hom_id_assoc]

end InfinityCat
