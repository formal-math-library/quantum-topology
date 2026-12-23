import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Maps from a quasicategory to the nerve of a category are inner fibrations

An inner horn of a quasicategory has a filler, and two simplices of the nerve of a category
that agree on an inner horn are equal, because the horn contains the spine of the simplex.
Hence every map from a quasicategory to the nerve of a category is an inner fibration.
-/

universe v u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Every map from a quasicategory to the nerve of a category is an inner fibration: an inner
horn of the source has a filler, and the image of the filler is the given simplex of the nerve
because the two agree on the spine, which lies in the horn. -/
theorem innerFibration_of_quasicategory_nerve {D : Type u} [Category.{v} D]
    {X : SSet.{max u v}} [Quasicategory X] (p : X ⟶ nerve D) : InnerFibration p := by
  rw [innerFibration_iff]
  intro A B ι hι
  obtain ⟨i, h0, hn⟩ := hι
  constructor
  intro σ₀ τ sq
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' σ₀ h0 hn
  refine ⟨⟨⟨σ, hσ.symm, ?_⟩⟩⟩
  apply hom_ext_of_subcomplex _ (horn.spineId i h0 hn) rfl
  rw [← Category.assoc, ← hσ, sq.w]

end InfinityCat
