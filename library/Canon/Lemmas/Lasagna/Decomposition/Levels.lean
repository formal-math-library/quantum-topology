/-
The homology class of a filling singles out one summand of the skein lasagna module.
-/
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree
import Canon.Lemmas.Lasagna.Decomposition.HasClass

/-!
# The level of a filling

A lasagna filling with empty boundary link represents exactly one class of the second homology.
If it is not zero in the skein lasagna module, it lies in the summand of this class and in no other.

## Main results

* `Lasagna.Filling.existsUnique_hasClass`: every filling represents exactly one class.
* `Lasagna.SkeinModule.mk_mem_classPiece`: the summand in which a filling lies.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Lasagna

universe w v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- Every filling with empty boundary link represents exactly one class. -/
theorem Filling.existsUnique_hasClass {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L) : ∃! x, F.HasClass x :=
  F.exists_hasClass.imp fun _ hx => ⟨hx, fun _ hy => hy.unique hx⟩

/-- A labelled filling that is not zero in the skein lasagna module lies in the summand of the class
that it represents, and in no other. -/
theorem SkeinModule.mk_mem_classPiece {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
    {F : LabelledFilling A o (OrientedFramedLink.empty I W)} (hF : mk F ≠ 0)
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} :
    mk F ∈ classPiece o A x ↔ F.filling.HasClass x := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨F, h, rfl⟩⟩
  obtain ⟨y, hy⟩ := F.filling.exists_hasClass
  by_contra hx
  exact hF (Submodule.disjoint_def.1 (iSupIndep_classPiece.pairwiseDisjoint
    fun e : x = y => hx (e ▸ hy)) _ h (Submodule.subset_span ⟨F, hy, rfl⟩))

end Lasagna

end
