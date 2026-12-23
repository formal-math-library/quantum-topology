/-
The summands of a balanced diagram without circles.
-/
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# The summands of a diagram without circles

A balanced diagram without circles has one generator and no counted class.  So, for all data, paths
and systems, the summand of the structure of the generator is `ℤ`, and every other summand vanishes.

## Main results

* `FurtherProofs.SuturedHomology.nonempty_spincHomology_equiv_int`: the summand `ℤ`.
* `FurtherProofs.SuturedHomology.subsingleton_spincHomology`: the other summands.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FurtherProofs.SuturedHomology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- Without circles the summand of the structure of a generator is `ℤ`. -/
theorem nonempty_spincHomology_equiv_int (hD : D.size = 0) (J : T.Path) (or : T.Orientations)
    {x : D.Generator} {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s) :
    Nonempty (T.spincHomology J or s ≃+ ℤ) := by
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  have h : {y : D.Generator | D.IsGeneratorSpinc y s} = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hs
  unfold SurfaceFloerData.spincHomology
  rw [h]
  exact FarFloer.Sutured.nonempty_homology_equiv_int_of_size_eq_zero hD J or

/-- Without circles the summands of all other structures vanish. -/
theorem subsingleton_spincHomology (hD : D.size = 0) (J : T.Path) (or : T.Orientations)
    {x : D.Generator} {s s' : γ.Spinc} (hs : D.IsGeneratorSpinc x s) (hne : s' ≠ s) :
    Subsingleton (T.spincHomology J or s') := by
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  have : IsEmpty ↥{y : D.Generator | D.IsGeneratorSpinc y s'} :=
    ⟨fun y => hne ((D.existsUnique_isGeneratorSpinc x).unique (Subsingleton.elim y.1 x ▸ y.2) hs)⟩
  unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology
    CoherentOrientation.signedHomology
  exact Submodule.Quotient.instSubsingletonQuotient

end FurtherProofs.SuturedHomology

end
