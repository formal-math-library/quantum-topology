import Canon.Lemmas.EulerStructure.Vect.Sections
import Canon.Published2.VectorField.Homotopic

/-!
# Homotopies of vector fields read in an ambient space

The proofs on smooth Euler structures read the vector fields of a manifold `M` in a vector space
into which `M` is immersed. Their homotopies of vector fields on a part of `M`, and those with zeros
in a given set only, are the official ones, whatever the immersion.

## Main results

* `homotopicOn_iff`: homotopies on a subset, without zeros.
* `deformation_iff`: homotopies whose zeros lie in a given subset.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.EulerStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

/-- A family of tangent vectors is continuous exactly when its image in the ambient space is. -/
private theorem continuousOn_ambient_iff (hι : EulerVect.IsImmersion E ι) {s : Set (ℝ × M)}
    {F : ℝ → M → E} :
    ContinuousOn (fun q : ℝ × M => EulerVect.ambient ι q.2 (F q.1 q.2)) s ↔
      ContinuousOn (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M)) s :=
  forall₂_congr fun _ _ => hι.continuousWithinAt_ambient_iff continuous_snd.continuousWithinAt

/-- **Homotopies on a subset.** For an immersion `ι` two vector fields are homotopic on `A` through
vector fields without zeros, read in the ambient space, exactly when they are so officially. -/
theorem homotopicOn_iff (hι : EulerVect.IsImmersion E ι) {A : Set M} {u v : M → E} :
    EulerVect.HomotopicOn ι A u v ↔ VectorField.HomotopicOn 𝓘(ℝ, E) A u v := by
  constructor
  · rintro ⟨F, hF, h0, h⟩
    exact ⟨F, (continuousOn_ambient_iff hι).1 (hF.mono (prod_mono_left (subset_univ _))),
      fun t _ => h0 t, h⟩
  · rintro ⟨F, hF, h0, h⟩
    exact EulerVect.homotopicOn_of_Icc F ((continuousOn_ambient_iff hι).2 hF) h0
      (fun x hx => (h x hx).1) fun x hx => (h x hx).2

/-- **Homotopies with zeros in a given subset.** For an immersion `ι` a vector field is deformed to
another one through vector fields that vanish only in `Z`, read in the ambient space, exactly when
the two are officially homotopic through such fields. -/
theorem deformation_iff (hι : EulerVect.IsImmersion E ι) {Z : Set M} {u v : M → E} :
    EulerVect.Deformation ι Z u v ↔ VectorField.HomotopicOutside 𝓘(ℝ, E) Z u v := by
  constructor
  · rintro ⟨F, hF, h0, h⟩
    exact ⟨F, (continuousOn_ambient_iff hι).1 hF.continuousOn,
      fun t _ x hx => by_contra fun hZ => h0 t x hZ hx, h⟩
  · rintro ⟨F, hF, h0, hu, hv⟩
    have hc := (continuousOn_ambient_iff hι).2 hF
    have h1 : EulerVect.clamp 0 = 0 ∧ EulerVect.clamp 1 = 1 := by simp [EulerVect.clamp]
    refine ⟨fun t => F (EulerVect.clamp t), ?_,
      fun t x hx h => hx (h0 _ (EulerVect.clamp_mem t) x h), (congrArg F h1.1).trans hu,
      (congrArg F h1.2).trans hv⟩
    rw [← continuousOn_univ]
    exact hc.comp ((EulerVect.continuous_clamp.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun q _ => ⟨EulerVect.clamp_mem _, mem_univ _⟩

end Published2.Links.EulerStructure
