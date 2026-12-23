/-
Conjugation on the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InvolutiveCobordism.Proofs.SpinClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.CommonFlips

/-!
# Conjugation on the three-sphere

A manifold with a vertex of genus zero is the three-sphere. There the identity is the one
automorphism of a minus complex. So every automorphism of the complex of a pair of handlebodies is
the conjugation involution.

## Main results

* `FurtherProofs.FloerNaturality.eq_id_of_exists_genus_eq_zero`: automorphisms;
* `FurtherProofs.FloerNaturality.CommonDiagram.isConjugation_of_isIso`: conjugation involutions.
-/

noncomputable section

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism
  (isRationalHomologySphere nonempty_unique_spinClass)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Automorphisms of a minus complex** are trivial when some vertex has genus zero. -/
theorem eq_id_of_exists_genus_eq_zero {n₀ n : FloerVertex X .minus s} (h0 : n₀.diagram.genus = 0)
    (φ : vertexComplex n ⟶ vertexComplex n) [IsIso φ] : φ = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_isNaturalityMap n₀ n
  obtain ⟨b, hb⟩ := exists_isHomotopyInverse_of_isNaturalityMap
    (hasTorsionChernClass_of_genus_eq_zero h0) ha
  let α : vertexComplex n₀ ≅ vertexComplex n := VariableComplex.isoMk hb
  obtain ⟨⟨f, hf⟩, ef⟩ := Quotient.exists_rep (α.hom ≫ φ ≫ α.inv)
  obtain ⟨⟨g, hg⟩, eg⟩ := Quotient.exists_rep (α.hom ≫ inv φ ≫ α.inv)
  have h₁ : (α.hom ≫ φ ≫ α.inv) ≫ α.hom ≫ inv φ ≫ α.inv = 𝟙 _ := by simp
  have h₂ : (α.hom ≫ inv φ ≫ α.inv) ≫ α.hom ≫ φ ≫ α.inv = 𝟙 _ := by simp
  rw [← ef, ← eg] at h₁ h₂
  have h₃ := eq_id_of_isHomotopyInverse (m := n₀) h0 (φ := f) (ψ := g)
    ⟨hf, hg, (VariableComplex.homMk_eq_iff (C := vertexComplex n₀) (C' := vertexComplex n₀)
      (hg.comp hf) .id).1 h₁, (VariableComplex.homMk_eq_iff (C := vertexComplex n₀)
        (C' := vertexComplex n₀) (hf.comp hg) .id).1 h₂⟩
  subst h₃
  have h₄ : α.hom ≫ φ ≫ α.inv = 𝟙 _ := ef.symm
  rw [← cancel_epi α.hom, ← cancel_mono α.inv, Category.assoc, h₄]
  simp

/-- A manifold with a vertex of genus zero is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_genus_eq_zero {D : AnalyticDiagram X.orientation}
    (h0 : D.genus = 0) : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier := by
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  rw [h0] at hs
  obtain ⟨G⟩ := hs.nonempty_homeomorph_sphere
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace X.carrier := G.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := X.carrier)
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv⟩

namespace CommonDiagram

variable {f : Flavour} {F : BasedSurface} {P : BodyPair F} (E : CommonDiagram X f P)

/-- **The summands** of the complex of the pair. -/
theorem exists_summands (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (t : X.SpinClass) : ∃ π : ∀ s, (pairModel f).objAll P ⟶ vertexComplex (E.vertex s),
      (∀ s, E.hom s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → E.hom s ≫ π t = 0) ∧
        ∀ [Fintype X.SpinClass], ∑ s, π s ≫ E.hom s = 𝟙 _ := by
  obtain ⟨x, -⟩ := SpinClass.spinGenerators_nonempty E.diagram hY (E.isDiagramPair t).genus_pos t
  exact FurtherProofs.FloerNaturality.exists_summands ⟨x⟩ E.isDiagramPair

/-- The complex of the one structure is that of the pair. -/
theorem isIso_hom (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier) (s : X.SpinClass) :
    IsIso (E.hom s) := by
  obtain ⟨hs⟩ := nonempty_unique_spinClass X hX
  obtain ⟨π, h, -, h'⟩ := E.exists_summands (isRationalHomologySphere hX) s
  refine ⟨π s, h s, ?_⟩
  rw [← h', Fintype.sum_subsingleton _ s]

end CommonDiagram

/-- **Conjugation on the three-sphere**: every automorphism of the complex of the pair is the
conjugation involution. -/
theorem CommonDiagram.isConjugation_of_isIso {F : BasedSurface} {P : BodyPair F}
    (E : CommonDiagram X .minus P) {n₀ : FloerVertex X .minus s} (h0 : n₀.diagram.genus = 0)
    (κ : (pairModel .minus).objAll P ⟶ (pairModel .minus).objAll P) [IsIso κ] :
    E.IsConjugation κ := by
  intro t t' ι hι h₀
  have hX := isIntegralHomologySphere_of_genus_eq_zero h0
  obtain ⟨hs⟩ := nonempty_unique_spinClass X hX
  obtain rfl := Subsingleton.elim s t
  obtain rfl := Subsingleton.elim s t'
  have := E.isIso_hom hX s
  have h₁ := areHomotopic_id_of_isConjugationInvolution hι.1 (hasNaturalityMaps s) hι hι
  have : IsIso (VariableComplex.homMk (C := vertexComplex (E.vertex s))
      (C' := vertexComplex (E.vertex s)) ι h₀) :=
    (VariableComplex.isoMk (C := vertexComplex (E.vertex s)) (C' := vertexComplex (E.vertex s))
      ⟨h₀, h₀, h₁, h₁⟩).isIso_hom
  have h₂ := eq_id_of_exists_genus_eq_zero h0 (E.hom s ≫ κ ≫ inv (E.hom s))
  rw [eq_id_of_exists_genus_eq_zero h0 (VariableComplex.homMk _ h₀), Category.id_comp,
    ← cancel_mono (inv (E.hom s)), Category.assoc, h₂, IsIso.hom_inv_id]

end FurtherProofs.FloerNaturality

end
