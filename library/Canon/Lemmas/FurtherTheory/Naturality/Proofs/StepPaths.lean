/-
Lemmas only: the two paths of a triangle step are regular for its triple diagram.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.DualRegular
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularPaths

/-!
# Regular paths of a triangle step

Regularity of discs does not see the marked points, open set and metric, and a biholomorphism
carries regular paths to regular paths.  So the generic paths of the two diagrams of a triangle
step, the second read on the first surface as the path of the output corner, are regular paths of
their pairs for the data of the triple, in both readings.

## Main results

* `FurtherTheory.TriangleEdges.isMinusRegular_transport`: regularity is carried.
* `FurtherTheory.TriangleEdges.isRegularPath_upper`, `FurtherTheory.TriangleEdges.isRegularPath_lower`:
  the paths of the input and output corners.
-/

open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FurtherTheory.Naturality
open FloerTheory.TriangleEdges
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.TriangleEdges

section Transport

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ D'.Surface}

/-- An image by the identity is one in the other direction. -/
theorem isImageDiagram_id_symm
    (hI : IsImageDiagram (BasedDiffeomorphism.id X).toDiffeomorph D D' h) :
    IsImageDiagram (BasedDiffeomorphism.id X).toDiffeomorph D' D h.symm := by
  obtain ⟨hg, hl, hu, hι, hcl, hcu, hz⟩ := hI
  refine ⟨hg.symm, ?_, ?_, ?_, ?_, ?_, h.symm_apply_eq.2 hz.symm⟩
  · exact (image_id _).trans (hl.symm.trans (image_id _))
  · exact (image_id _).trans (hu.symm.trans (image_id _))
  · funext p
    exact ((congrFun hι (h.symm p)).symm.trans (congrArg D'.inclusion (h.apply_symm_apply p)))
  · simpa [BasedDiffeomorphism.id] using hcl.symm
  · simpa [BasedDiffeomorphism.id] using hcu.symm

variable {J : D.StructurePath} {J' : D'.StructurePath}

/-- Transports by the identity invert. -/
theorem isTransport_id_symm
    (ht : IsTransport (BasedDiffeomorphism.id X).toDiffeomorph D J D' J' h) :
    IsTransport (BasedDiffeomorphism.id X).toDiffeomorph D' J' D J h.symm := by
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable (n := D.genus + 1 - 1)
    (n' := D'.genus + 1 - 1) ht.2.1 ht.2.2.1 (by rw [ht.1.1])
  exact ⟨isImageDiagram_id_symm ht.1, ht.2.2.1, by simpa using ht.2.1,
    ht.2.2.2.symm ⟨F, hF⟩⟩

/-- **A transport of a regular path is regular.** -/
theorem isMinusRegular_transport {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ht : IsTransport (BasedDiffeomorphism.id X).toDiffeomorph D J D' J' h)
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hreg : (AnalyticBridge.pointed D hd).IsMinusRegular p J) :
    (AnalyticBridge.pointed D' hd').IsMinusRegular p J' := by
  let d := BasedDiffeomorphism.id X
  have hc := isConjugateDiagram_conjugateDiagram (carriedDiagram d D)
  have hk := isConjugateDiagram_conjugate_carried ht.1 ht.2.1
  let A := isAntiBiholomorphic_conjugateHomeomorph (carriedDiagram d D)
  have hJ₁ := intertwinesPaths_conjPath A (J := J)
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries A (n := D.genus + 1 - 1)
    (n' := (conjugateDiagram (carriedDiagram d D)).genus + 1 - 1) rfl
  have hG := exists_diffeomorph_carries_of_mdifferentiable (n := D.genus + 1 - 1)
    (n' := D'.genus + 1 - 1) ht.2.1 ht.2.2.1 (by rw [ht.1.1])
  have hJ₂ := (hJ₁.symm ⟨F, hF⟩).reverse.comp ht.2.2.2.reverse ⟨F.symm, fun w => by
    have e := (hF (F.symm w)).symm
    rwa [show F (F.symm w) = w from F.apply_symm_apply w] at e⟩ hG
  simp only [neg_neg, sub_sub_cancel] at hJ₂
  exact hk.isMinusRegular (show 0 < (conjugateDiagram (carriedDiagram d D)).genus + 1 - 1 from hd)
    hd' (isAlmostComplexPath_conjPath A hJ) hJ₂
    (hc.isMinusRegular (show 0 < (carriedDiagram d D).genus + 1 - 1 from hd) hd hJ hJ₁ hreg)

end Transport

section Pair

variable {N : ℕ} {T : MultiDiagram N} (Δ : MultiAnalyticData T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {i j : Fin N} (hij : i ≠ j)

/-- A nearly symmetric path regular for the minus complex of a pair is regular for it in both
readings. -/
theorem isRegularPath_of_isMinusRegular {P : T.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (h : (T.pair i j hij).IsMinusRegular p P) : Δ.IsRegularPath p i j hij P where
  path := hP
  regular hP' x y u hu hne := h x y _ u ⟨hP'.1, hu.1, rfl, hu.2⟩ (by
    obtain ⟨z, z', hzz⟩ := hne
    by_contra! hc
    exact hzz ((hc z).trans (hc z').symm))
  regular_reverse hP' x y u hu hne := h.dual x y _ u ⟨hP'.1, hu.1, rfl, hu.2⟩ (by
    obtain ⟨z, z', hzz⟩ := hne
    by_contra! hc
    exact hzz ((hc z).trans (hc z').symm))

end Pair

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The paths of a change of the upper circles are regular.** -/
theorem isRegularPath_upper (σ : UpperTriangleStep fl s D J D' J') (hd : 0 < D.genus + 1 - 1)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (hJ' : J' ∈ FloerAnalysis.GenericPaths D') :
    (tripleData σ.toTripleData hd).IsRegularPath 3 0 1 (by decide) J ∧
      (tripleData σ.toTripleData hd).IsRegularPath 3 0 2 (by decide) σ.output := by
  have ht := isTransport_upperOutput hd σ
  have hd' : 0 < D'.genus + 1 - 1 := by rw [ht.1.1]; exact hd
  exact ⟨isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.1
      (FloerTheory.GenericPaths.isRegular_of_mem hd hJ).2,
    isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.2
      (isMinusRegular_transport (isTransport_id_symm ht) hd' hd hJ'.1.1
        (FloerTheory.GenericPaths.isRegular_of_mem hd' hJ').2)⟩

/-- **The paths of a change of the lower circles are regular.** -/
theorem isRegularPath_lower (σ : LowerTriangleStep fl s D J D' J') (hd : 0 < D.genus + 1 - 1)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (hJ' : J' ∈ FloerAnalysis.GenericPaths D') :
    (tripleData σ.toTripleData hd).IsRegularPath 3 0 1 (by decide) J ∧
      (tripleData σ.toTripleData hd).IsRegularPath 3 2 1 (by decide) σ.output := by
  have ht := isTransport_lowerOutput hd σ
  have hd' : 0 < D'.genus + 1 - 1 := by rw [ht.1.1]; exact hd
  exact ⟨isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.1
      (FloerTheory.GenericPaths.isRegular_of_mem hd hJ).2,
    isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.2
      (isMinusRegular_transport (isTransport_id_symm ht) hd' hd hJ'.1.1
        (FloerTheory.GenericPaths.isRegular_of_mem hd' hJ').2)⟩

end FurtherTheory.TriangleEdges

end
