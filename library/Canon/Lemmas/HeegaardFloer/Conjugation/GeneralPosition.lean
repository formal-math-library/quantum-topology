/-
General position of the point of a stabilisation under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.Conjugation.StabilisationDatum

/-!
# General position and conjugation

The disks of index one of the conjugate diagram are the reflected disks of the diagram, and a
transverse crossing of the divisor of a point gives one of the divisor of the same point on the
conjugate surface.  So the point of a connected sum in general position for a class of vector
fields is in general position for the conjugate class in the conjugate datum.

## Main results

* `HeegaardFloer.Conjugation.isConjugateCurves_conjugateDiagram`: the circles of the two diagrams.
* `FloerAnalysis.StabilisationDatum.IsGeneralPosition.conjugate`: general position transfers.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.Conjugation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The circles of the conjugate diagram are the images of those of the diagram, exchanged. -/
theorem isConjugateCurves_conjugateDiagram :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ D.lower) (range ∘ D.upper)
      (range ∘ (conjugateDiagram D).lower) (range ∘ (conjugateDiagram D).upper) := by
  obtain ⟨hac, hbc, had, hbd⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨1, fun k => range_comp (toConj D.Surface) (D.upper k)⟩,
    ⟨1, fun k => range_comp (toConj D.Surface) (D.lower k)⟩, hac, hbc, had, hbd⟩

end HeegaardFloer.Conjugation

namespace FloerAnalysis.StabilisationDatum

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {K : StabilisationDatum D J} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **General position passes to the conjugate datum**, for the conjugate class. -/
theorem IsGeneralPosition.conjugate (hK : K.IsGeneralPosition s)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s) :
    K.conjugate.IsGeneralPosition s' := by
  obtain ⟨e, he⟩ := (isConjugateDiagram_conjugateDiagram D).exists_matching hs hs'
  set H := isConjugateCurves_conjugateDiagram D
  intro x' y'
  obtain ⟨x, rfl⟩ := e.surjective x'
  obtain ⟨y, rfl⟩ := e.surjective y'
  have hx := (carries_iff_eq (conjugateHomeomorph D) x.1.1 (e x).1.1).1 ((he x _).2 rfl)
  have hy := (carries_iff_eq (conjugateHomeomorph D) y.1.1 (e y).1.1).1 ((he y _).2 rfl)
  suffices key : ∀ (a b : (conjugateDiagram D).SymProduct)
      (_ : symHomeomorph (conjugateHomeomorph D) _ x.1.1 = a)
      (_ : symHomeomorph (conjugateHomeomorph D) _ y.1.1 = b)
      (ψ : WhitneyClass (torus (range ∘ (conjugateDiagram D).lower))
        (torus (range ∘ (conjugateDiagram D).upper)) a b),
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (conjugateDiagram D).lower)
        (range ∘ (conjugateDiagram D).upper) ψ μ ↔ μ = 1) →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin ((conjugateDiagram D).genus + 1 - 1) → ℂ)
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
        (torus (range ∘ (conjugateDiagram D).lower)) (torus (range ∘ (conjugateDiagram D).upper))
        a b ψ,
      ∀ ζ ∈ closedBall (0 : ℂ) 1,
        (∃ p, SymmetricProductSpace.mk p = diskExtension v ζ ∧
          ∃ k, p k = K.conjugate.chart.symm 0) →
          ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (K.conjugate.chart.symm 0) v ζ ε
    from fun ψ => key _ _ hx hy ψ
  rintro a b rfl rfl ψ hμ v' ⟨hJ', hv', hq, hhol⟩ ζ hζ ⟨p', hp', k, hk⟩
  obtain ⟨ψ, rfl⟩ := (H.classEquiv x.1.1 y.1.1).surjective ψ
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J := by
    have h1 := isAlmostComplexPath_conjPath
      (isAntiBiholomorphic_conjugateHomeomorph D).symm hJ'
    exact (congrArg (IsAlmostComplexPath _)
      (conjPath_symm_conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)).mp h1
  have hint : IntertwinesConjugate (symDiffeomorph H.anti (D.genus + 1 - 1)) J
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) := fun r _ q w => by
    have h1 := conjPath_symDeriv (isAntiBiholomorphic_conjugateHomeomorph D) J (1 - r) q w
    rw [sub_sub_cancel] at h1
    exact (neg_neg _).symm.trans (congrArg Neg.neg h1).symm
  -- the disk of the diagram
  set v := conjDisk (symMap (conjugateHomeomorph D).symm (D.genus + 1 - 1)) v' with hv
  have hvv : conjDisk (symMap (conjugateHomeomorph D) (D.genus + 1 - 1)) v = v' :=
    conjDisk_conjDisk (symHomeomorph (conjugateHomeomorph D) _).symm v'
  have hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1 v :=
    isWhitneyDisk_conjDisk _ (mapsTo_symm _ H.image_lower) (mapsTo_symm _ H.image_upper)
      ((symHomeomorph (conjugateHomeomorph D) _).symm_apply_apply _)
      ((symHomeomorph (conjugateHomeomorph D) _).symm_apply_apply _) hv'
  have hmem : v ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 ψ :=
    ⟨hJ, hw, (congrArg (H.classEquiv _ _).symm hq).trans
        ((H.classEquiv x.1.1 y.1.1).symm_apply_apply ψ),
      (isHolomorphicDisk_conjDisk_iff hint).1 (hvv.symm ▸ hhol)⟩
  have hζ' : -starRingEnd ℂ ζ ∈ closedBall (0 : ℂ) 1 := by simpa using hζ
  have hσ : K.conjugate.chart.symm 0 = conjugateHomeomorph D (K.chart.symm 0) :=
    congrArg (fun z => toConj D.Surface (K.chart.symm z)) (map_zero (starRingEnd ℂ))
  obtain ⟨n, hn⟩ := hK x y ψ
    (fun μ => (hasClassMaslovIndex_classEquiv_iff H ψ μ).symm.trans (hμ μ)) v hmem _ hζ'
    ⟨(conjugateHomeomorph D).symm ∘ p', by
      refine Eq.trans ?_ (diskExtension_conjDisk _ _ _).symm
      refine ((symHomeomorph_mk (conjugateHomeomorph D).symm p').symm.trans
        (congrArg (symHomeomorph (conjugateHomeomorph D).symm _) hp')).trans
        (congrArg (fun z => symHomeomorph (conjugateHomeomorph D).symm _ (diskExtension v' z))
          (show ζ = -starRingEnd ℂ (-starRingEnd ℂ ζ) by simp)), k,
      (conjugateHomeomorph D).symm_apply_eq.2 (hk.trans hσ)⟩
  refine ⟨n, ?_⟩
  have h1 := isTransverseCrossing_conjDisk H.anti hn
  rw [hvv, map_neg, Complex.conj_conj, neg_neg] at h1
  exact hσ ▸ h1

end FloerAnalysis.StabilisationDatum
