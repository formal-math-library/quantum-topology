/-
Classes of triangles on the mirror of a biholomorphic surface.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriangle

/-!
# Mirrored classes of triangles

A biholomorphism of surfaces followed by the reflection is antiholomorphic.  A class of triangles
of a triple `(a, b, c)` of two-handles, turned twice and conjugated by it, is one of the moved
triple `(-Σ', a, c, b)`, with the same index, multiplicities and number `(c₁² - 2 χ - 3 σ) / 4`.

## Main definitions

* `FloerTheory.MirrorDegree.mirrorDiffeomorph e`: the map of the conjugate surfaces;
* `FloerTheory.MirrorDegree.mirroredClass`: the mirrored class.

## Main results

* `FloerTheory.MirrorDegree.hasShiftedIndex_mirroredClass`: the number `μ - 2 n_z`;
* `FloerTheory.MirrorDegree.hasTriangleShift_mirroredClass`: the number `(c₁² - 2 χ - 3 σ) / 4`;
* `FloerTheory.MirrorDegree.isTopIntersectionPoint_mirrored`: the top generator.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerAnalysis.Reflection

noncomputable section

namespace FloerTheory.MirrorDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

/-- A map of surfaces, read on the conjugate surfaces. -/
def mirrorDiffeomorph : ConjSurface S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ConjSurface S' :=
  ((surfaceDiffeomorph (isAntiBiholomorphic_toConj (S := S))).symm.trans e).trans
    (surfaceDiffeomorph (isAntiBiholomorphic_toConj (S := S')))

/-- The map followed by the reflection. -/
def mirrorHomeomorph : S ≃ₜ ConjSurface S' :=
  e.toHomeomorph.trans (toConj S')

/-- The map of the conjugate surfaces moves the points as the map does. -/
theorem mirrorDiffeomorph_comp_toConj :
    ⇑(mirrorDiffeomorph e) ∘ ⇑(toConj S) = ⇑(mirrorHomeomorph e) := rfl

variable {e}

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A biholomorphism followed by the reflection is antiholomorphic. -/
theorem isAntiBiholomorphic_mirrorHomeomorph (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) :
    IsAntiBiholomorphic (mirrorHomeomorph e) := by
  have hd : ∀ p, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorHomeomorph e) p
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) e p : ℂ →L[ℂ] ℂ).restrictScalars ℝ)) := fun p =>
    HasMFDerivAt.comp (g := toConj S') (f := e) p (hasMFDerivAt_toConj (e p))
      (hasMFDerivAt_real (hol p))
  refine ⟨⟨(contMDiff_toConj (S := S')).comp e.contMDiff, fun p v => ?_⟩, fun p => ?_⟩
  · rw [(hd p).mfderiv]
    have key : ∀ (L : ℂ →L[ℂ] ℂ) (w : ℂ),
        conj (L (Complex.I * w)) = -(Complex.I * conj (L w)) := fun L w => by
      rw [← smul_eq_mul, map_smul, smul_eq_mul, map_mul, Complex.conj_I, neg_mul]
    exact key (mfderiv 𝓘(ℂ) 𝓘(ℂ) e p : ℂ →L[ℂ] ℂ) v
  · rw [(hd p).mfderiv, show ((mfderiv 𝓘(ℂ) 𝓘(ℂ) e p : ℂ →L[ℂ] ℂ).restrictScalars ℝ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ) from (hasMFDerivAt_real (hol p)).mfderiv.symm]
    exact Complex.conjCLE.injective.comp (MOV.injective_mfderiv e p)

/-- The map of the conjugate surfaces preserves the orientations when the map does. -/
theorem det_mirrorDiffeomorph_pos
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (q : ConjSurface S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorDiffeomorph e) q : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨p, rfl⟩ := (toConj S).surjective q
  let G : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorDiffeomorph e) (toConj S p)
  let E : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p
  let C : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorHomeomorph e) p (G.comp C) :=
    (((mirrorDiffeomorph e).mdifferentiable (by simp) _).hasMFDerivAt.comp p
      (hasMFDerivAt_toConj p))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorHomeomorph e) p (C.comp E) :=
    (hasMFDerivAt_toConj (e p)).comp p (e.mdifferentiable (by simp) p).hasMFDerivAt
  have hGC : G.comp C = C.comp E := h1.mfderiv.symm.trans h2.mfderiv
  have hC : C.det = -1 := Complex.det_conjAe
  have hdet := congrArg ContinuousLinearMap.det hGC
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at hdet hC ⊢
  rw [hC] at hdet
  have := he p
  simp only [ContinuousLinearMap.det] at this
  show 0 < LinearMap.det (G : ℂ →ₗ[ℝ] ℂ)
  have hE : LinearMap.det (E : ℂ →ₗ[ℝ] ℂ) = LinearMap.det (G : ℂ →ₗ[ℝ] ℂ) := by linarith
  exact hE ▸ this

omit [RiemannSurface S] in
/-- Transverse families cross. -/
private theorem transverse_crosses {d : ℕ} {g g' : Fin d → Circle → S}
    (h : ∀ (i j : Fin d) (s t : Circle), g i s = g' j t → crossingSign (g i) (g' j) s t ≠ 0) :
    HeegaardFloer.CurveFamily.Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

variable [Nonempty S] [Nonempty S'] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {n : ℕ}
  {a' b' c' : Fin d → Circle → ConjSurface S'} (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
  (H : IsMovedTriple (mirrorDiffeomorph e) (conjFamily a) (conjFamily c) (conjFamily b) a' b' c')
  (hT : IsTwoHandleTriple a b c z n)
include hol H hT

omit [Nonempty S] [Nonempty S'] in
/-- The three new families are the conjugates of the turned ones. -/
theorem isConjugateTriangleCurves_mirrored :
    IsConjugateTriangleCurves (mirrorHomeomorph e) (range ∘ b) (range ∘ c) (range ∘ a)
      (range ∘ a') (range ∘ b') (range ∘ c') := by
  obtain ⟨-, ha, hb, hc, -, -, -, -⟩ := hT.1
  have fa := Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1
  have fb := Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1
  have fc := Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1
  obtain ⟨σ, hσ⟩ := H.first
  exact
    { anti := isAntiBiholomorphic_mirrorHomeomorph hol
      first := ⟨σ, fun k => (hσ k).trans (range_comp (mirrorHomeomorph e) (a (σ k)))⟩
      second := ⟨1, fun k => by
        rw [H.second]
        exact range_comp (mirrorHomeomorph e) (c k)⟩
      third := ⟨1, fun k => by
        rw [H.third]
        exact range_comp (mirrorHomeomorph e) (b k)⟩
      isClosed_first := fun k => (isCompact_range (fb.continuous k)).isClosed
      isClosed_second := fun k => (isCompact_range (fc.continuous k)).isClosed
      isClosed_third := fun k => (isCompact_range (fa.continuous k)).isClosed
      disjoint_first := fb.disjoint
      disjoint_second := fc.disjoint
      disjoint_third := fa.disjoint }

variable {x θ v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}

/-- **The mirrored class**, from `v` and `θ` to `x`. -/
def mirroredClass
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    TriangleClass (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c'))
      (symHomeomorph (mirrorHomeomorph e) d v) (symHomeomorph (mirrorHomeomorph e) d θ)
      (symHomeomorph (mirrorHomeomorph e) d x) :=
  triangleClassEquiv (symHomeomorph (mirrorHomeomorph e) d)
    (isConjugateTriangleCurves_mirrored hol H hT).image_torus_eq.1
    (isConjugateTriangleCurves_mirrored hol H hT).image_torus_eq.2.1
    (isConjugateTriangleCurves_mirrored hol H hT).image_torus_eq.2.2 rfl rfl rfl
    (rotateClass (rotateClass ψ))

omit [Nonempty S'] in
/-- A multiplicity of a class is one of the mirrored class at the image point. -/
theorem isTriangleMultiplicity_mirroredClass {p : S} {m : ℤ}
    (h : IsTriangleMultiplicity p ψ m) :
    IsTriangleMultiplicity (mirrorHomeomorph e p) (mirroredClass hol H hT ψ) m :=
  isTriangleMultiplicity_conj (isAntiBiholomorphic_mirrorHomeomorph hol) _ _ _ _ _ _ rfl
    (isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass h))

/-- **The number `μ - 2 n_z` of the mirrored class** is that of the class. -/
theorem hasShiftedIndex_mirroredClass {F : ℤ} (h : HasShiftedIndex z ψ F) :
    HasShiftedIndex (mirrorHomeomorph e z) (mirroredClass hol H hT ψ) F := by
  obtain ⟨μ, m, hμ, hm, rfl⟩ := h
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := hT.1
  have fa := Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1
  have fb := Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1
  have fc := Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1
  exact ⟨μ, m, isTriangleIndex_conj (isConjugateTriangleCurves_mirrored hol H hT) rfl rfl rfl
    (isTriangleIndex_rotateClass fc fa fb
      (Duality.crosses_symm (transverse_crosses hbc)) (transverse_crosses hab)
      (isTriangleIndex_rotateClass fa fb fc (transverse_crosses hac)
        (transverse_crosses hbc) hμ)),
    isTriangleMultiplicity_mirroredClass hol H hT hm, rfl⟩

omit [Nonempty S'] in
/-- Translates are mirrored to translates by the same domain. -/
theorem isTranslatedBy_mirroredClass
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {P : ConjSurface S' → ℤ} (h : IsTranslatedBy ψ ψ' (P ∘ mirrorHomeomorph e)) :
    IsTranslatedBy (mirroredClass hol H hT ψ) (mirroredClass hol H hT ψ') P := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [H.offTriple_eq, offTriple_reflect, ← image_comp]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨m, hm, hm'⟩ := hk p hp
  exact ⟨m, isTriangleMultiplicity_mirroredClass hol H hT hm,
    isTriangleMultiplicity_mirroredClass hol H hT hm'⟩

omit hol [Nonempty S] [Nonempty S'] in
/-- The periodic domains of the mirrored triple are those of the triple. -/
theorem isTriplyPeriodicDomain_mirrored (P : ConjSurface S' → ℤ) :
    IsTriplyPeriodicDomain a' b' c' (mirrorHomeomorph e z) P ↔
      IsTriplyPeriodicDomain a b c z (P ∘ mirrorHomeomorph e) :=
  (H.isTriplyPeriodicDomain_iff (isTwoHandleTriple_reflect hT) P).trans
    isTriplyPeriodicDomain_reflect_iff

/-- **The number `(c₁² - 2 χ - 3 σ) / 4` of the mirrored class** is that of the class. -/
theorem hasTriangleShift_mirroredClass {r : ℚ} (h : HasTriangleShift z n ψ r) :
    HasTriangleShift (mirrorHomeomorph e z) n (mirroredClass hol H hT ψ) r := by
  obtain ⟨-, q, σ, ⟨R, m, Q, hm, hRR, hR, rfl⟩, hσ, rfl⟩ := h
  have hR' : ∀ P : S → ℤ, (P ∘ (mirrorHomeomorph e).symm) ∘ mirrorHomeomorph e = P := fun P =>
    funext fun u => congrArg P ((mirrorHomeomorph e).symm_apply_apply u)
  have hT' := isTwoHandleTriple_reflect hT
  have hpair : ∀ {P P' : ConjSurface S' → ℤ} {k : ℤ},
      HasIntersectionPairing a b c z (P ∘ mirrorHomeomorph e) (P' ∘ mirrorHomeomorph e) k →
      HasIntersectionPairing a' b' c' (mirrorHomeomorph e z) P' P k := fun hk =>
    H.hasIntersectionPairing hT' (hasIntersectionPairing_reflect hk)
  refine ⟨H.isTwoHandleTriple hT', _, σ,
    ⟨R ∘ (mirrorHomeomorph e).symm, m, Q, hm, hpair (by rw [hR']; exact hRR), fun P hP => ?_, rfl⟩,
    H.isTripleSignature hT' (isTripleSignature_reflect hσ), rfl⟩
  obtain ⟨l, hl, hRP⟩ := hR _ ((isTriplyPeriodicDomain_mirrored H hT P).1 hP)
  obtain ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, hF₁, hF₂, hl⟩ := hl
  exact ⟨l, ⟨mirroredClass hol H hT ψ₁, mirroredClass hol H hT ψ₂, F₁, F₂,
    isTranslatedBy_mirroredClass hol H hT h₁, isTranslatedBy_mirroredClass hol H hT (P := -P) h₂,
    hasShiftedIndex_mirroredClass hol H hT hF₁, hasShiftedIndex_mirroredClass hol H hT hF₂, hl⟩,
    hpair (by rw [hR']; exact hRP.symm hT.1)⟩

/-- **The top generator** stays on top. -/
theorem isTopIntersectionPoint_mirrored {θ : SymmetricProductSpace S d}
    (h : IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ) :
    IsTopIntersectionPoint (range ∘ b') (range ∘ c') (mirrorHomeomorph e z)
      (symHomeomorph (mirrorHomeomorph e) d θ) := by
  have K := isConjugateTriangleCurves_mirrored hol H hT
  have C : IsConjugateCurves (mirrorHomeomorph e) (range ∘ b) (range ∘ c) (range ∘ b') (range ∘ c') :=
    ⟨K.anti, K.second, K.third, K.isClosed_first, K.isClosed_second, K.disjoint_first,
      K.disjoint_second⟩
  refine ⟨⟨C.image_upper ▸ mem_image_of_mem _ h.1.2, C.image_lower ▸ mem_image_of_mem _ h.1.1⟩,
    fun θ' hθ' => ?_⟩
  rw [← C.image_upper, ← C.image_lower] at hθ'
  obtain ⟨⟨w, hw, rfl⟩, w', hw', hww'⟩ := hθ'
  rw [(symHomeomorph _ _).injective hww'] at hw'
  obtain ⟨φ, μ, k, hμ, hk, hdrop⟩ := h.2 w ⟨hw', hw⟩
  exact ⟨C.classEquiv θ w φ, μ, k, (hasClassMaslovIndex_classEquiv_iff C φ μ).2 hμ,
    (hasClassMultiplicity_classEquiv_iff C z φ k).2 hk, hdrop⟩

end FloerTheory.MirrorDegree

end
