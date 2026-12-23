import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Conjugate
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.ComplexOrientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.OrientationInvariance

/-!
# Squares of conjugate `Spin^c` structures

A complex linear frame of `-J` is the complex conjugate of one of `J`, and its determinant the
conjugate of that one's.  As the conjugation of `ℂ` pulls the generator of `H²(ℂ, ℂ ∖ 0)` back to
its negative, the Chern class of the conjugate pair is the negative one, so the square is the same.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.IsChernClass.conjugate`: `c₁(-J, P) =
  -c₁(J, P)`.
* `FurtherProofs.DInvariant.FloerAnalysis.IsChernSquare.conjugate`: `c₁(s̄)² = c₁(s)²`. -/

open scoped Manifold ContDiff

open Set Module AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  FurtherProofs.DInvariant.OpenCochains

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

namespace AlmostComplexPair

open _root_.FloerAnalysis.AlmostComplexPair

/-- Pairs independent over `-J` are independent over `J`. -/
theorem mapsTo_independentPairs_conjugate (S : AlmostComplexPair oX) :
    MapsTo (ContinuousMap.id S.Pairs) S.conjugate.independentPairs S.independentPairs := by
  intro p hp
  have h := LinearIndependent.units_smul hp (![1, -1, 1, -1] : Fin 4 → ℝˣ)
  change LinearIndependent ℝ ![p.1.2.1, S.J p.1.proj p.1.2.1, p.1.2.2, S.J p.1.proj p.1.2.2]
  convert h using 1
  funext i
  fin_cases i <;> simp [conjugate]

/-- The conjugation of `ℂ` pulls the class of the origin back to its negative. -/
theorem map_conj_complexClass
    (h : MapsTo (⟨starRingEnd ℂ, Complex.continuous_conj⟩ : C(ℂ, ℂ)) {0}ᶜ {0}ᶜ) :
    relativeCohomology.map ℤ ℤ 2 ⟨starRingEnd ℂ, Complex.continuous_conj⟩ h (complexClass ℤ) =
      -complexClass ℤ := by
  let r : C(Fin 2 → ℝ, Fin 2 → ℝ) :=
    ⟨relativeCohomology.reflectLast 1, (relativeCohomology.reflectLast 1).continuous⟩
  have e : complexCoords.comp ⟨starRingEnd ℂ, Complex.continuous_conj⟩ = r.comp complexCoords := by
    refine ContinuousMap.ext fun z => funext fun i => ?_
    fin_cases i <;> simp [r, complexCoords, relativeCohomology.reflectLast_apply]
  have hr : MapsTo r ({0}ᶜ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    (relativeCohomology.reflectLast 1).mapsTo_compl_zero
  have h0 : MapsTo (complexCoords.comp ⟨starRingEnd ℂ, Complex.continuous_conj⟩) ({0}ᶜ : Set ℂ)
      ({0}ᶜ : Set (Fin 2 → ℝ)) := mapsTo_complexCoords.comp h
  have h1 : MapsTo (r.comp complexCoords) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    hr.comp mapsTo_complexCoords
  rw [complexClass_eq_neg_euclideanGenerator, relativeCohomology.map_map ℤ ℤ 2 _ _ _ h _ h0,
    relativeCohomology.map_congr ℤ ℤ 2 h0 h1 e,
    ← relativeCohomology.map_map ℤ ℤ 2 r complexCoords hr mapsTo_complexCoords _ h1, ← map_neg]
  refine congrArg _ ((map_neg _ _).trans (congrArg Neg.neg ?_))
  exact relativeCohomology.map_reflectLast_euclideanGenerator ℤ 1

/-- **The Chern class of the conjugate pair is the negative one.** -/
theorem IsChernClass.conjugate {S : AlmostComplexPair oX}
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (h : S.IsChernClass c) :
    S.conjugate.IsChernClass (-c) := by
  obtain ⟨τ, hτ, hc⟩ := h
  have key : ∀ {T : Type} [TopologicalSpace T] (f : C(T, S.Pairs)) (A : Set T)
      (hf : MapsTo f A (S.conjugate.independentPairs : Set S.Pairs))
      (hf' : MapsTo f A S.independentPairs),
      relativeCohomology.map ℤ ℤ 2 f hf (relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id S.Pairs)
          S.mapsTo_independentPairs_conjugate (-τ)) =
        -relativeCohomology.map ℤ ℤ 2 f hf' τ := by
    intro T _ f A hf hf'
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (relativeCohomology.map_map ℤ ℤ 2 (ContinuousMap.id S.Pairs) f
      S.mapsTo_independentPairs_conjugate hf τ hf')
  refine ⟨relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id S.Pairs)
    S.mapsTo_independentPairs_conjugate (-τ), fun x hx φ hφ => ?_, ?_⟩
  · let ψ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ :=
      φ.trans (Complex.conjCLE.toContinuousLinearEquiv.prodCongr
        Complex.conjCLE.toContinuousLinearEquiv)
    have hψ : ∀ v, ψ (S.J x v) = Complex.I • ψ v := fun v => by
      have h1 : φ (S.J x v) = -(Complex.I • φ v) := by
        rw [← hφ v, ← map_neg]
        simp [AlmostComplexPair.conjugate]
      refine Prod.ext ?_ ?_ <;> simp [ψ, h1]
    let d : C(TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x, ℂ) :=
      ⟨fun p => determinant x ψ p 0, by fun_prop⟩
    have hm : MapsTo (S.pairsAt x hx) (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs)
        S.independentPairs := fun p hp => S.mapsTo_independentPairs_conjugate hp
    have hi : MapsTo (ContinuousMap.id (TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x))
        (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs)
        (S.pairsAt x hx ⁻¹' S.independentPairs) := hm
    have hψm : MapsTo (determinant x ψ)
        (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs) {0}ᶜ :=
      fun p hp => S.mapsTo_determinant x hx ψ hψ (hm hp)
    have hd : MapsTo d (S.conjugate.pairsAt x hx ⁻¹' S.conjugate.independentPairs) {0}ᶜ :=
      fun p hp h0 => hψm hp (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0)
    have e1 := (relativeCohomology.map_map ℤ ℤ 2 (S.pairsAt x hx) (ContinuousMap.id _)
      (mapsTo_preimage _ _) hi τ hm).symm
    rw [hτ x hx ψ hψ] at e1
    have e2 := (e1.trans (relativeCohomology.map_map ℤ ℤ 2 (determinant x ψ) (ContinuousMap.id _)
      (S.mapsTo_determinant x hx ψ hψ) hi (relativeCohomology.complexGenerator 1) hψm)).trans
        (map_complexGenerator_one _ hψm d hd fun _ => rfl)
    have hz : MapsTo (⟨starRingEnd ℂ, Complex.continuous_conj⟩ : C(ℂ, ℂ)) {0}ᶜ {0}ᶜ :=
      fun z hz h => hz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
    refine (key (S.pairsAt x hx) _ (mapsTo_preimage _ _) hm).trans ((congrArg Neg.neg e2).trans ?_)
    refine (map_neg _ _).symm.trans ((congrArg _ (map_conj_complexClass hz).symm).trans ?_)
    refine (relativeCohomology.map_map ℤ ℤ 2 _ d hz hd _ (hz.comp hd)).trans
      (map_complexGenerator_one _ _ _ _ fun p => ?_).symm
    simp [d, determinant, ψ]
  · refine Eq.trans ?_ (key S.zeroPair ∅ (mapsTo_empty _ _) (mapsTo_empty _ _)).symm
    rw [map_neg]
    exact congrArg Neg.neg hc

end AlmostComplexPair

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The negative of an integral class has the negative image. -/
theorem IsRationalImage.neg {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2}
    {c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2} (h : IsRationalImage c c') :
    IsRationalImage (-c) (-c') := by
  obtain ⟨φ, ψ, hφ, rfl, rfl⟩ := h
  exact ⟨-φ, -ψ, fun σ => by simp [hφ σ], Submodule.Quotient.mk_neg _,
    Submodule.Quotient.mk_neg _⟩

/-- **The conjugate structure has the same square.** -/
theorem IsChernSquare.conjugate {s : SpinCStructure oX} {q : ℚ} (h : IsChernSquare oX s q) :
    IsChernSquare oX s.conjugate q := by
  obtain ⟨S, c, c', rfl, hc, hc', hq⟩ := h
  refine ⟨S.conjugate, -c, -c', rfl, hc.conjugate, hc'.neg, ?_⟩
  simpa using hq.smul (-1)

end FurtherProofs.DInvariant.FloerAnalysis

end
