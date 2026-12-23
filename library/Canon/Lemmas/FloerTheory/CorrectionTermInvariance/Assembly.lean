/-
Correction terms along rational homology cobordisms, from their monotonicity.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.CorrectionTerm
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.CobordismBordism
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.OrientationFlip.Reversed
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Equality of correction terms from monotonicity

A rational homology cobordism is a bordism with vanishing second Betti number, and the same
manifold with the reversed orientation is one in the other direction, with a `Spin^c` structure
of the same restrictions.  So correction terms that do not decrease along such bordisms agree at
the two ends.

## Main results

* `FloerTheory.CorrectionTermInvariance.le_of_isOrientedCobordism`: one direction.
* `FloerTheory.CorrectionTermInvariance.eq_of_inputs`: the three clauses of the theorem.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open CategoryTheory AlgebraicTopology HeegaardFloer Module FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTermInvariance

/-- The correction term does not decrease along bordisms without rational classes of degree one and
two between rational homology spheres over which the structures extend. -/
def IsMonotone : Prop :=
  ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → ConnectedSpace W.carrier →
    Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1) →
    finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0 →
    ∀ (s : SpinCStructure W.orientation) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
      (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
        ∀ d d', IsCorrectionTerm M.orientation t d → IsCorrectionTerm N.orientation t' d' → d ≤ d'

variable {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  {Y₂ : Type} [TopologicalSpace Y₂] [T2Space Y₂] [CompactSpace Y₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {t₁ : Manifold.VectorFieldClass (𝓡 3) Y₁} {t₂ : Manifold.VectorFieldClass (𝓡 3) Y₂}

/-- Monotonicity along an oriented cobordism one end of which carries the rational homology in
degree two. -/
theorem le_of_isOrientedCobordism (hmono : IsMonotone)
    (hY₁ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₁)
    (hY₂ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₂)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : Y₁ ⊕ Y₂ → W}
    (hW : Manifold.IsOrientedCobordism o₁ o₂ oW j)
    (hH₁ : Subsingleton (singularCohomologyB ℚ W ℚ 1))
    (hb : finrank ℤ (singularCohomologyB ℤ W ℤ 2) = 0) (s : SpinCStructure oW)
    (hs₁ : RestrictsTo o₁ (j ∘ Sum.inl) s t₁) (hs₂ : RestrictsTo o₂ (j ∘ Sum.inr) s t₂)
    {d₁ d₂ : ℚ} (hd₁ : IsCorrectionTerm o₁ t₁ d₁) (hd₂ : IsCorrectionTerm o₂ t₂ d₂) :
    d₁ ≤ d₂ := by
  let M : BordismB.ClosedOrientedManifold 3 := { carrier := Y₁, orientation := o₁ }
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := Y₂, orientation := o₂ }
  obtain ⟨c, hc, hci, hc0, hrev⟩ := exists_collar (M := M) (N := N) hW
  let V : BordismB M N := bordismOfCollar hW hc hci hc0 hrev
  have hin : (fun x => V.inCollar (0, x)) = j ∘ Sum.inl := funext fun x => by
    rw [halfLine_zero]; exact hc0 _
  have hout : (fun x => V.outCollar (0, x)) = j ∘ Sum.inr := funext fun x => by
    rw [halfLine_zero]; exact hc0 _
  exact hmono M N V hY₁ hY₂ ‹_› hH₁ hb s t₁ t₂ (hin ▸ hs₁) (hout ▸ hs₂) d₁ d₂ hd₁ hd₂

/-- **The clauses of the invariance from three inputs**: one tower of `HF^∞` over the integers,
one correction term, and monotonicity. -/
theorem eq_of_inputs [ConnectedSpace Y₁] [ConnectedSpace Y₂]
    (hY₁ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₁)
    (hY₂ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₂)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(Y₁ ⊕ Y₂, W)}
    (hW : Manifold.IsOrientedCobordism o₁ o₂ oW j)
    (h₁ : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩))))
    (s : SpinCStructure oW) (hs₁ : RestrictsTo o₁ (j ∘ Sum.inl) s t₁)
    (hs₂ : RestrictsTo o₂ (j ∘ Sum.inr) s t₂)
    (hinf : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ D : AnalyticDiagram M.orientation, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t) →
        letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
        let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
          D.spinGenerators t
        ∀ or : D.Orientations, D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]))
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃! d, IsCorrectionTerm M.orientation t d)
    (hmono : IsMonotone) :
    (∀ D : AnalyticDiagram o₁, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₁) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₁
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∀ D : AnalyticDiagram o₂, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₂) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₂
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∃! d₁, IsCorrectionTerm o₁ t₁ d₁) ∧ (∃! d₂, IsCorrectionTerm o₂ t₂ d₂) ∧
      ∀ d₁ d₂, IsCorrectionTerm o₁ t₁ d₁ → IsCorrectionTerm o₂ t₂ d₂ → d₁ = d₂ := by
  refine ⟨fun D hD hA => hinf { carrier := Y₁, orientation := o₁ } t₁ hY₁ D hD hA,
    fun D hD hA => hinf { carrier := Y₂, orientation := o₂ } t₂ hY₂ D hD hA,
    hdef { carrier := Y₁, orientation := o₁ } t₁ hY₁,
    hdef { carrier := Y₂, orientation := o₂ } t₂ hY₂, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hb : finrank ℤ (singularCohomologyB ℤ W ℤ 2) = 0 :=
    finrank_singularCohomologyB_two_eq_zero hY₁ o₁ _ (h₁ 2)
  have := hY₁.subsingleton_singularCohomologyB_one
  have hH₁ := subsingleton_singularCohomologyB_rat_of_isIso _ (h₁ 1)
  obtain ⟨s', h₁', h₂'⟩ := exists_spinC_neg_restrictsTo hW s hs₁ hs₂
  have hswap : Manifold.IsOrientedCobordism o₂ o₁ (-oW) (⇑j ∘ Sum.swap) := by
    refine ⟨hW.1.comp ContMDiff.swap, ?_⟩
    have h := hW.2.comp_sumSwap.neg
    rwa [Manifold.Orientation.neg_sum, Manifold.Orientation.neg_neg] at h
  exact le_antisymm (le_of_isOrientedCobordism hmono hY₁ hY₂ hW hH₁ hb s hs₁ hs₂ hd₁ hd₂)
    (le_of_isOrientedCobordism hmono hY₂ hY₁ hswap hH₁ hb s' h₂' h₁' hd₂ hd₁)

end FloerTheory.CorrectionTermInvariance
