/-
The trace representation of the loops of a closed surface, for the units of an algebra.
-/
import Canon.Lemmas.Goldman.Product.PlaneCharts
import Canon.Lemmas.Goldman.Product.PoissonBracket
import Canon.Goldman.TangentIdentification
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.Goldman.Representation.CurveLift

/-!
# The trace representation

For a finite dimensional algebra with a nondegenerate trace and a set of representations of a
closed surface group in its units with minimal centralisers, the trace functions on a smooth
quotient carry Goldman's bracket to the Poisson bracket of the cup product form.

## Main results

* `Goldman.exists_traceRepresentation`: the symplectic quotient and the trace functions.
-/

open Function LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology
open groupCohomology

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  [BoundarylessManifold J S] (o : Manifold.Orientation J S)
  {K : Type} [RCLike K] {R : Type} [NormedRing R] [NormedAlgebra K R] [CompleteSpace R]
  [FiniteDimensional K R]

/-- **The trace representation**: the quotient is symplectic and the trace functions carry the
bracket of free classes to the Poisson bracket. -/
theorem exists_traceRepresentation {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    (τ : R →ₗ[K] K) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hnd : ∀ a, (∀ b, τ (a * b) = 0) → a = 0) (U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* Rˣ))
    (hUo : IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ Rˣ] U)
    (hinv : ∀ (h : Rˣ), ∀ φ ∈ U, (MulAut.conj h).toMonoidHom.comp φ ∈ U)
    (hact : ActsFreelyProperlyModCenter U)
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(K, R) Rˣ (FundamentalGroup S x)ᵐᵒᵖ) :
    let I := 𝓘(K, R)
    (∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace K (Fin d)) M)
      (_ : IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M) (p : U → M),
      IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p) ∧
    (∃ c, IsFundamentalGroupCycle o x c) ∧
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace K (Fin d)) M]
      [IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M] (p : U → M),
      IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p →
      ∃ Θ : ∀ φ : U, H1 (adRep K R φ.1) ≃ₗ[K] TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) (p φ),
        IsTangentIdentification I 𝓘(K, EuclideanSpace K (Fin d)) U p Θ ∧
        ∃ σ : ∀ m : M, TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) m [⋀^Fin 2]→L[K] K,
          Manifold.IsSymplecticOver 𝓘(K, EuclideanSpace K (Fin d)) σ ∧
          (∀ (φ : U) (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ),
            IsFundamentalGroupCycle o x c →
            ∀ u v : cocycles₁ (adRep K R φ.1),
              σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
                cupPairing I ((LinearMap.mul K R).compr₂ τ) φ.1 c u v) ∧
          ∃ f : FreeLoopClass S → M → K,
            (∀ a, ContMDiff 𝓘(K, EuclideanSpace K (Fin d)) 𝓘(K, K) ∞ (f a)) ∧
            (∀ (φ : U) (γ : (FundamentalGroup S x)ᵐᵒᵖ) (l : C(Circle, S)),
              FundamentalGroup.RepresentsLoop γ.unop l →
              f (FreeLoopClass.mk l) (p φ) = τ (φ.1 γ : R)) ∧
            let F := fun (u : FreeLoopClass S →₀ ℤ) (m : M) => u.sum fun a k => k • f a m
            ∀ u v m, ∃ X : TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) m,
              (∀ Y, σ m ![X, Y] =
                mfderiv 𝓘(K, EuclideanSpace K (Fin d)) 𝓘(K, K) (F v) m Y) ∧
              mfderiv 𝓘(K, EuclideanSpace K (Fin d)) 𝓘(K, K) (F u) m X =
                F (classPairing o u v) m := by
  intro I
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have : ProperSpace R := FiniteDimensional.proper_rclike K R
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bc : R →L[K] R →L[K] K :=
    ((ContinuousLinearMap.compL K R R K) τ.toContinuousLinearMap).comp
      (ContinuousLinearMap.mul K R)
  have hBτ : ∀ a b : R, Bc a b = τ (a * b) := fun _ _ => rfl
  have hAd : ∀ (k : Rˣ) (a : R), chartAd 𝓘(K, R) k a = (k : R) * a * (↑k⁻¹ : R) := fun k a =>
    (adRepresentation_apply k a).symm.trans (adRepresentation_units_apply k a)
  have hB : ∀ (k : Rˣ) (a b : R),
      Bc (chartAd 𝓘(K, R) k a) (chartAd 𝓘(K, R) k b) = Bc a b := fun k a b => by
    rw [hBτ, hBτ, hAd, hAd, show (k : R) * a * (↑k⁻¹ : R) * ((k : R) * b * (↑k⁻¹ : R)) =
      (k : R) * (a * b * (↑k⁻¹ : R)) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have hsym : ∀ a b : R, Bc a b = Bc b a := fun a b => hτ a b
  have hnd' : ∀ a : R, (∀ b, Bc a b = 0) → a = 0 := hnd
  let o' := Manifold.OverVectorSpace.orientation o
  have hS' : Surface.IsOfType (Manifold.OverVectorSpace J S) g 0 0 := hS
  obtain ⟨c₀, hc₀'⟩ := exists_isFundamentalGroupCycle o' (x := x) hS'
  have hc₀ : IsFundamentalGroupCycle o x c₀ :=
    (isFundamentalGroupCycle_overVectorSpace_iff o x c₀).1 hc₀'
  obtain ⟨r, hr, hval⟩ :=
    exists_forall_linearCombination_eq_handleSum o' K hS' hg (x := x) e
  refine ⟨exists_isSmoothQuotient U hUo hinv hact e Bc hB hsym hnd' hUW,
    ⟨c₀, hc₀⟩, ?_⟩
  intro d M _ _ _ _ p hp
  choose Θ hΘ using fun φ => hp.exists_linearEquiv_H1 e Bc hB hsym hnd' hUW φ
  refine ⟨Θ, ⟨hp, hp.exists_curve_of_cocycle, fun c hc => ?_⟩, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hΘ (c 0) c 0 hc rfl 1
    refine ⟨u, fun γ => (hu γ).trans
      (velocity_eq_rightLogDeriv (c := fun t => (c t).1) γ (hc γ)).symm, ?_⟩
    refine ((hp.mdifferentiableAt_comp e Bc hB hsym hnd' hUW
      hc).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact hd.trans (one_smul K (Θ (c 0) (H1π _ u))).symm
  have hlc : ∀ (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → K),
      Finsupp.linearCombination ℤ f c = ∑ ab ∈ c.support, (c ab : K) * f ab := fun c f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  have hcyc : ∀ h : (FundamentalGroup S x)ᵐᵒᵖ → K, ∑ ab ∈ c₀.support,
      (c₀ ab : K) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h =>
    (hlc _ _).symm.trans (hc₀'.linearCombination_coboundary o' hS' h)
  obtain ⟨σ, hσ, hσval⟩ := hp.exists_symplecticOver Θ hΘ e Bc hB hsym hnd' hUW hcyc hr
    fun f hf h1 => (hlc _ fun ab => f ab.1 ab.2).symm.trans (hval c₀ hc₀' f hf h1)
  refine ⟨σ, hσ, fun φ c hc u v => ?_, ?_⟩
  · rw [hσval, cupPairing_eq_cupSum ((LinearMap.mul K R).compr₂ τ) Bc (fun _ _ => rfl)]
    let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → K := fun a b =>
      Bc (cocycleValues φ.1 u a) (chartAd 𝓘(K, R) (φ.1 a) (cocycleValues φ.1 v b))
    have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b :=
      cup_cocycle hB (cocycleValues_mul u) (cocycleValues_mul v)
    have hf1 : f 1 1 = 0 := by
      show Bc (cocycleValues φ.1 u 1) _ = 0
      rw [adCocycle_one (cocycleValues_mul u), map_zero]
      rfl
    have hc' := (isFundamentalGroupCycle_overVectorSpace_iff o x c).2 hc
    exact ((hlc c₀ _).symm.trans ((hval c₀ hc₀' f hf hf1).trans
      (hval c hc' f hf hf1).symm)).trans (hlc c _)
  obtain ⟨f, hf, hfval⟩ := hp.exists_traceFunctions τ hτ e Bc hB hsym hnd' hUW
  refine ⟨f, hf, fun φ γ l hl => ?_, fun u v m => ?_⟩
  · rw [← freeClassOf_of_representsLoop hl]
    exact hfval φ γ
  obtain ⟨X, hX, hXF⟩ := hp.exists_poissonBracket_eq (S := Manifold.OverVectorSpace J S) o' τ hτ e
    Bc hBτ hnd' hUW Θ hΘ σ hc₀' hσval hf hfval u v m
  exact ⟨X, hX, hXF.trans (congrArg (fun z : FreeLoopClass S →₀ ℤ => z.sum fun a k => k • f a m)
    (classPairing_overVectorSpace o u v))⟩

end Goldman

end
