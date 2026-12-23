/-
A Seifert matrix presents the Blanchfield values of the covering of the linking number.
-/
import Canon.Lemmas.Alexander.Blanchfield.SeifertModuleIsometry
import Canon.Lemmas.Knot.Blanchfield.BlanchfieldValue
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.Blanchfield.Presentation
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.Blanchfield.SurfaceIndex
import Canon.Lemmas.Knot.Blanchfield.SurfaceValues

/-!
# The Blanchfield values in terms of a Seifert matrix

In the covering of the linking number the lifted dual curves of a Seifert surface generate the
homology with the relations of `T S - Sᵀ` and have the values of the Blanchfield form of `S`.

## Main results

* `Knot.IsLinkingNumberCovering.exists_seifertModule_equiv_isBlanchfieldValue`: every Seifert
  matrix `V` gives an isomorphism of its module with the homology that carries its form to the
  values of `Knot.IsBlanchfieldValue`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A Seifert matrix presents the values.** -/
theorem IsLinkingNumberCovering.exists_seifertModule_equiv_isBlanchfieldValue {E : Type}
    [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}
    (h : IsLinkingNumberCovering K p t) {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : IsSphereSeifertMatrix K V) :
    ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] t.homologyModule, ∀ x y q,
      IsBlanchfieldValue h (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) q ↔
        q = V.blanchfieldValue x y := by
  obtain ⟨k, F, ν, hk, hFS, a₀, S, P, hsm₀, hb₀, hS₀, hP, rfl⟩ := hV
  have hV₀ : IsSphereSeifertMatrix K S :=
    ⟨k, F, ν, hk, hFS, a₀, S, 1, hsm₀, hb₀, hS₀, by simp, by simp⟩
  obtain ⟨hF, hν, hν1, ho⟩ := hFS
  obtain ⟨G, μ, hG, x₀, a, b, hsm, hb, hS⟩ :=
    isSeifertMatrix_of_curves hF hν hν1 ho hsm₀ hb₀ hS₀
  have hdetS := hV₀.isUnit_det_sub_transpose
  -- the chart
  obtain ⟨ι, hιo, hιs, hιd, hιk, hιpos, hιl⟩ := exists_positive_chart_of_isotopicB_toSphere hk
  let ι' : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨ι, hιo.continuous⟩
  have hιloc : IsLocallyInjective ι' := fun x =>
    ⟨univ, isOpen_univ, mem_univ x, hιo.injective.injOn⟩
  have := h.t2Space
  have htor := h.isTorsion_deckHomology
  obtain ⟨α, β, c, M, hαβ, hoff, hc, hI⟩ := h.exists_lifted_chains_index (sphereProjection h.1)
    (isLocallyInjective_sphereProjection h.1) (fun _ => rfl) ι' hιs hιd hιo.injective hιloc
    (hιk 0) (fun L k' hL => hιl L k' hL 0 1)
    (fun γ γ' σ hγ hγ' hne hσ => crossingIndex_loopChain_eq_curveLinkingNumber hιloc
      (hιs.differentiable (by simp)) hιpos γ γ' (hγ.of_le (by norm_cast))
      (hγ'.of_le (by norm_cast)) hne hσ)
    hG x₀ a hsm b hb S hS
  obtain ⟨hrel, hval⟩ := exists_values_of_lifted_chains h.1 S
    (Alexander.det_seifertMatrix_ne_zero S hdetS) α β c M hαβ hoff hc hI
  obtain ⟨Bl, hBl⟩ := exists_sesquilinear_blanchfieldValue h htor
  have hvalB : ∀ i j, Bl (chainClass t (loopChain (β j))) (chainClass t (loopChain (β i))) = _ :=
    fun i j => by
      obtain ⟨hcls, hav, Δ, d, hΔ, hd, hfrac⟩ := hval i j
      exact ((hBl _ _ _).1 ((isBlanchfieldValue_iff h htor (singularChainBoundary_loopChain _)
        hcls (singularChainBoundary_loopChain _) rfl hav hΔ hd _).2 hfrac.symm)).symm
  obtain ⟨φ, hφ⟩ := Alexander.exists_seifertModule_equiv_congr_of_pairing_values
    (fun a b => Bl b a) (P := P) hP hdetS (h.isPresentationMatrix_of_isSphereSeifertMatrix hV₀)
    (fun a a' b => map_add (Bl b) a a') (fun f a b => map_smul (Bl b) f a)
    (fun a b b' => LinearMap.congr_fun (map_add Bl b b') a)
    (fun f a b => LinearMap.congr_fun (map_smulₛₗ Bl f b) a)
    (fun i => chainClass t (loopChain (β i))) hrel hvalB
  exact ⟨φ, fun x y q => by rw [hBl, hφ]⟩

end Knot
