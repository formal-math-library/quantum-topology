/-
The Hennings evaluation of a framed link in the proofs is a value of the official algorithm.
-/
import Canon.Bridge.Proofs.Hennings.KerlerMirror
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Export.Invariant.HenningsAlgorithm
import Canon.Lemmas.Hopf.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.HenningsIntegral
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsLinkIndependence

/-!
# Hennings values of framed links

`Canon.IsHenningsLinkValue` evaluates a diagram with `R` at the positive crossings and a left
integral `χ` with `χ (x y) = χ (y S² x)`. The official relations put `R⁻¹` at the positive
crossings and evaluate with a right integral `λ`. So the ribbon structure `(R, v)` of the proofs
is the official structure `(R₂₁⁻¹, v⁻¹)`, and `χ` is `λ ∘ S`; every `χ` is of this form for exactly
one `λ`, since `S` is bijective. With this dictionary the relations agree.

## Main statements

* `Published2.Links.Hennings.isHenningsLinkValue_iff`: the values of the proofs are those of the
  official algorithm before normalisation, `Export.IsHenningsAlgorithmValue`.
* `Published2.Links.Hennings.isLinkValue_iff`: the normalised values, `Hennings.IsLinkValue`.
-/

open scoped Coalgebra Manifold ContDiff TensorProduct
open Metric HopfAlgebra

namespace Published2.Links.Hennings

/-- A linear form `φ` on a Hopf algebra with bijective antipode is a right integral exactly when
`φ ∘ S` is a left integral. -/
theorem isRightIntegralOn_iff {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]
    (hS : Function.Bijective (antipode k (A := A))) {φ : A →ₗ[k] k} :
    Hopf.IsRightIntegralOn k φ ↔ Hopf.IsLeftIntegralOn k (φ ∘ₗ antipode k) := by
  refine ⟨fun h => h.comp_antipode hS.1, fun h x => ?_⟩
  obtain ⟨y, rfl⟩ := hS.2 x
  have h1 := congrArg (antipode k) (h y)
  rw [Hopf.rid_lTensor_comul_eq_sum _ _ _ _ (ℛ k y).eq] at h1
  rw [Hopf.comul_antipode_eq_sum _ _ _ (ℛ k y).eq.symm]
  simpa [antipode_one] using h1

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {R : A ⊗[k] A} {v : A} {ι : Type*} [Fintype ι] {s t : ι → A} {G : Aˣ} {n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Canon.SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}

/-- Let `A` be a finite-dimensional ribbon Hopf algebra with R-matrix `R`, ribbon element `v` and
balancing element `G`, write `R₂₁⁻¹ = ∑ j, s j ⊗ t j`, and let the framed link `F` of space be
isotopic in the 3-sphere to the framed link `L`. The values that the proofs give to `F` with the
form `λ ∘ S` are the values that the official algorithm gives to `L` for the ribbon structure
`(R₂₁⁻¹, v⁻¹)` and the right integral `λ`; the proofs ask in addition that `λ ∘ S` be invariant
under the adjoint action, as it is for a unimodular `A`. -/
theorem isHenningsLinkValue_iff (hv : Hopf.IsRibbonElement k R v)
    (hR : ∑ j, s j ⊗ₜ[k] t j = TensorProduct.comm k A A (Ring.inverse R))
    (hG : (G : A) = Hopf.balancingElement k R v)
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) (lam : A →ₗ[k] k) (z : k) :
    Canon.IsHenningsLinkValue hv.toOther (lam ∘ₗ antipode k) F z ↔
      Hopf.IsAdInvariant k (lam ∘ₗ antipode k) ∧
        Export.IsHenningsAlgorithmValue lam G s t (Ring.inverse v) L z := by
  have hS : Function.Bijective (antipode k (A := A)) :=
    hv.toOther.isUniversalRMatrix.antipode_bijective
  have hG' : (G : A) =
      Hopf.balancingElement k (TensorProduct.comm k A A (Ring.inverse R)) (Ring.inverse v) :=
    hG.trans (Hopf.balancingElement_mirror hv).symm
  -- The bracket of every diagram of the link is a value in the sense of the proofs.
  have key : ∀ {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
      {b : Fin n → ℝ} {m : ℕ} {pos : Fin m → Bool} {W : Fin n → ℤ}
      {code : Fin n → List (Fin m × Bool × ℤ)}, L.toLink.IsotopicB K.toSphere →
      D.IsProjectionOf K → (∀ i, D.selfWrithe i = L.framing i) →
      Hennings.IsRotationalGaussCode D b pos W code → Hopf.IsRightIntegralOn k lam →
      Canon.IsAdInvariant (lam ∘ₗ antipode k) →
      Canon.IsHenningsLinkValue hv.toOther (lam ∘ₗ antipode k) F
        (Hennings.bracket lam G s t pos W code) := by
    intro K D b m pos W code hK hD hf hc hlam had
    obtain ⟨F', e', hF', hval⟩ := Hennings.exists_isHenningsAlgorithmValue_bracket hv.mirror hG'
      hlam had s t hR.symm L hK hD hf hc
    obtain ⟨-, d, hd, hval⟩ := (hv.isHenningsAlgorithmValue_mirror_iff had F' _).1 hval
    have hFF' : F'.IsIsotopicUnoriented F :=
      (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e' e).2 (hF'.symm.trans hL)
    exact ⟨⟨(isRightIntegralOn_iff hS).1 hlam, had.mul_comm⟩, d, hd.of_isIsotopicUnoriented hFF',
      hval⟩
  constructor
  · intro h
    obtain ⟨hχ, -⟩ := id h
    have had := Canon.isAdInvariant_of_mul_comm hχ.mul_comm
    have hlam : Hopf.IsRightIntegralOn k lam := (isRightIntegralOn_iff hS).2 hχ.isLeftIntegral
    obtain ⟨K, D, hK, hD, hf⟩ := Hennings.exists_selfWrithe_eq_framing L
    obtain ⟨m, pos, W, code, hc⟩ := Hennings.exists_isRotationalGaussCode D 0
    exact ⟨had, hR ▸ hv.mirror, hR ▸ hG', hlam, K, D, 0, m, pos, W, code, hK, hD, hf, hc,
      h.unique (key hK hD hf hc hlam had)⟩
  · rintro ⟨had, -, -, hlam, K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩
    exact key hK hD hf hc hlam had

/-- In the same setting `z` is an official normalised value of `L` exactly when
`λ(v) λ(v⁻¹) ≠ 0` and `λ(v⁻¹) ^ b₊ λ(v) ^ b₋ z` is the value that the proofs give to `F`, where
`b₊` and `b₋` count the positive and the negative eigenvalues of the linking matrix. -/
theorem isLinkValue_iff (hv : Hopf.IsRibbonElement k R v)
    (hR : ∑ j, s j ⊗ₜ[k] t j = TensorProduct.comm k A A (Ring.inverse R))
    (hG : (G : A) = Hopf.balancingElement k R v)
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) (lam : A →ₗ[k] k) (z : k) :
    Hennings.IsLinkValue lam G s t (Ring.inverse v) L z ↔
      lam v * lam (Ring.inverse v) ≠ 0 ∧
        Canon.IsHenningsLinkValue hv.toOther (lam ∘ₗ antipode k) F
          (lam (Ring.inverse v) ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
            lam v ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
              z) := by
  rw [isHenningsLinkValue_iff hv hR hG hL]
  constructor
  · rintro ⟨-, hrib, hbal, ⟨K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, hlam, hne⟩
    rw [hv.ringInverse_ringInverse] at hne ⊢
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    refine ⟨mul_ne_zero h2 h1, hv.toOther.isAdInvariant (hlam.comp_antipode
      hv.toOther.isUniversalRMatrix.antipode_bijective.1) ?_ ?_, hrib, hbal, hlam, K, D, b, m, pos,
      W, code, hK, hD, hf, hc, by field_simp⟩
    · rwa [LinearMap.comp_apply, hv.antipode_eq]
    · rwa [← hv.ringInverse_eq, LinearMap.comp_apply, hv.mirror.antipode_eq]
  · rintro ⟨hne, -, hrib, hbal, hlam, K, D, b, m, pos, W, code, hK, hD, hf, hc, hz⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    refine ⟨inferInstance, hrib, hbal, ⟨K, D, b, m, pos, W, code, hK, hD, hf, hc, ?_⟩, hlam, ?_⟩
    · rw [← hz, hv.ringInverse_ringInverse]
      field_simp
    · rwa [hv.ringInverse_ringInverse, mul_comm]

end Published2.Links.Hennings
