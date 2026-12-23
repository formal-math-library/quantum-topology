import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main

/-!
# Quantum theta functions by transport and by broken lines

Some proofs describe the quantum theta function of an exponent `m` by the series of its
coefficients at the positive chamber, and find this theta series by transporting it along path
ordered products: `Canon.QuantumSeed.IsThetaSeries`. The official theta function
`Cluster.ScatteringDiagram.quantumTheta` is a sum over broken lines. For a compatible pair both have
the same coefficients.
-/

namespace Published3.Links

open Cluster Canon.QuantumSeed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {Λ : Matrix ι ι ℤ} {k : Type*} [CommRing k] {φ : k →+* RatFunc ℚ} {q : kˣ}

/-- **Theta series.** Let `(B, Λ)` be a compatible pair with `Λ B` equal to `d > 0` on the mutable
indices, and `𝔇` a quantum scattering diagram of `B` whose parameter `q` is `v ^ d` in the rational
functions of `v`. A series `P` is the theta series of the exponent `m` exactly when the official
theta function of `m`, at a generic point `Q` of the positive chamber, has the coefficient
`v ^ Λ(B ν, m) * P ν` at `z ^ (m + B ν)` for every degree `ν`. Such a diagram exists by
`Cluster.IsScalarCompatible.exists_isQuantumClusterDiagram`. -/
theorem isThetaSeries_iff_quantumTheta {d : ℤ} (hd : 0 < d) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hB : ∀ (i : ι) (j : ex), (Λ * B) i j = if i = j then d else 0)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d) {𝔇 : ScatteringDiagram B k}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram q) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ j ∈ ex, 0 < Q j) (m : ι → ℤ) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    IsThetaSeries B Λ m P ↔ ∀ ν : ex →₀ ℕ,
      φ (𝔇.quantumTheta q Q m (m + wallExponent B ν)) =
        ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * P ν := by
  have h : IsScalarCompatible B Λ d := ⟨hd, hΛ, hB⟩
  refine ⟨fun hP => h.map_quantumTheta_eq hq h𝔇 hP hQ hQpos, fun hP => ?_⟩
  obtain ⟨P', hP', -⟩ := existsUnique_isThetaSeries B Λ m hΛ
  convert hP'
  exact funext fun ν => mul_left_cancel₀ (Units.ne_zero _)
    ((hP ν).symm.trans (h.map_quantumTheta_eq hq h𝔇 hP' hQ hQpos ν))

end Published3.Links
