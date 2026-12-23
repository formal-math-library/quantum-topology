/-
Twists along bands of the surface of a Heegaard splitting.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.DehnTwistBand
import Canon.Lemmas.Links2.Proofs.DehnTwist.Power

/-!
# Twists along bands of a Heegaard surface

The proofs twist the surface `H₁ ∩ H₂` of a Heegaard splitting along an embedded band.  The official
twists along annular bands are for smooth surfaces.  The two agree for every smooth structure in
which the band is smooth, and the twist along the image of a band of a surface `S` in `H₁ ∩ H₂` is
the official twist of `S`, extended by the identity.  Every band is such an image, of the annulus
`S¹ × [0, 1]`.

## Main results

* `Published2.Links.HeegaardBand.bandTwist_eq`: smooth bands.
* `Published2.Links.HeegaardBand.bandTwist_comp_eq`: images of smooth bands.
* `Published2.Links.HeegaardBand.bandTwist_eq_extend`: all bands, as images of the annulus.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.HeegaardBand

open FiniteTypeFoundations.Regluing (bandTwist)
open Published2.DehnTwist (AnnularBand)
open Published2.Links.DehnTwist (stepProfile)
open Published2.Links.DehnTwistPower (annulusTwist_stepProfile)

variable {M : Type} {H₁ H₂ : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **Twists along images of bands.**  Let `b` be an annular band in a smooth surface `S` and `e` an
injective map of `S` to the surface `H₁ ∩ H₂`.  The twist of the proofs along the image of `b` by
`k` turns is the official twist along `b`, carried over by `e` and extended by the identity. -/
theorem bandTwist_comp_eq {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [T2Space S] {e : S → ↥(H₁ ∩ H₂)} (he : Injective e) (b : AnnularBand I S) (k : ℤ) :
    bandTwist (e ∘ b) k = extend e (e ∘ b.twist stepProfile k) id := by
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨y, rfl⟩ := hx
    rw [he.extend_apply, comp_apply]
    by_cases hy : y ∈ range b
    · obtain ⟨p, rfl⟩ := hy
      rw [b.twist_apply, annulusTwist_stepProfile]
      exact (he.comp b.isEmbedding.injective).extend_apply _ _ p
    · rw [b.twist_apply_of_notMem _ _ hy]
      exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨p, he hp⟩
  · rw [extend_apply' _ _ _ hx]
    exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨b p, hp⟩

/-- The annulus as a band in itself. -/
def annulusBand : AnnularBand ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1) where
  toFun := id
  isEmbedding := .id
  contMDiff := contMDiff_id
  bijective_mfderiv p := by
    rw [mfderiv_id]
    exact bijective_id

/-- **Twists along all bands.**  The twist of the proofs along an embedded band is the official
twist of the annulus, carried over by the band and extended by the identity. -/
theorem bandTwist_eq_extend {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} (hb : Injective b) (k : ℤ) :
    bandTwist b k = extend b (b ∘ annulusBand.twist stepProfile k) id :=
  bandTwist_comp_eq hb annulusBand k

/-- **Twists along smooth bands.**  If the surface `H₁ ∩ H₂` has a smooth structure and `b` is an
annular band in it, the twist of the proofs along `b` by `k` turns is the official one. -/
theorem bandTwist_eq [TopologicalSpace M] [T2Space M] [ChartedSpace H ↥(H₁ ∩ H₂)]
    [IsManifold I ∞ ↥(H₁ ∩ H₂)] (b : AnnularBand I ↥(H₁ ∩ H₂)) (k : ℤ) :
    bandTwist b k = b.twist stepProfile k := by
  have h := bandTwist_comp_eq injective_id b k
  rw [id_comp, id_comp] at h
  rw [h]
  funext x
  exact injective_id.extend_apply _ _ x

end Published2.Links.HeegaardBand
