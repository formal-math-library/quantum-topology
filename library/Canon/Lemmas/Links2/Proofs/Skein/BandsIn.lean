/-
Bands over a plane region as official framed links.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.BandClass

/-!
# Bands in a thickened plane region

The proofs on skein modules parametrise the annuli of a framed link in the thickening of a plane
region `F` by bands, `SkeinStructure.BandBridge.IsBandsIn F b`.  The sets swept out by such bands
are the official framed links `Skein.FramedLink` of `ℝ³` that lie in the thickening of `F`.

## Main results

* `Published2.Links.Skein.exists_isBandsIn_iff`
-/

open scoped Manifold

namespace Published2.Links.Skein

open SkeinStructure.BandBridge

/-- **Bands are framed links.**  A subset of `ℝ³` is swept out by bands in the thickening of the
plane region `F` exactly when it is an official framed link that lies in this thickening. -/
theorem exists_isBandsIn_iff {F : Set ℂ} {A : Set (EuclideanSpace ℝ (Fin 3))} :
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandsIn F b ∧ A = Skein.bandSet b) ↔
    ∃ L : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), (L : Set _) = A ∧
      A ⊆ Homfly.thickening F := by
  constructor
  · rintro ⟨n, b, h, rfl⟩
    exact ⟨⟨_, n, b, h.1, rfl⟩, rfl, h.2⟩
  · rintro ⟨L, rfl, hF⟩
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact ⟨n, b, ⟨hb, hL ▸ hF⟩, hL⟩

end Published2.Links.Skein
