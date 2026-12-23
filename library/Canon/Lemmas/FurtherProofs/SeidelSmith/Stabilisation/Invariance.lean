import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.JoinedImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisedLoop

/-!
# Symplectic Khovanov cohomology by pairs over other points

Let the Lagrangian submanifold of data for a braid be joined to two submanifolds of another fibre,
along paths that differ by the loop of the data.  Then the Floer cohomology of the pair is the
symplectic Khovanov cohomology of the braid.

## Main results

* `SeidelSmith.nonempty_cohomology_equiv_of_joinedAlong`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport HeegaardFloer
open scoped ContDiff Manifold

namespace SeidelSmith

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}

open CategoryTheory in
/-- **Cohomology by a pair over other points.** -/
theorem nonempty_cohomology_equiv_of_joinedAlong (hm : 1 ≤ m) {β : BraidGroup m}
    (D : InvariantData m β) {p : Path x x} (hp : HasTrace D.loop p) {p₀ p₁ : Path x y}
    (H : (p.trans p₀).Homotopic p₁) {K₀ K₁ : Set (Slice m)} {a₀ a₁ : Slice m → ℝ}
    (h₀ : JoinedAlong p₀ D.lagrangian D.grading K₀ a₀)
    (h₁ : JoinedAlong p₁ D.lagrangian D.grading K₁ a₁)
    (ht : ∀ y ∈ K₀ ∩ K₁, tangent K₀ y ⊓ tangent K₁ y = ⊥) {ν : Fin (2 * m) → ℂ}
    (hν : IsConfigurationOf ν y) {X : Type} [TopologicalSpace X] [ChartedSpace (Fin (2 * m) → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ X] {ι : X → Slice m}
    (hι : IsKahlerEmbedding (d := 2 * m) ι) (hr : range ι = fibre m ν) {C : Set X}
    (hC : IsCompact C) {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X} (hJ : IsTamedStructure ι C J)
    (hreg : IsRegularFor J (ι ⁻¹' K₀) (ι ⁻¹' K₁)) {deg : X → ℤ}
    (hdeg : ∀ q, ι q ∈ K₀ ∩ K₁ → HasMaslovDegree (fibre m ν) (ι q) (tangent K₀ (ι q)) (a₀ (ι q))
      (tangent K₁ (ι q)) (a₁ (ι q)) (deg q)) (k : ℤ) :
    Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2]
      DiscCohomology J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg k) := by
  obtain ⟨c, q, hc, hq, hqp, h₀⟩ := h₀
  have hq' : q.Homotopic (p.symm.trans p₁) := by
    let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk p
    let P₀ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p₀
    let P₁ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p₁
    have h : P ≫ P₀ = P₁ := Path.Homotopic.Quotient.eq.2 H
    have h' : P₀ = Groupoid.inv P ≫ P₁ := by simp [← h]
    exact hqp.trans (Path.Homotopic.Quotient.eq.1 h')
  have h₂ := ((joinedAlong_image hm D hp).symm.trans h₁).areJoined hm hc hq hq'
  have hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r) := fun r hr => (hq ⟨r, hr⟩).1
  have hl : ∀ r, fibre m (c r) = level (fibreEquation m) (c r) := fun r =>
    (level_fibreEquation hm _).symm
  have hx : IsConfigurationOf (fun k => (D.points k : ℂ)) x := by
    simpa [D.isBraidLoop.1.2.1] using hp 0
  have hx' : IsConfigurationOf (c 0) x := by simpa using hq 0
  have hy : IsConfigurationOf (c 1) y := by simpa using hq 1
  have e0 : level (fibreEquation m) (c 0) = fibre m fun k => (D.points k : ℂ) :=
    (level_fibreEquation hm _).trans
      (fibre_eq_of_range_eq hx.1 hx'.1 (range_eq_of_isConfigurationOf hx' hx))
  have e1 : fibre m ν = level (fibreEquation m) (c 1) :=
    (fibre_eq_of_range_eq hy.1 hν.1 (range_eq_of_isConfigurationOf hν hy)).trans
      (level_fibreEquation hm _).symm
  simp only [hl] at h₀ h₂
  exact IsRegularPair.nonempty_cohomology_equiv (isTameFamily_fibreEquation hm)
    (isVolumeFamily_fibreEquation hm) (finrank_slice_eq_add m) hc hi h₀ h₂ e0 D.floer
    ⟨hι, hr.trans e1, ⟨C, hC, hJ⟩, ht, hreg, fun q h₀ h₁ => e1 ▸ hdeg q ⟨h₀, h₁⟩⟩ k

end SeidelSmith
