/-
Legendrian curves are pushed to a page by a contact isotopy that fixes a point of this page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PushResting

/-!
# The push with a fixed point

The push at rest near a compact set of the page, for a set with one point.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.exists_push_fixing`
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {T : Knot.Tube L} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M}
  {τ : M → ℝ} {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {q : M → Y}

/-- **Legendrian curves are pushed to a page** by a contact isotopy that fixes a given point `w` of
this page. -/
theorem BandedPlane.IsSlabChart.exists_push_fixing
    (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam)
    (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (huW : ∀ x, u * bookFunction π T x = 1 → x ∈ W)
    (huτ : ∀ x, u * bookFunction π T x = 1 → ∀ v : TangentSpace (𝓡 3) x,
      (u * dC (bookFunction π T) x v).im = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v))
    {c : ℝ} (hτ : ∀ x, u * bookFunction π T x = 1 → τ x = c) {κ : Type*} [Finite κ]
    {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k)) {K : Set ℝ} (hK : IsCompact K) {η : ℝ}
    (hη : 0 < η) {w : M} (hw : u * bookFunction π T w = -1) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ t, Φ t w = w) ∧
      ∀ k, ∀ s ∈ K, ‖u * bookFunction π T (Φ 1 (γ k s)) + 1‖ < η := by
  obtain ⟨Φ, hΦ, h1, h2⟩ := hW.exists_push_resting hlam hB hα hα' hT hπ hpos hrot hu huW huτ hτ hγ
    hK hη isCompact_singleton (A := {w}) (by rintro _ rfl; exact hw)
  exact ⟨Φ, hΦ, (eventually_nhdsSet_iff_forall.1 h1 w rfl).self_of_nhds, h2⟩

end ContactClass
