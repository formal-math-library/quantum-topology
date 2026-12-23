/-
Legendrian curves are pushed to a page by a contact isotopy that rests near a part of this page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.FixedPoint
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SkeletonPosition
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.Push

/-!
# The push at rest near a part of the page

The push carries Legendrian curves near a page, after they have been moved off the skeleton of the
opposite page.  A compact set of the page stays in the page all the time, so it can be brought back.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.exists_push_resting`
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

/-- **Legendrian curves are pushed to a page** by a contact isotopy that rests near a given compact
set `A` of this page. -/
theorem BandedPlane.IsSlabChart.exists_push_resting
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
    (hη : 0 < η) {A : Set M} (hA : IsCompact A) (hAu : ∀ x ∈ A, u * bookFunction π T x = -1) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ᶠ x in 𝓝ˢ A, ∀ t, Φ t x = x) ∧
      ∀ k, ∀ s ∈ K, ‖u * bookFunction π T (Φ 1 (γ k s)) + 1‖ < η := by
  have hF : Continuous fun x => u * bookFunction π T x :=
    continuous_const.mul (contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ).continuous
  obtain ⟨Φ, hΦ, hΦA, -, hΦs⟩ := hW.exists_isContactIsotopy_resting hlam hα
    (P := {x | u * bookFunction π T x = 1}) (isClosed_eq hF continuous_const).isCompact huW hτ
    hA.isClosed (disjoint_left.2 fun x hx (h : u * bookFunction π T x = 1) => by
      norm_num [hAu x hx] at h) isOpen_univ (fun _ => mem_univ _) hγ
  obtain ⟨Θ, hΘ, ⟨h, m, f, hf, hΘf⟩, hanti, t₀, ht₀, hlt⟩ := hW.exists_push_isotopy hlam hB hα hα'
    hT hπ hpos hrot hu huW huτ
    (isCompact_iUnion fun k => hK.image ((Φ 1).continuous.comp (hγ k).contMDiff.continuous))
    (fun x hx h => by
      obtain ⟨k, s, -, rfl⟩ := mem_iUnion.1 hx
      exact hΦs k s h) hη
  -- the compact set stays in the page
  have hle : ∀ x, ‖u * bookFunction π T x‖ ≤ 1 := fun x => by
    rw [norm_mul, hu, one_mul]
    exact norm_bookFunction_le hB hπ x
  have hpage : ∀ t, 0 ≤ t → ∀ x ∈ A, u * bookFunction π T (Θ t x) = -1 := fun t ht x hx => by
    have h1 := hanti x ht
    simp only [hΘ.zero_apply, hAu x hx, Complex.neg_re, Complex.one_re] at h1
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) (hle (Θ t x))
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    have h3 : (u * bookFunction π T (Θ t x)).im = 0 := by nlinarith
    refine Complex.ext ?_ (h3.trans (by simp))
    rw [h3] at h2
    simp only [Complex.neg_re, Complex.one_re]
    nlinarith
  obtain ⟨Ψ, hΨ, hΨA, hΨO⟩ := hf.exists_resting hα hΘ hΘf ht₀
    (O := {x | ‖u * bookFunction π T x + 1‖ < η})
    (isOpen_lt (hF.add continuous_const).norm continuous_const) hA fun t ht x hx => by
      simpa [hpage t ht.1 x hx] using hη
  refine ⟨_, hΦ.trans hΨ, ?_, fun k s hs => hΨO _ (hlt _ (mem_iUnion.2 ⟨k, s, hs, rfl⟩))⟩
  filter_upwards [hΦA, hΨA] with x h1 h2 t
  exact (congrArg (Ψ t) (h1 t)).trans (h2 t)

end ContactClass
