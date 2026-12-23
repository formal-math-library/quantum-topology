/-
The signs of framed links under embeddings, and the spin structure that gives them.
-/
import Canon.Lemmas.Links2.SpinSign.ConnectedSign

/-!
# The sign of a framed link for a spin structure

The signs of framed links for a spin structure are carried along by embeddings, and they determine
the spin structure.

## Main statements

* `Published2.SkeinSign.isSpinSign_push`: signs under embeddings.
* `Published2.SkeinSign.eq_of_spinSign_eq`: a spin structure is determined by the signs of framed
  links.
-/

open scoped Manifold ContDiff
open Module Manifold FundamentalGroup
open Published2.Links.FrameSign FurtherNotions.SpinSurface

noncomputable section

namespace Published2.SkeinSign

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}

/-- **Signs under embeddings.** An embedding that preserves the orientation and pulls the spin
structure `τ` back to `σ` preserves the signs of framed links. -/
theorem isSpinSign_push {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [ConnectedSpace N]
    {oN : Manifold.Orientation I' N} {q₀ : OrientedFrameBundle oN} {σ : SpinStructureB o p₀}
    {τ : SpinStructureB oN q₀} {f : M → N} (hf : o.Preserves oN f) (hinj : Function.Injective f)
    (hc : ContMDiff I I' ∞ f)
    (hσ : IsLoopPullback (OrientedFrameBundle.push hf (hc.of_le (by simp))) σ.1 τ.1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} {ε : ℤˣ} (hε : IsSpinSign σ b ε) :
    IsSpinSign τ (fun i q => f (b i q)) ε := by
  obtain ⟨hb, h, φ, g, hφ, hg, rfl⟩ := hε
  have := pathConnectedSpace_frames q₀
  choose g' hg' using fun i => exists_representsLoop q₀
    ((OrientedFrameBundle.push hf (hc.of_le (by simp))).comp (φ i))
  have key (i) (t : ℝ) (v : ℝ × ℝ) :
      tangentMap I I' f ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) v⟩ =
        ⟨f (b i (t, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I' (fun q => f (b i q)) (t, 0) v⟩ :=
    congrArg (Bundle.TotalSpace.mk (f (b i (t, 0)))) (DFunLike.congr_fun
      (mfderiv_comp (t, 0) (hc.mdifferentiableAt (by simp))
        ((hb.1 i).mdifferentiableAt (by simp))) v).symm
  exact ⟨hb.comp_of_preserves hc hinj hf, h, _, g', fun i t =>
    ⟨(congrArg _ (hφ i t).1).trans (key i t _), (congrArg _ (hφ i t).2).trans (key i t _)⟩, hg',
    Finset.prod_congr rfl fun i _ => congrArg Neg.neg (hσ (φ i) (g i) (g' i) (hg i) (hg' i))⟩

/-- A spin structure is determined by the signs of the framed links. -/
theorem eq_of_spinSign_eq [T2Space M] (h : 3 = finrank ℝ E) {σ σ' : SpinStructureB o p₀}
    (hσ : ∀ L : Skein.FramedLink I M, spinSign σ L = spinSign σ' L) : σ = σ' := by
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq σ σ'
  have h1 : α = 1 := MonoidHom.ext fun g => by
    obtain ⟨L, c, ⟨b, hb, hL, hc⟩, hg⟩ := Skein.Homotopy.exists_hasCores_representsLoop (I := I)
      h.symm _ fun _ : Fin 1 => g
    have h2 := (isSpinSign_twist_iff α hL _).1 (isSpinSign_spinSign (σ := σ.twist α) h hb hL)
    rw [isSpinSign_iff_eq_spinSign h hb hL, ← hσ, mul_eq_left,
      Skein.FramedLink.HasCores.characterValue_eq ⟨b, hb, hL, hc⟩ hg, Fin.prod_univ_one] at h2
    exact h2
  rw [h1]
  exact Subtype.ext (MonoidHom.ext fun g => (mul_one (σ.1 g)).symm)

end Published2.SkeinSign

end
