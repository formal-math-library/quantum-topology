/-
Translations in time on the product ends of a framed four-manifold.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Translations in time on product ends

The frame on a product end does not change with the time.  So the translations in time are
identifications of open sets of the end.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_translation`: the translations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The translation on the cylinder. -/
private def shiftCylinder (N : Type*) [TopologicalSpace N] (s : ℝ) : ℝ × N ≃ₜ ℝ × N :=
  (Homeomorph.addRight s).prodCongr (Homeomorph.refl N)

/-- It is smooth. -/
private theorem contMDiff_shiftCylinder (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (shiftCylinder N s) :=
  (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd

/-- Its differential. -/
private theorem mfderiv_shiftCylinder (s : ℝ) (p : ℝ × N) (v : ℝ × E') :
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (shiftCylinder N s) p v = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + s) p.1 :=
    (differentiableAt_id.add_const s).mdifferentiableAt
  have h2 := mfderiv_prodMap h1 (mdifferentiableAt_id (I := J) (x := p.2))
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + s) p.1 = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact fderiv_id
  rw [h3, mfderiv_id] at h2
  exact congrArg (fun L : (ℝ × E') →L[ℝ] (ℝ × E') => L v) h2

/-- **The translations in time** on a product end are identifications. -/
theorem IsProductEnd.exists_translation (h : IsProductEnd G f e τ R j) (s : ℝ) :
    ∃ σ : OpenPartialHomeomorph M M, IsFrameIdentification e e σ ∧
      (∀ x, x ∈ σ.source ↔ 0 < τ x ∧ 0 < τ x + s) ∧
      ∀ p : ℝ × N, 0 < p.1 → 0 < p.1 + s → σ (j p) = j (p.1 + s, p.2) := by
  set T := shiftCylinder N s
  set σ : OpenPartialHomeomorph M M := j.symm.trans (T.toOpenPartialHomeomorph.trans j)
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ T := contMDiff_shiftCylinder s
  have hT' : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ T.symm :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have hsource : ∀ p : ℝ × N, p ∈ j.source ↔ 0 < p.1 := fun p => by simp [h.source_eq]
  have hσj : ∀ p : ℝ × N, 0 < p.1 → σ (j p) = j (T p) := fun p hp => by
    show j (T (j.symm (j p))) = _
    rw [j.left_inv ((hsource p).2 hp)]
  have hσs : ∀ x, x ∈ σ.source ↔ 0 < τ x ∧ 0 < τ x + s := fun x => by
    have h1 : x ∈ σ.source ↔ x ∈ j.target ∧ T (j.symm x) ∈ j.source := by
      simp [σ]
    rw [h1, h.target_eq, hsource]
    refine and_congr_right fun hx => ?_
    have h2 : x ∈ j.target := by rw [h.target_eq]; exact hx
    have h3 : 0 < (j.symm x).1 := (hsource _).1 (j.map_target h2)
    have h4 := h.height _ h3
    rw [j.right_inv h2] at h4
    rw [h4]
    rfl
  have h1 : ∀ x ∈ σ.source, x ∈ j.target ∧ T (j.symm x) ∈ j.source := fun x hx => by
    simpa [σ] using hx
  have h2 : ∀ x ∈ σ.target, x ∈ j.target ∧ T.symm (j.symm x) ∈ j.source := fun x hx => by
    simpa [σ] using hx
  have hσc : ContMDiffOn I I ∞ σ σ.source := h.contMDiffOn.comp (hT.comp_contMDiffOn
    (h.contMDiffOn_symm.mono fun x hx => (h1 x hx).1)) fun x hx => (h1 x hx).2
  refine ⟨σ, ⟨hσc, h.contMDiffOn.comp (hT'.comp_contMDiffOn
    (h.contMDiffOn_symm.mono fun x hx => (h2 x hx).1)) fun x hx => (h2 x hx).2, fun x hx i => ?_⟩,
    hσs, fun p hp _ => hσj p hp⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ j.source, j p = x :=
    ⟨j.symm x, j.map_target (h1 x hx).1, j.right_inv (h1 x hx).1⟩
  have hp1 := (hsource p).1 hp
  have hp2 : 0 < (T p).1 := by
    have h3 := ((hσs _).1 hx).2
    rw [h.height p hp1] at h3
    exact h3
  have h3 : σ ∘ j =ᶠ[𝓝 p] j ∘ T := by
    filter_upwards [j.open_source.mem_nhds hp] with q hq
    exact hσj q ((hsource q).1 hq)
  have h4 := mfderiv_comp p
    ((hσc.contMDiffAt (σ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    ((h.contMDiffAt hp1).mdifferentiableAt (by simp))
  rw [h3.mfderiv_eq, mfderiv_comp p ((h.contMDiffAt hp2).mdifferentiableAt (by simp))
    (hT.mdifferentiableAt (by simp))] at h4
  have h5 : mfderiv I I σ (j p) (mfderiv (𝓘(ℝ, ℝ).prod J) I j p (turnedFrame f R i p)) =
      mfderiv (𝓘(ℝ, ℝ).prod J) I j (T p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) T p (turnedFrame f R i p)) :=
    (congrArg (fun L : (ℝ × E') →L[ℝ] E => L (turnedFrame f R i p)) h4).symm
  have h6 : (e i (j (T p)) : E) = e i (σ (j p)) := by rw [hσj p hp1]
  exact (congrArg (mfderiv I I σ (j p)) (h.mfderiv_turnedFrame hp1 i)).symm.trans (h5.trans
    ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I j (T p)) (mfderiv_shiftCylinder s p _)).trans
      ((h.mfderiv_turnedFrame hp2 i).trans h6)))

end FurtherProofs.PropertyP
