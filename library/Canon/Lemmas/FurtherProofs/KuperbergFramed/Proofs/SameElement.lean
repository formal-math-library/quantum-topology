/-
One Heegaard diagram gives one endomorphism to homotopic framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingRotor
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanNumber
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PhaseClass
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PinnedValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Twists

/-!
# The endomorphism of a class of framings

A Heegaard diagram presents two homotopic framings. They differ by unit quaternions whose phases
have integral jumps along the circles. After twists along the discs and spirals at the base points
one framing has the phases of the other one, and a path of framings which keep their form on the
surface joins the two. The twists and spirals change the endomorphism and the number of the framing
by the same power, and homotopic framings have the same number. So the endomorphisms are the same.

## Main results

* `IsLooselyPresented.framingNumber_eq`: framings which agree on the surface have one number.
* `IsLooseElement.eq_of_framingHomotopic`: the endomorphisms of homotopic framings.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Manifold Manifold3.KKT
open scoped ContDiff Quaternion

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M}
  {χ : VecThree → M} {F F' G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Framings which agree on the surface** and near the singular point, and are presented by one
diagram, have the same number. -/
theorem IsLooselyPresented.framingNumber_eq (hF : IsLooselyPresented o F h α β χ)
    (hG : IsLooselyPresented o G h α β χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hGF : ∀ p, h p = 0 ∨ p ∈ startSet χ → G p = F p) {p q : ℝ} (hp : HasFramingNumber o F p)
    (hq : HasFramingNumber o G q) : p = q := by
  classical
  have hF₀ := hp.isFraming
  have hG₀ := hq.isFraming
  -- the framing which is `F` below the surface and `G` above it
  let A : M → EndThree := fun x => if h x ≤ 0 then 1 else frameRatio F G x
  have hone : ∀ x, G x = F x → frameRatio F G x = 1 := fun x hx => by
    ext1 v
    rw [frameRatio_apply, hx]
    exact (F x).symm_apply_apply v
  have hA : Continuous A := continuous_const.if_le (continuous_frameRatio_of_isFraming hF₀ hG₀)
    hh.continuous continuous_const fun x hx => (hone x (hGF x (.inl hx))).symm
  have hdet : ∀ x, 0 < (A x).det := fun x => by
    by_cases hx : h x ≤ 0
    · simp [A, hx, ContinuousLinearMap.det]
    · simpa only [A, hx, if_false] using det_frameRatio_pos (hF₀.2 x) (hG₀.2 x)
  have hE := isFraming_frameMul hF₀ hA hdet
  have hlow : ∀ x, h x ≤ 0 → frameMul F A x = F x := fun x hx => LinearEquiv.ext fun v => by
    rw [frameMul_apply F A (bijective_of_det_pos (hdet x))]
    simp [A, hx]
  have hupp : ∀ x, 0 ≤ h x → frameMul F A x = G x := fun x hx => by
    rcases hx.eq_or_lt with h0 | h0
    · rw [hlow x h0.ge, hGF x (.inl h0.symm)]
    · refine LinearEquiv.ext fun v => ?_
      rw [frameMul_apply F A (bijective_of_det_pos (hdet x))]
      simp only [A, not_le.2 h0, if_false, frameRatio_apply, LinearEquiv.apply_symm_apply]
  have hstart : ∀ x ∈ startSet χ, frameMul F A x = F x := fun x hx => by
    rcases le_total (h x) 0 with h0 | h0
    exacts [hlow x h0, (hupp x h0).trans (hGF x (.inr hx))]
  have hball : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ v ∈ startBall σ, χ v ∈ startSet χ := fun hσ v hv =>
    mem_image_of_mem χ (by
      rcases hσ with rfl | rfl
      exacts [.inl hv, .inr hv])
  obtain ⟨r, hr⟩ := exists_hasFramingNumber hE
  have h1 : p = r := hF.upper.framingNumber_eq (hG.upper.congr_side one_ne_zero hE
    (fun x hx => hupp x (by simpa using hx)) fun v hv => (hstart _ (hball (.inl rfl) v hv)).trans
      (hGF _ (.inr (hball (.inl rfl) v hv))).symm) (.inl rfl) hh hreg hF.chart
    (fun v hv j z => (hF.off v hv j z).2) (fun x hx => hlow x (by simpa using hx))
    (fun v hv => hstart _ (hball (.inl rfl) v hv)) hp hr
  have h2 : r = q := (hF.lower.congr_side (neg_ne_zero.2 one_ne_zero) hE
      (fun x hx => hlow x (by linarith))
      fun v hv => hstart _ (hball (.inr rfl) v hv)).framingNumber_eq
    hG.lower (.inr rfl) hh hreg hF.chart (fun v hv i z => (hF.off v hv i z).1)
    (fun x hx => (hupp x (by linarith)).symm)
    (fun v hv => (hGF _ (.inr (hball (.inr rfl) v hv))).trans
      (hstart _ (hball (.inr rfl) v hv)).symm) hr hq
  exact h1.trans h2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w w' : End (𝟙_ C)}

/-- **Homotopic framings presented by one diagram have one endomorphism.** -/
theorem IsLooseElement.eq_of_framingHomotopic (hF : IsLooseElement P o F h α β χ w)
    (hF' : IsLooseElement P o F' h α β χ w') (hFF' : FramingHomotopic o F F')
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) : w = w' := by
  obtain ⟨hL, θl, ϑl, ψl, θu, ϑu, ψu, hC, -⟩ := id hF
  have hD := hC.isHeegaardDiagram
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z =>
    le_antisymm (hD.lower_subset i ⟨z, rfl⟩).1 (hD.lower_subset i ⟨z, rfl⟩).2
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    le_antisymm (hD.upper_subset j ⟨z, rfl⟩).1 (hD.upper_subset j ⟨z, rfl⟩).2
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    exact hi (by rw [frameGradient, h0]; rfl)
  -- the quaternions from `F` to `F'`, and changes of `F` with the same jumps
  obtain ⟨a, b, hab, htw⟩ := exists_twists hF
  obtain ⟨f, G, hf, hf1, hfχ, hG, hFG⟩ := exists_rotor hL hF'.1 hFF' hC.contMDiff
    (fun i => (hα i).isEmbedding.continuous) fun j => (hβ j).isEmbedding.continuous
  obtain ⟨s, r, l, u, hj⟩ := exists_hasJumps hF hF' hα hβ hf hf1 hfχ hG hFG hab
  obtain ⟨p, hp⟩ := exists_hasFramingNumber hFF'.isFraming_left
  obtain ⟨T, F₁, e, hT, hT1, hTχ, hF₁, hTj, hw₁, hp₁⟩ := htw s r l u F w p hF hp
  have hq := hj.quotient hTj hT1 hF₁ hL hw₁.1 hC.contMDiff hF.gradVec_ne_zero
  simp only [sub_self] at hq
  have hGL := hFG.isLooselyPresented hF'.1
  obtain ⟨G', hG', hG'G⟩ := hq.exists_isPinnedHomotopic hC.contMDiff hreg hw₁.1 hGL
    (hT.star.mul hf) (fun x => by rw [map_mul, Quaternion.normSq_star, hT1, hf1, one_mul])
    (fun x hx => by rw [hTχ x hx, hfχ x hx, star_one, one_mul]) (fun x v => by
      rw [hG, hF₁, ← rotor_mul_apply, ← mul_assoc, Quaternion.self_mul_star, hT1,
        Quaternion.coe_one, one_mul])
  -- the path from `F'` to a framing which is `F₁` on the surface
  obtain ⟨F₂, hF₂, hF₂₁⟩ := hG'.symm.transfer (G := G) hFG.framingHomotopic.symm.isFraming_left hα0
    hβ0 fun x hx => (hG'G x hx).symm
  have hL₂ := (hFG.trans hF₂).isLooselyPresented hF'.1
  have hw := hF'.eq_of_isPinnedHomotopic
    (hw₁.congr_surface hL₂ fun x hx => hF₂₁ x (.inl hx)) (hFG.trans hF₂)
  have he : p + 4 * e = p := hw₁.1.framingNumber_eq hL₂ hC.contMDiff hreg hF₂₁ hp₁
    (hp.congr (hFF'.trans (hFG.trans hF₂).framingHomotopic))
  obtain rfl : e = 0 := by
    have : (e : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [hw, zpow_zero, Units.val_one, one_mul]

end FurtherProofs.KuperbergFramed
