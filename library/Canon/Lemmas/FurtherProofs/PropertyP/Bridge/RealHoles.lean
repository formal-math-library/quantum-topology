/-
Invisible holes which are given by real functions at one time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MoveHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRegular

/-!
# Holes given by real functions

The holes of a cylinder may all be at one time, along the zeros of a real function.  If the function
is moved so that zero remains a regular value, then invisible holes remain invisible.  Also, holes
are invisible if those over a smaller region are.

## Main definition

* `FurtherProofs.PropertyP.HoledCylinder.within`: the cylinder over a smaller region.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsInvisible.of_within`
* `FurtherProofs.PropertyP.HoledCylinder.IsInvisible.of_realPath`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.HoledCylinder

variable {n : Counting} {C : HoledCylinder}

/-- The cylinder with holes over a smaller region. -/
def within (C : HoledCylinder) (R : TopologicalSpace.Opens (ℝ × C)) (hR : R ≤ C.region) :
    HoledCylinder :=
  { C with
    region := R
    contMDiffOn_hole := C.contMDiffOn_hole.mono hR }

/-- Holes are invisible if those over a smaller region are. -/
theorem IsInvisible.of_within {R : TopologicalSpace.Opens (ℝ × C)} {hR : R ≤ C.region}
    {K K' : Set (ℝ × C)} (h : (C.within R hR).IsInvisible n K) (hK : K ⊆ K') :
    C.IsInvisible n K' := by
  intro v hv hv1 X j hj hX l hl hlj
  obtain ⟨m, hmb, hm, hmv⟩ := C.isLabelling.exists_inclusion (C.within R hR).isLabelling
    (fun p hp => ⟨hR hp.1, hp.2⟩) finrank_cylinder
    (InstantonFloer.isLocalFrameOn_cylinderFrame C.isLocalFrameOn) fun p => v p.2
  refine h hv hv1 ⟨hj.isPart.comp hm, hj.carriesField.comp hmv hj.isPart hm⟩ hX l hl fun p hp =>
    (hlj p hp).mono_right ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨m x, (congrArg (· ∈ K') (hmb x)).mpr (hK hx), rfl⟩

/-- **Holes along the zeros of a real function** at one time are moved with the function, and they
remain invisible. -/
theorem IsInvisible.of_realPath {κ : ℂ × ℝ → C} {D K : Set (ℂ × ℝ)} {t₀ δ : ℝ} {r F F' : ℝ × C → ℂ}
    {f f' : ℂ × ℝ → ℝ} (hD : IsOpen D)
    (hκ : ∀ q ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ q)
    (hC : (C.region : Set (ℝ × C)) = Ioo (t₀ - δ) (t₀ + δ) ×ˢ (κ '' D)) (hδ : 0 < δ)
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r C.region) (hr0 : ∀ p ∈ C.region, r p ≠ 0)
    (hf : ContDiffOn ℝ ∞ f D) (hf' : ContDiffOn ℝ ∞ f' D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, (1 - u) * f q + u * f' q = 0 →
      fderiv ℝ (fun q => (1 - u) * f q + u * f' q) q ≠ 0)
    (hoff : ∀ q ∈ D, κ q ∉ κ '' K → f' q = f q ∨ 0 < f q * f' q)
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region)
    (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region)
    (hFf : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ q ∈ D,
      F (s, κ q) = r (s, κ q) * ((s - t₀ : ℝ) + f q * Complex.I) ∧
        F' (s, κ q) = r (s, κ q) * ((s - t₀ : ℝ) + f' q * Complex.I))
    {U : Set (ℝ × C)} (hU : U = C.region) (h : (C.withHole F' hF').IsInvisible n U) :
    (C.withHole F hF).IsInvisible n U := by
  subst hU
  -- the path
  set W : ℝ × (ℝ × C) → ℂ := fun p => p.1 * F p.2 + (1 - p.1) * F' p.2
  have hW0 : (fun p => W (0, p)) = F' := funext fun p => by simp [W]
  have hW1 : (fun p => W (1, p)) = F := funext fun p => by simp [W]
  have hWf : ∀ u : ℝ, ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ q ∈ D, W (u, s, κ q) =
      r (s, κ q) * ((s - t₀ : ℝ) + (u * f q + (1 - u) * f' q : ℝ) * Complex.I) :=
    fun u s hs q hq => by
      simp only [W, hFf s hs q hq]
      push_cast
      ring
  have hmem : ∀ {s : ℝ} {q}, s ∈ Ioo (t₀ - δ) (t₀ + δ) → q ∈ D → (s, κ q) ∈ C.region :=
    fun hs hq => hC.symm.subset ⟨hs, mem_image_of_mem κ hq⟩
  have hW' : ∀ {u s : ℝ} {q}, s ∈ Ioo (t₀ - δ) (t₀ + δ) → q ∈ D → W (u, s, κ q) = 0 →
      s = t₀ ∧ u * f q + (1 - u) * f' q = 0 := fun {u s q} hs hq h0 => by
    rw [hWf u s hs q hq] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left (hr0 _ (hmem hs hq))
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨by linarith, h3⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have key : ∀ {G₀ G₁ : ℝ × C → ℂ} {h₀ h₁} {U : Set (ℝ × C)}, G₀ = G₁ →
      (C.withHole G₀ h₀).IsInvisible n U → (C.withHole G₁ h₁).IsInvisible n U := by
    rintro G₀ _ h₀ h₁ U rfl
    exact id
  refine key hW1 (IsInvisible.of_path (F := W) (K := {t₀} ×ˢ (κ '' K)) ?_ (hW0 ▸ hF') (hW1 ▸ hF)
    ?_ C.region.isOpen ?_ subset_rfl ?_ ?_ (key hW0.symm h))
  · have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × (ℝ × C) => (p.1 : ℂ)) (univ ×ˢ (C.region : Set (ℝ × C))) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_fst
    exact (contMDiffOn_complex_mul h1 (hF.comp contMDiffOn_snd fun p hp => hp.2)).add
      (contMDiffOn_complex_mul (contMDiffOn_const.sub h1)
        (hF'.comp contMDiffOn_snd fun p hp => hp.2))
  · exact isCompact_singleton.prod (hK.image_of_continuousOn fun q hq =>
      (hκ q (hKD hq)).contMDiffAt.continuousAt.continuousWithinAt)
  · rw [hC]
    exact prod_mono (singleton_subset_iff.2 ht₀) (image_mono hKD)
  · rintro u hu ⟨s, _⟩ ⟨hs, q, hq, rfl⟩ h0
    obtain rfl : s = t₀ := hs
    have hqD := hKD hq
    have hp := C.region.isOpen.mem_nhds (hmem ht₀ hqD)
    set g : ℂ × ℝ → ℝ := fun q => u * f q + (1 - u) * f' q
    have hg0 : g q = 0 := (hW' ht₀ hqD h0).2
    have hgd : DifferentiableAt ℝ g q :=
      (((hf.contDiffAt (hD.mem_nhds hqD)).differentiableAt (by simp)).const_mul u).add
        (((hf'.contDiffAt (hD.mem_nhds hqD)).differentiableAt (by simp)).const_mul (1 - u))
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g q v ≠ 0 := by
      have h1 := hreg (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩ q hq (by rwa [sub_sub_cancel])
      simp only [sub_sub_cancel] at h1
      by_contra! h2
      exact h1 (ContinuousLinearMap.ext h2)
    have hWd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => W (u, p)) (s, κ q) :=
      (((contMDiffOn_complex_mul (contMDiffOn_const (c := (u : ℂ))) hF).add
        (contMDiffOn_complex_mul (contMDiffOn_const (c := (1 - u : ℂ))) hF')).contMDiffAt
          hp).mdifferentiableAt (by simp)
    have hrd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) r (s, κ q) :=
      (hr.contMDiffAt hp).mdifferentiableAt (by simp)
    -- the directions of the time and of the three-manifold
    obtain ⟨u₁, h1⟩ := exists_mfderiv_eq (I := 𝓘(ℝ)) (F := fun p => W (u, p)) (P := r)
      (G := fun x : ℝ => (s + x, κ q)) (α := fun x => x) (k := fun x : ℝ => (x : ℂ)) (m := 0)
      (by rw [add_zero]) hWd hrd
      ((differentiableAt_id.const_add _).mdifferentiableAt.prodMk mdifferentiableAt_const)
      mdifferentiableAt_id rfl Complex.ofRealCLM.hasDerivAt Complex.ofReal_zero (by
        filter_upwards [(continuous_const_add s).continuousAt.eventually
          (isOpen_Ioo.mem_nhds (by simpa using hδ : s + 0 ∈ Ioo (s - δ) (s + δ)))] with x hx
        rw [hWf u _ hx q hqD, add_sub_cancel_left]
        simp [show u * f q + (1 - u) * f' q = 0 from hg0])
      (v := (1 : ℝ)) (a := 1) (by rw [mfderiv_eq_fderiv, fderiv_fun_id]; rfl)
    obtain ⟨u₂, h2⟩ := exists_mfderiv_eq (I := 𝓘(ℝ, ℂ × ℝ)) (F := fun p => W (u, p)) (P := r)
      (G := fun q => (s, κ q)) (α := g) (k := fun x : ℝ => (x * Complex.I)) (m := q)
      (w := Complex.I) rfl hWd hrd
      (mdifferentiableAt_const.prodMk ((hκ q hqD).contMDiffAt.mdifferentiableAt (by simp)))
      hgd.mdifferentiableAt hg0 (by simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
      (by simp) (by
        filter_upwards [hD.mem_nhds hqD] with q' hq'
        rw [hWf u s ht₀ q' hq', sub_self, Complex.ofReal_zero, zero_add])
      (v := v) (a := fderiv ℝ g q v) (by rw [mfderiv_eq_fderiv]; rfl)
    refine surjective_of_im_ne_zero
      (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => W (u, p)) (s, κ q)).toLinearMap
        (u := u₁) (v := u₂) ?_
    have h3 : (((1 : ℝ) • (r (s, κ q) * 1)) *
        conj (fderiv ℝ g q v • (r (s, κ q) * Complex.I))).im ≠ 0 := by
      have h4 := Complex.normSq_pos.2 (hr0 _ (hmem ht₀ hqD))
      rw [Complex.normSq_apply] at h4
      simp only [one_smul, mul_one, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h5 : ∀ z : ℂ, (z * (fderiv ℝ g q v * (conj z * -Complex.I))).im =
          -fderiv ℝ g q v * (z.re * z.re + z.im * z.im) := fun z => by
        simp
        ring
      rw [h5]
      exact mul_ne_zero (neg_ne_zero.2 hv) h4.ne'
    convert h3 using 3
    · exact h1
    · exact congrArg _ h2
  · rintro ⟨s, y⟩ hp hpK u hu u' hu' h0
    obtain ⟨hs, q, hq, rfl⟩ := hC.subset hp
    obtain ⟨rfl, h1⟩ := hW' hs hq h0
    rw [hWf u' s hs q hq, sub_self, Complex.ofReal_zero, zero_add]
    rcases hoff q hq (fun h => hpK ⟨rfl, h⟩) with h2 | h2
    · rw [h2, ← add_mul, add_sub_cancel, one_mul] at h1 ⊢
      simp [h1]
    · have h3 : 0 < f q ^ 2 := by
        have : f q ≠ 0 := left_ne_zero_of_mul h2.ne'
        positivity
      have h4 : f q * (u * f q + (1 - u) * f' q) = 0 := by rw [h1, mul_zero]
      rcases hu.2.eq_or_lt with rfl | h5
      · nlinarith
      · nlinarith [mul_pos (sub_pos.2 h5) h2, mul_nonneg hu.1 h3.le]

end FurtherProofs.PropertyP.HoledCylinder
