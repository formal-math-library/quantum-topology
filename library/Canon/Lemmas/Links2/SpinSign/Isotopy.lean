/-
Isotopic framed links in a spin 3-manifold have the same sign.
-/
import Canon.Lemmas.Links2.SpinSign.LinkSign

/-!
# The sign of a framed link is an isotopy invariant

A band that moves stays in a parallelizable open subset for a short time, so its sign is locally
constant.

## Main result

* `Manifold.RigidSpinStructure.sign_eq_of_isotopic`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RigidSpinStructure

open Published2.Links.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {σ : RigidSpinStructure o}

/-- The sign of a framed knot does not change when its band moves. -/
theorem isLinkSign_of_family (h : 3 = finrank ℝ E) {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsBandFamily I fun _ : Fin 1 => F u) {ε : ℤˣ}
    (h0 : σ.IsLinkSign (fun _ : Fin 1 => F 0) ε) : σ.IsLinkSign (fun _ : Fin 1 => F 1) ε := by
  let K (u : Icc (0 : ℝ) 1) : Skein.FramedLink I M :=
    ⟨Skein.bandSet fun _ : Fin 1 => F u, 1, _, hb u u.2, rfl⟩
  have hK : ∀ (u : Icc (0 : ℝ) 1) ε, σ.IsLinkSign (fun _ : Fin 1 => F u) ε ↔
      ε = σ.sign (K u) := fun u => isLinkSign_iff_eq_sign h (hb u u.2) rfl
  have hc : IsLocallyConstant fun u => σ.sign (K u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    obtain ⟨V, τ, hV, _, hτ⟩ := exists_opens_band o h (hb u₀ u₀.2)
    obtain ⟨s, hs, hiso, -⟩ := exists_sign_opens σ hτ h
    -- the band stays in the open subset for a short time
    have hev : ∀ᶠ u in 𝓝 (u₀ : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F u y ∈ V :=
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy =>
        hF.continuous.continuousAt.preimage_mem_nhds
          (V.isOpen.mem_nhds (hV y.1 y.2 (abs_le.2 hy.2)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (u₀ : ℝ) hδ)] with u hu
    let f (w : ℝ) : ℝ := u₀ + w * (u - u₀)
    have hf : ∀ w ∈ Icc (0 : ℝ) 1, f w ∈ Icc (0 : ℝ) 1 ∧ dist (f w) u₀ < δ := fun w hw => by
      refine ⟨(convex_Icc (0 : ℝ) 1).add_smul_sub_mem u₀.2 u.2 hw, lt_of_le_of_lt ?_ hu⟩
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hw.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hw.2
    have hfc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (f q.1, q.2) :=
      ContDiff.contMDiff (by simp only [f]; fun_prop)
    obtain ⟨G, hG, hGb, hG0, hG1⟩ := Skein.exists_bands_opens_of_family (I := I) (U := V)
      (F := fun w (_ : Fin 1) => F (f w)) (fun _ => hF.comp hfc)
      (fun w hw => hb _ (hf w hw).1) (fun w hw _ s t ht => by
        have h1 := (hb _ (hf w hw).1).apply_add_int 0 (Int.fract s) t ⌊s⌋
        rw [Int.fract_add_floor] at h1
        rw [h1]
        exact hball (hf w hw).2 (Int.fract s, t)
          ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩)
    let L (w : ℝ) : Skein.FramedLink I V := ⟨Skein.bandSet (G w), 1, _, hGb w, rfl⟩
    have h1 := hiso (L 0) (L 1)
      (Skein.FramedLink.BandIsotopic.isotopic ⟨1, G, hG, fun u _ => hGb u, rfl, rfl⟩)
    have h2 : f 0 = u₀ := by simp [f]
    have h3 : f 1 = u := by simp [f]
    simp only [h2] at hG0
    simp only [h3] at hG1
    rw [sign_eq_of_forall h hs (K := K u₀) (L := L 0) (Skein.image_val_bandSet hG0),
      sign_eq_of_forall h hs (K := K u) (L := L 1) (Skein.image_val_bandSet hG1)]
    exact h1.symm
  have h1 := hc.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩
  rw [(hK ⟨0, by simp⟩ ε).1 h0, h1]
  exact (hK ⟨1, by simp⟩ _).2 rfl

/-- **Isotopic framed links have the same sign.** -/
theorem sign_eq_of_isotopic (h : 3 = finrank ℝ E) {L L' : Skein.FramedLink I M}
    (hL : L.IsotopicB L') : σ.sign L = σ.sign L' := by
  induction hL with
  | rel L L' hL =>
    obtain ⟨n, F, hF, hb, h0, h1⟩ := hL
    have hb0 := hb 0 (left_mem_Icc.2 zero_le_one)
    have hb1 := hb 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨e, he, hprod⟩ := (isLinkSign_iff_exists_prod h hb0 _).1
      (isLinkSign_sign (σ := σ) h hb0 h0)
    exact (isLinkSign_iff_eq_sign h hb1 h1 _).1 ((isLinkSign_iff_exists_prod h hb1 _).2
      ⟨e, fun i => isLinkSign_of_family h (F := fun u => F u i) (hF i)
        (fun u hu => (hb u hu).reindex (Function.injective_of_subsingleton fun _ => i)) (he i),
        hprod⟩)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Manifold.RigidSpinStructure
