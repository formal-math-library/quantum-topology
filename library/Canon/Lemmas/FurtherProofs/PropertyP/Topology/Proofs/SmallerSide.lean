/-
A map that turns outside a side turns outside slightly smaller sides.
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Motion
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Smaller sides

A map to the circle that turns outside a side turns outside all slightly smaller sides, and these
have copies of the same pieces.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.surjective_mfderiv`
* `FurtherProofs.PropertyP.TurnsOutside.exists_sub`
* `FurtherProofs.PropertyP.TurnsOutside.exists_diffeomorph_sub`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E : N → ℂ}

/-- Where the map is `-1` on the edge, it is transverse to the edge. -/
theorem TurnsOutside.surjective_mfderiv (H : TurnsOutside h E) {x : N} (hx : h x = 0)
    (h1 : (E x).im = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, (E y).im)) x) := by
  obtain ⟨v, hv, hvh⟩ := H.exists_turn x hx.le
  refine surjective_mfderiv_pair (H.isCompactSide.contMDiff.mdifferentiableAt (by simp))
    ((Complex.imCLM.contDiff.contMDiff.comp H.contMDiff).mdifferentiableAt (by simp))
    (H.isCompactSide.regular x hx) (v := v) ((hvh hx).trans h1) fun h2 => ?_
  have h3 : rateAlong (fun _ => v) (fun y => (E y).im) x = 0 := h2
  rw [turnRate, h3, h1] at hv
  simp at hv

/-- The level `-1` comes from outside to the edge. -/
theorem TurnsOutside.mem_closure_level [IsManifold (𝓡 3) ∞ N] (H : TurnsOutside h E) {x : N}
    (hx : h x = 0) (h1 : E x = -1) : x ∈ closure {y | h y < 0 ∧ E y = -1} := by
  have hh := H.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp H.contMDiff
  have h2 := Manifold.map_nhds_eq_of_surjective_mfderiv (I := 𝓡 3) (J := 𝓘(ℝ, ℝ × ℝ))
    (((hh x).prodMk_space (him x)).of_le (by simp))
    (H.surjective_mfderiv hx (by simp [h1])) BoundarylessManifold.isInteriorPoint
  have h3 : ∃ᶠ p : ℝ × ℝ in 𝓝 (h x, (E x).im), p.1 < 0 ∧ p.2 = 0 := by
    rw [hx, h1, Complex.neg_im, Complex.one_im, neg_zero]
    exact Tendsto.frequently (f := fun s : ℝ => (s, (0 : ℝ))) (l₁ := 𝓝[<] 0)
      ((Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left inf_le_left)
      (eventually_mem_nhdsWithin.mono fun s hs => ⟨hs, rfl⟩ : ∀ᶠ s in 𝓝[<] (0 : ℝ), _).frequently
  rw [← h2, frequently_map] at h3
  refine mem_closure_iff_frequently.2 ((h3.and_eventually
    ((isOpen_lt (Complex.continuous_re.comp H.contMDiff.continuous) continuous_const).mem_nhds
      (H.re_neg x hx.ge))).mono fun y hy => ⟨hy.1.1, ?_⟩)
  exact (eq_neg_one_iff (H.norm_eq_one y) hy.2).2 hy.1.2

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- **Smaller sides.** -/
theorem TurnsOutside.exists_sub (H : TurnsOutside h E) :
    ∃ d > 0, ∀ t ∈ Icc 0 d, TurnsOutside (fun x => h x - t) E := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨V, d₁, hd₁, -, hV⟩ := H.exists_field
  obtain ⟨d₂, hd₂, h2⟩ := exists_subset_of_le (f := fun x => |h x|) hh.continuous.abs
    (Manifold.isOpen_setOf_mfderiv_ne_zero hh) fun x hx =>
      H.isCompactSide.regular x (abs_nonpos_iff.1 hx)
  have hd : ∀ (t : ℝ) (x : N), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => h y - t) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x := fun t x => by
    refine (mfderiv_sub (hh.mdifferentiableAt (by simp)) mdifferentiableAt_const).trans ?_
    rw [mfderiv_const]
    exact sub_zero _
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun t ht => ⟨⟨hh.sub contMDiff_const, fun x hx => ?_, ?_⟩,
    H.contMDiff, H.norm_eq_one, fun x hx => H.re_neg x ?_, fun x hx => ⟨V x, ?_, fun h0 => ?_⟩⟩⟩
  · rw [hd]
    exact h2 x (by
      rw [sub_eq_zero.1 hx, abs_of_nonneg ht.1]
      exact ht.2.trans (min_le_right _ _))
  · exact (isClosed_le continuous_const (hh.continuous.sub continuous_const)).isCompact
  · exact ht.1.trans (sub_nonneg.1 hx)
  · exact (hV x).1 (((sub_nonpos.1 hx).trans ht.2).trans (min_le_left d₁ d₂))
  · rw [rateAlong, hd]
    exact (hV x).2 (by
      rw [sub_eq_zero.1 h0, abs_of_nonneg ht.1]
      exact ht.2.trans (min_le_left _ _))

/-- **Smaller sides have the same copies.** A diffeomorphism carries the side and the signs on its
edge to those of a smaller side and moves each point of the side in the side. -/
theorem TurnsOutside.exists_diffeomorph_sub (H : TurnsOutside h E) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, TurnsOutside (fun x => h x - d) E ∧ ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      (∀ x, 0 ≤ h (e x) - d ↔ 0 ≤ h x) ∧
      (∀ x, h x = 0 → ∃ r > 0, (E (e x)).im = r * (E x).im) ∧
      ∀ x, 0 ≤ h x → JoinedIn {y | 0 ≤ h y} x (e x) := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨d₀, hd₀, hT⟩ := H.exists_sub
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  have hd' : ∀ t ∈ Icc (0 : ℝ) 1, TurnsOutside (fun x => h x - t * d) E := fun t ht =>
    hT _ ⟨mul_nonneg ht.1 hd.1.le, (mul_le_of_le_one_left hd.1.le ht.2).trans hd.2⟩
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp H.contMDiff
  obtain ⟨e, hec, he0, he⟩ := exists_motion_of_sides (H := fun t x => h x - t * d)
    (S := fun _ x => (E x).im)
    ((hh.comp contMDiff_snd).sub (contMDiff_fst.mul contMDiff_const)) (him.comp contMDiff_snd)
    (fun t ht => (hd' t ht).isCompactSide) fun t ht x hx h1 => (hd' t ht).surjective_mfderiv hx h1
  have h1 := he 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul, zero_mul, sub_zero] at h1
  refine ⟨hT d ⟨hd.1.le, hd.2⟩, e 1, fun x => (h1 x).1, fun x hx =>
    exists_pos_mul_iff.2 ((h1 x).2.2 hx), fun x hx => ?_⟩
  refine JoinedIn.ofLine (f := fun t => e t x)
    (hec.comp (continuous_id.prodMk continuous_const)).continuousOn (he0 x) rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  have h2 := ((he t ht x).1.2 (by simpa using hx))
  show 0 ≤ h (e t x)
  exact (mul_nonneg ht.1 hd.1.le).trans (sub_nonneg.1 h2)

end FurtherProofs.PropertyP

end
