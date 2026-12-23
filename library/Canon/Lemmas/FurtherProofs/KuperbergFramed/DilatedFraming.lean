/-
A framing which is stretched near the start of a fan.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceFixed
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Dilation

/-!
# Stretched framings

When a ball around the singular point of the combing is stretched, the framing does not keep its
form there.  It does if every point around the ball is carried only until it leaves the ball.

## Main results

* `FurtherProofs.KuperbergFramed.isSideHomotopic_dilation`: the framing is homotopic to the
  carried one.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ r : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M} {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {T : M → unitInterval}
  {G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A surface chart around another point of the plane. -/
theorem isSurfaceChart_comp_add (hχ : IsSurfaceChart o h χ) {c : VecThree} (hc : c 2 = 0) :
    IsSurfaceChart o h fun v => χ (c + v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : VecThree => c + v :=
    (contDiff_const.add contDiff_id).contMDiff
  exact ⟨h1.comp hs, h2.comp (add_right_injective c), fun v => Orientation.PreservesAt.comp
    (h3 (c + v)) (Orientation.euclidean_preserves_add_left c v) (h1.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)), fun v => by rw [h4, PiLp.add_apply, hc, zero_add]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The isotopies keep the surface which the chart straightens, and its sides. -/
theorem IsDilation.sign_apply (hΦ : IsDilation χ r Φ)
    (hχ : ∀ q, SignType.sign (h (χ q)) = SignType.sign (q 2)) (t : ℝ) (p : M) :
    SignType.sign (h (Φ t p)) = SignType.sign (h p) := by
  by_cases hp : p ∈ χ '' closedBall 0 (r + 1)
  · obtain ⟨q, -, rfl⟩ := hp
    obtain ⟨a, ha, e⟩ := hΦ.ray t q
    rw [e, hχ, hχ, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
  · rw [hΦ.eq_self t hp]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A map which keeps the signs of a function keeps its two sides. -/
theorem side_iff_of_sign_eq {φ : M → M} {p : M}
    (hφ : SignType.sign (h (φ p)) = SignType.sign (h p)) :
    (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p) :=
  ⟨by rw [← sign_nonpos_iff, hφ, sign_nonpos_iff], by rw [← sign_nonneg_iff, hφ, sign_nonneg_iff]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The isotopies rest near the points off the chart. -/
theorem IsDilation.eventually_eq [T2Space M] (hΦ : IsDilation χ r Φ) (hχ : Continuous χ) {p : M}
    (hp : p ∉ range χ) : ∀ᶠ x in 𝓝 p, ∀ t, Φ t x = x := by
  have h1 : IsOpen (χ '' closedBall 0 (r + 1))ᶜ :=
    ((isCompact_closedBall _ _).image hχ).isClosed.isOpen_compl
  exact (h1.eventually_mem fun h2 => hp (image_subset_range _ _ h2)).mono fun x hx t =>
    hΦ.eq_self t hx

/-- **A framing is homotopic to the one which is stretched** until the points leave the ball in
which the fan starts. -/
theorem isSideHomotopic_dilation [T2Space M] (hG : IsFraming o G) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ G) (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hγ : ∀ v j z, χ v ≠ γ j z) (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ)
    (hT : Continuous T) (hT0 : ∀ q, ‖q‖ ≤ 1 / 2 → T (χ (!₂[0, σ / 2, 0] + q)) = 0) :
    IsSideHomotopic o h σ γ χ G fun p => mapFraming (Φ (T p)) (by simp) G p := by
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  have hside (t : ℝ) (p : M) := side_iff_of_sign_eq (hΦ.sign_apply hE.2.2.2 t p)
  have h0 (p : M) : mapFraming (Φ (0 : unitInterval)) (by simp) G p = G p :=
    mapFraming_of_eventuallyEq _ (Eventually.of_forall hΦ.zero)
  have hγE (j : Fin g) (z : Circle) : ∀ᶠ x in 𝓝 (γ j z), ∀ t, Φ t x = x :=
    hΦ.eventually_eq hE.1.continuous fun ⟨_, hv⟩ => hγ _ j z hv
  have hK : Continuous fun q : (unitInterval × M) × VecThree => (⟨q.1.2, mapFraming
      (Φ (min q.1.1 (T q.1.2) : unitInterval)) (by simp) G q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) :=
    (continuous_mapFraming_family hΦ.contMDiff (K := fun _ => G)
      (hG.1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).comp
        (f := fun q : (unitInterval × M) × VecThree => ((min q.1.1 (T q.1.2), q.1.2), q.2))
        ((((continuous_fst.comp continuous_fst).min (hT.comp (continuous_snd.comp
          continuous_fst))).prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨min δ 1, lt_min hδ one_pos, fun l p => mapFraming (Φ (min l (T p) : unitInterval))
    (by simp) G p, hK, funext fun p => ?_, funext fun p => ?_, fun l => ⟨⟨hK.comp
      ((Continuous.prodMk_right l).prodMap continuous_id), fun p => (hG.map_diffeomorph (Φ _)
        (o.preserves_of_diffeomorph_family Φ hΦ.contMDiff (Diffeomorph.ext hΦ.zero) _)
        fun p v => mapFraming_apply ..).2 p⟩, hp.congr one_pos (fun j τ _ => ⟨rfl,
          mapFraming_of_eventuallyEq _ ((hγE j _).mono fun x hx => hx _)⟩)
        (fun v hv => ?_) fun p hp' hz hpos => ?_⟩⟩
  · change mapFraming (Φ (min 0 (T p) : unitInterval)) (by simp) G p = G p
    rw [min_eq_left unitInterval.nonneg']
    exact h0 p
  · change mapFraming (Φ (min 1 (T p) : unitInterval)) (by simp) G p = _
    rw [min_eq_right unitInterval.le_one']
  · have h1 := hT0 (v - !₂[0, σ / 2, 0]) (mem_closedBall_iff_norm.1 hv)
    rw [add_sub_cancel] at h1
    change mapFraming (Φ (min l (T (χ v)) : unitInterval)) (by simp) G (χ v) = G (χ v)
    rw [h1, min_eq_right unitInterval.nonneg']
    exact h0 _
  · have hK' (i : Fin 3) : frameGradient (fun p => mapFraming (Φ (min l (T p) : unitInterval))
        (by simp) G p) h p i = frameGradient (mapFraming (Φ (min l (T p) : unitInterval))
          (by simp) G) h p i := by
      rw [frameGradient, frameGradient]
    rw [IsCombingZero, hK', hK'] at hz
    rw [hK'] at hpos
    generalize ((min l (T p) : unitInterval) : ℝ) = t at hz hpos
    obtain ⟨y, rfl⟩ : ∃ y, Φ t y = p := (Φ t).surjective p
    have hy : h y = 0 := le_antisymm ((hside t y).1.1 hp'.le) ((hside t y).2.1 hp'.ge)
    obtain ⟨a, ha, haG⟩ := exists_frameGradient_mapFraming (F := G) hh hreg (Φ t)
      (hside t) hy
    simp only [haG, mul_left_comm σ] at hz hpos
    have hz1 : IsCombingZero G h y :=
      ⟨(mul_eq_zero.1 hz.1).resolve_left ha.ne', (mul_eq_zero.1 hz.2).resolve_left ha.ne'⟩
    have hpos1 := (mul_pos_iff_of_pos_left ha).1 hpos
    rcases hp.mem y hy hz1 hpos1 with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [(hγE j 1).self_of_nhds]
      exact .inl ⟨j, rfl⟩
    · have hv2 : v 2 = 0 := by rw [← sign_eq_zero_iff, ← hχ.2.2.2, hy, sign_zero]
      obtain ⟨h1, h2⟩ :=
        hp.modelCombing_eq_zero hG hχ hh hv hv2 hz1 (right_ne_zero_of_mul hpos1.ne')
      obtain rfl := eq_center_of_modelCombing hσ hv hv2 h1 h2
      obtain ⟨b, -, hb⟩ := hΦ.ray t 0
      rw [smul_zero, add_zero] at hb
      exact .inr ⟨_, hv, hb.symm⟩

end FurtherProofs.KuperbergFramed
