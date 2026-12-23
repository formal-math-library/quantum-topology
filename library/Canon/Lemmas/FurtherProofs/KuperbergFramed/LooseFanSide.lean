/-
The fans up to homotopy of a framing which is changed off a handlebody or turned about the normal.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurnChart

/-!
# Fans up to homotopy of a changed framing

Whether a framing has a fan up to homotopy on one side of the Heegaard surface depends on the
framing of this side only.  And the framing may be turned about the normal of the surface and back
about its first vector, away from the zeros of the combing on this side.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.congr_side`: the framing of one side decides.
* `FurtherProofs.KuperbergFramed.isSideHomotopic_normalTurn`: turns about the normal.
-/

open Set Filter Module Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan)
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- A framing changed by a continuous family of positive maps is a continuous family. -/
theorem continuous_frameMul_family {T : Type*} [TopologicalSpace T] (hF : IsFraming o F)
    {k : T → M → EndThree} (hk : Continuous fun q : T × M => k q.1 q.2)
    (hdet : ∀ t x, 0 < (k t x).det) : Continuous fun q : (T × M) × VecThree =>
      (⟨q.1.2, frameMul F (k q.1.1) q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) := by
  have h1 : Continuous fun q : (T × M) × VecThree => k q.1.1 q.1.2 q.2 :=
    (hk.comp continuous_fst).clm_apply continuous_snd
  refine (hF.1.comp ((continuous_snd.comp continuous_fst).prodMk h1)).congr fun q => ?_
  simp only [Function.comp_apply]
  rw [frameMul_apply (M := M) F (k q.1.1) (bijective_of_det_pos (hdet q.1.1 q.1.2))]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary circles of the discs of a fan are in the surface. -/
theorem eq_zero_of_isFan {e Θ : VecThree → M} (hσ : σ ≠ 0)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ) (j : Fin g) (z : Circle) :
    h (γ j z) = 0 := by
  obtain ⟨-, -, -, -, ⟨d, hd, -⟩, -⟩ := hΘ
  obtain ⟨-, hdB, hdS, hdγ, -⟩ := hd j
  have hz : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 z.norm_coe.le
  have h1 : d j ⟨z, hz⟩ = γ j z := hdγ ⟨z, hz⟩ z rfl
  have h2 : 0 ≤ σ * h (γ j z) := h1 ▸ hdB (mem_range_self _)
  have h3 : σ * h (γ j z) ≤ 0 := h1 ▸ (hdS ⟨z, hz⟩).2 z.norm_coe
  exact (mul_eq_zero.1 (le_antisymm h3 h2)).resolve_left hσ

/-- **The framing of one side decides** whether there is a fan up to homotopy on this side. -/
theorem HasLooseFan.congr_side (hF : HasLooseFan o h σ γ χ F) (hσ : σ ≠ 0) (hF' : IsFraming o F')
    (hside : ∀ p, 0 ≤ σ * h p → F' p = F p) (hball : ∀ v ∈ startBall σ, F' (χ v) = F (χ v)) :
    HasLooseFan o h σ γ χ F' := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, rfl, rfl, hp⟩, hΘ⟩ := hF
  have hK0 : IsFraming o (K 0) := (hp 0).1
  let L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F' (frameRatio (K 0) (K t))
  have hdet : ∀ t x, 0 < (frameRatio (K 0) (K t) x).det := fun t x =>
    det_frameRatio_pos (hK0.2 x) ((hp t).1.2 x)
  have hL : ∀ t p, F' p = K 0 p → L t p = K t p := fun t p h1 => by
    refine LinearEquiv.ext fun v => ?_
    rw [frameMul_apply F' _ (bijective_frameRatio p), frameRatio_apply, h1,
      LinearEquiv.apply_symm_apply]
  have hsurf : ∀ t p, h p = 0 → L t p = K t p := fun t p h1 =>
    hL t p (hside p (by rw [h1, mul_zero]))
  refine ⟨L 1, Θ, ⟨δ, hδ, L, continuous_frameMul_family hF' (continuous_frameRatio hK hK0) hdet, ?_,
    rfl, fun t => ⟨isFraming_frameMul hF' ((continuous_frameRatio hK hK0).comp
      (Continuous.prodMk_right t)) (hdet t), ?_⟩⟩, isFan_congr hΘ fun p hp' => hL 1 p (hside p hp')⟩
  · refine funext fun p => LinearEquiv.ext fun v => ?_
    rw [frameMul_apply F' _ (bijective_frameRatio p), frameRatio_apply,
      LinearEquiv.symm_apply_apply]
  · have hgrad : ∀ p, h p = 0 → frameGradient (L t) h p = frameGradient (K t) h p := fun p h1 => by
      funext i
      rw [frameGradient, frameGradient, hsurf t p h1]
    have hγ := fun j z => eq_zero_of_isFan hσ hΘ j z
    refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hL t _ (hball v hv) ▸ (hp t).2.model v hv,
      fun v hv => hL t _ (hball v hv) ▸ (hp t).2.vertical v hv, fun p hp0 hz hpos => ?_⟩
    · have h1 := (hp t).2.zero j
      rwa [IsCombingZero, hgrad _ (hγ j 1)]
    · rw [frameVelocity_congr (F := K t) EventuallyEq.rfl (hsurf t _ (hγ j _)),
        frameVelocity_congr (F := K t) EventuallyEq.rfl (hsurf t _ (hγ j _))]
      exact (hp t).2.leaves j τ hτ
    · rw [IsCombingZero, hgrad p hp0] at hz
      rw [hgrad p hp0] at hpos
      exact (hp t).2.mem p hp0 hz hpos

/-- **The turn about the normal** of the surface by a part of a full turn, and back about the first
vector of the frame. -/
def normalTurn (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ) (a : ℝ) (p : M) :
    EndThree := rotor (screw (π * a) (unitNormal F h p))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turn by nothing. -/
theorem normalTurn_zero (p : M) : normalTurn F h 0 p = 1 := by
  rw [normalTurn, screw_of_sin_eq_zero (by simp), rotor_one]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turn preserves the orientation. -/
theorem det_normalTurn_pos {a : ℝ} {p : M} (hN : gradVec F h p ≠ 0 ∨ a = 0) :
    0 < (normalTurn F h a p).det := by
  have h1 : Quaternion.normSq (screw (π * a) (unitNormal F h p)) = 1 := by
    rcases hN with h1 | h1
    · exact normSq_screw (norm_unitNormal h1) _
    · rw [h1, screw_of_sin_eq_zero (by simp), map_one]
  rw [normalTurn, det_rotor, h1, one_pow]
  exact one_pos

/-- **The turn is continuous** if its amount vanishes where the differential does. -/
theorem continuous_normalTurn {T : Type*} [TopologicalSpace T] {b : T × M → ℝ} (hb : Continuous b)
    (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hN : ∀ q : T × M, gradVec F h q.2 ≠ 0 ∨ ∀ᶠ q' in 𝓝 q, b q' = 0) :
    Continuous fun q : T × M => normalTurn F h (b q) q.2 := by
  have hg : Continuous fun q : T × M => gradVec F h q.2 :=
    (continuous_gradVec hF hh).comp continuous_snd
  have hs : Continuous fun z : ℝ × VecThree => rotor (screw (π * z.1) z.2) :=
    continuous_rotor.comp (continuous_screw (continuous_const.mul continuous_fst) continuous_snd)
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases hN q with h1 | h1
  · have h2 : ContinuousAt (fun q : T × M => unitNormal F h q.2) q := by
      unfold unitNormal
      exact (hg.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 h1)).smul hg.continuousAt
    have h3 := hs.continuousAt.comp (hb.continuousAt.prodMk h2)
    exact h3
  · refine (continuousAt_const (y := (1 : EndThree))).congr (h1.mono fun q' hq' => ?_)
    simp only [hq', normalTurn_zero]

/-- **A framing may be turned about the normal** of the surface and back about its first vector,
away from the zeros of the combing on the side. -/
theorem isSideHomotopic_normalTurn {a : M → ℝ} (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hγ : ∀ j, Continuous (γ j)) (ha : Continuous a) (hN : ∀ p ∈ tsupport a, gradVec F h p ≠ 0)
    (hz : ∀ p ∈ sideZeros γ χ σ, p ∉ tsupport a) : IsSideHomotopic o h σ γ χ
      (frameMul F fun p => normalTurn F h (a p) p) F := by
  have hb : Continuous fun q : unitInterval × M => (1 - (q.1 : ℝ)) * a q.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (ha.comp continuous_snd)
  have hb0 : ∀ p ∉ tsupport a, ∀ t : unitInterval, (1 - (t : ℝ)) * a p = 0 := fun p hp t => by
    rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hcases : ∀ p, gradVec F h p ≠ 0 ∨ p ∉ tsupport a := fun p =>
    (em (p ∈ tsupport a)).imp (hN p) id
  have hk : Continuous fun q : unitInterval × M =>
      normalTurn F h ((1 - (q.1 : ℝ)) * a q.2) q.2 :=
    continuous_normalTurn hb hF hh fun q => (hcases q.2).imp_right fun hq =>
      (continuous_snd.continuousAt.eventually_mem
        ((isClosed_tsupport a).isOpen_compl.mem_nhds hq)).mono fun q' hq' => hb0 q'.2 hq' q'.1
  have hdet : ∀ (t : unitInterval) p, 0 < (normalTurn F h ((1 - (t : ℝ)) * a p) p).det := fun t p =>
    det_normalTurn_pos ((hcases p).imp_right fun hp => hb0 p hp t)
  have hout : ∀ p ∉ tsupport a, ∀ t : unitInterval,
      frameMul F (fun p => normalTurn F h ((1 - (t : ℝ)) * a p) p) p = F p := fun p hp t =>
    frameMul_eq_self (by rw [hb0 p hp t, normalTurn_zero])
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros (isClosed_tsupport a).isOpen_compl
    hz hγ
  let K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F fun p => normalTurn F h ((1 - (t : ℝ)) * a p) p
  have hKc : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) :=
    continuous_frameMul_family (T := unitInterval)
      (k := fun t p => normalTurn F h ((1 - (t : ℝ)) * a p) p) hF hk hdet
  have hkt : ∀ t : unitInterval, Continuous fun p => normalTurn F h ((1 - (t : ℝ)) * a p) p :=
    fun t => by
      have h1 := hk.comp (Continuous.prodMk_right t)
      exact h1
  have hKf : ∀ t, IsFraming o (K t) := fun t => isFraming_frameMul hF (hkt t) (hdet t)
  have hmem : ∀ t p, h p = 0 → IsCombingZero (K t) h p → 0 < σ * frameGradient (K t) h p 0 →
      p ∈ sideZeros γ χ σ := fun t p hp0 hpz hpos => by
    rcases hcases p with h1 | h1
    · have hG : ∀ v, K t p v =
          F p (rotor (screw (π * ((1 - (t : ℝ)) * a p)) (unitNormal F h p)) v) :=
        frameMul_apply F _ (bijective_of_det_pos (hdet t p))
      rw [isCombingZero_iff_of_screw h1 hG] at hpz
      rw [(frameGradient_of_screw h1 hG).1] at hpos
      exact hp.mem p hp0 hpz hpos
    · have h2 : K t p = F p := hout p h1 t
      simp only [IsCombingZero, frameGradient, h2] at hpz hpos
      exact hp.mem p hp0 hpz hpos
  have hpin : ∀ t, IsSidePinned h σ γ χ (min δ δ') (K t) := fun t =>
    hp.congr hδ' (fun j τ hτ => ⟨rfl, hout _ (hnear j τ hτ) t⟩) (fun v hv => hout _ (hz _ (.inr
      (mem_image_of_mem _ hv))) t) (hmem t)
  refine ⟨min δ δ', lt_min hδ hδ', K, hKc, ?_, ?_, fun t => ⟨hKf t, hpin t⟩⟩
  · simp [K]
  · funext p
    refine frameMul_eq_self ?_
    rw [Icc.coe_one, sub_self, zero_mul, normalTurn_zero]

end FurtherProofs.KuperbergFramed

end
