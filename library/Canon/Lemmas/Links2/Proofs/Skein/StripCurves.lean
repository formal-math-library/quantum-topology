import Canon.Lemmas.Links2.Proofs.Skein.GlideLoop
import Canon.Lemmas.Skein.SameBands.NormalizedLift

/-!
# Framed closed curves in an annulus or a Möbius band

A curve in the strip of parameters of an annulus or a Möbius band, with a vector field nowhere
tangent to it, gives a framed closed curve in the band. This file has the areas that say so, the
derivative of a change of parameters across the strip, and families of such curves.

## Main results

* `Published2.Links.BandLink.pushVector_comp`: the image of a vector under a composition.
* `Published2.Links.BandLink.isBandPath_band`: a family of curves of the strip moves the framed
  closed curve inside the band.
* `Published2.Links.BandLink.reflect_spec`: a band with reflected parameters.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (negVector)
open Skein (IsTwistedBandFamily IsStripImmersion band windSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two vectors of the plane span an area exactly when they are independent. -/
theorem area_ne_zero_iff {a b : ℝ × ℝ} : area a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  constructor
  · intro h
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    constructor
    · have : x * area a b = 0 := by
        unfold area
        linear_combination b.2 * h1 - b.1 * h2
      exact (mul_eq_zero.1 this).resolve_right h
    · have : y * area a b = 0 := by
        unfold area
        linear_combination a.1 * h2 - a.2 * h1
      exact (mul_eq_zero.1 this).resolve_right h
  · intro h h0
    have h0' : a.1 * b.2 = a.2 * b.1 := sub_eq_zero.1 h0
    rw [LinearIndependent.pair_iff] at h
    obtain ⟨h1, h2⟩ := h b.1 (-a.1) (Prod.ext (by simp; ring) (by simp; linarith))
    obtain ⟨h3, h4⟩ := h b.2 (-a.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have := h 1 0 (Prod.ext (by simp; linarith) (by simp; linarith))
    exact one_ne_zero this.1

/-- An injective linear map keeps vectors that span an area so. -/
theorem area_map_ne_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Injective L) {a b : ℝ × ℝ}
    (h : area a b ≠ 0) : area (L a) (L b) ≠ 0 := by
  rw [area_ne_zero_iff] at h ⊢
  have h1 := h.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hL)
  have e : ![L a, L b] = L ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h1

/-- Rescaling the second coordinate rescales the area. -/
theorem area_scale (w : ℝ) (a b : ℝ × ℝ) : area (a.1, w * a.2) (b.1, w * b.2) = w * area a b := by
  simp only [area]
  ring

/-- The image of a vector under a composition. -/
theorem pushVector_comp {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : F' → M} (hf : ContMDiff 𝓘(ℝ, F') I ∞ f)
    {g : F → F'} {g' : F →L[ℝ] F'} {p : F} (hg : HasFDerivAt g g' p) {h : F → M}
    (he : h =ᶠ[𝓝 p] f ∘ g) (v : F) : pushVector I h p v = pushVector I f (g p) (g' v) := by
  refine Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq ?_)
  have h1 := mfderiv_comp p (hf.mdifferentiableAt (x := g p) (by simp))
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h1
  show (mfderiv 𝓘(ℝ, F) I h p v : E) = mfderiv 𝓘(ℝ, F') I f (g p) (g' v)
  rw [he.mfderiv_eq, h1]
  rfl

/-- The image of an opposite vector. -/
theorem pushVector_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → M) (p v : F) :
    pushVector I f p (-v) = negVector I (pushVector I f p v) :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (map_neg (mfderiv 𝓘(ℝ, F) I f p) v))

section Strip

variable {ψ : ℝ × ℝ → ℝ × ℝ}

/-- The derivative of a strip immersion across the strip. -/
def across (ψ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  fderiv ℝ ψ p (0, 1)

/-- It depends smoothly on the point of the open strip. -/
theorem contDiffAt_across (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ContDiffAt ℝ ∞ (across ψ) p :=
  ((hψ.contDiffAt hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- In the open strip the derivative of a strip immersion is injective. -/
theorem injective_fderiv (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    Injective (fderiv ℝ ψ p) := by
  rw [(hψ.hasFDerivAt hp).fderiv]
  exact hψ.injective_fderivWithin p (Skein.mem_closedStrip hp.le)

/-- The image of a curve that advances along the strip and the derivative across the strip span an
area. -/
theorem area_across (hψ : IsStripImmersion ψ) {P : ℝ → ℝ × ℝ} {P' : ℝ × ℝ} {t : ℝ}
    (hP : HasDerivAt P P' t) (hPt : |(P t).2| < 1) (hP' : P'.1 ≠ 0) :
    area (deriv (fun t => ψ (P t)) t) (across ψ (P t)) ≠ 0 := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (P t)) (P t) :=
    ((hψ.contDiffAt hPt).differentiableAt (by simp)).hasFDerivAt
  rw [show deriv (fun t => ψ (P t)) t = _ from (h1.comp_hasDerivAt t hP).deriv]
  exact area_map_ne_zero (injective_fderiv hψ hPt) (by simpa [area] using hP')

/-- The derivative across the strip after going once around. -/
theorem across_once (hψ : IsStripImmersion ψ) {ε : ℝ} (hε : ε * ε = 1)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, ε * p.2) = ((ψ p).1 + 2 * Real.pi, ε * (ψ p).2))
    {p : ℝ × ℝ} (hp : |p.2| < 1) :
    across ψ (p.1 + 2 * Real.pi, ε * p.2) = (ε * (across ψ p).1, (across ψ p).2) := by
  have hε' : |ε| = 1 := by
    have := abs_mul_abs_self ε
    rw [hε] at this
    have h0 := abs_nonneg ε
    nlinarith
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ q : ℝ × ℝ, L q = (q.1, ε * q.2) := fun _ => rfl
  let g : ℝ × ℝ → ℝ × ℝ := fun q => L q + (2 * Real.pi, 0)
  have hg : ∀ q, g q = (q.1 + 2 * Real.pi, ε * q.2) := fun q => by simp [g, hL]
  have hgd : ∀ q, HasFDerivAt g L q := fun q => L.hasFDerivAt.add_const _
  have hgp : |(g p).2| < 1 := by
    rw [hg, abs_mul, hε', one_mul]
    exact hp
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (g p)) (g p) :=
    ((hψ.contDiffAt hgp).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
    ((hψ.contDiffAt hp).differentiableAt (by simp)).hasFDerivAt
  have he : ψ ∘ g =ᶠ[𝓝 p] g ∘ ψ := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp]
      with q hq
    have hq' : |q.2| < 1 := hq
    rw [comp_apply, comp_apply, hg, hg]
    exact hequi q hq'.le
  have h3 := ((h1.comp p (hgd p)).congr_of_eventuallyEq he.symm).unique ((hgd (ψ p)).comp p h2)
  have h4 := DFunLike.congr_fun h3 (0, ε)
  have h5 : L (0, ε) = (0, 1) := by rw [hL, hε]
  have h6 : ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h5, h6, map_smul, hL,
    hg] at h4
  refine h4.trans ?_
  show ((ε • across ψ p).1, ε * (ε • across ψ p).2) = _
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_assoc, hε, one_mul]

end Strip

/-- A function that is multiplied by a sign when its argument increases by `1`. -/
theorem apply_add_int {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {g : ℝ → ℝ} (h : ∀ t, g (t + 1) = ε * g t)
    (k : ℤ) (t : ℝ) : g (t + k) = ε ^ k * g t := by
  rcases hε with rfl | rfl
  · have hp : Periodic g 1 := fun t => by rw [h, one_mul]
    rw [one_zpow, one_mul]
    simpa using (hp.int_mul k) t
  · exact Skein.apply_add_int_of_neg (fun t => by rw [h, neg_one_mul]) k t

section Band

variable [IsManifold I ∞ M] {V : Set M} {f : ℝ × ℝ → M} {ε : ℝ}

omit [IsManifold I ∞ M] in
/-- A vector carried once around a band. -/
theorem pushVector_once (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hper : ∀ s u, f (s + 2 * Real.pi, ε * u) = f (s, u)) (s u x y : ℝ) :
    pushVector I f (s + 2 * Real.pi, ε * u) (x, ε * y) = pushVector I f (s, u) (x, y) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ q : ℝ × ℝ, L q = (q.1, ε * q.2) := fun _ => rfl
  have hg : ∀ q : ℝ × ℝ, L q + (2 * Real.pi, 0) = (q.1 + 2 * Real.pi, ε * q.2) := fun q => by
    simp [hL]
  have h := pushVector_comp (I := I) hf (L.hasFDerivAt.add_const (2 * Real.pi, 0)) (h := f)
    (p := (s, u)) (Eventually.of_forall fun q => by
      rw [comp_apply, hg]
      exact (hper _ _).symm) (x, y)
  rw [h, hg, hL]

/-- **Framed curves in a band.** Curves of the strip of an annulus or a Möbius band with fields
nowhere tangent to them. -/
theorem isBandPath_band (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hε : ε = 1 ∨ ε = -1)
    (hper : ∀ s u, f (s + 2 * Real.pi, ε * u) = f (s, u))
    (himm : ∀ s u, |u| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, u)) ∧ f (s, u) ∈ V)
    (hinj : ∀ s u s' u', |u| ≤ 1 → |u'| ≤ 1 → f (s, u) = f (s', u') →
      ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = ε ^ k * u)
    {Γ ν : ℝ → ℝ → ℝ × ℝ} (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2)
    (hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2)
    (hΓ1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, Γ r (t + 1) = ((Γ r t).1 + 2 * Real.pi, ε * (Γ r t).2))
    (hν1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ν r (t + 1) = (ε * (ν r t).1, (ν r t).2))
    (hΓl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |(Γ r t).2| ≤ 1) (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (Γ r))
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, area (deriv (Γ r) t) (ν r t) ≠ 0) :
    IsBandPath V (fun t => pushVector I f (Γ 0 t) (ν 0 t))
      fun t => pushVector I f (Γ 1 t) (ν 1 t) := by
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, pushVector I f (Γ r (t + 1)) (ν r (t + 1)) =
      pushVector I f (Γ r t) (ε • ν r t) := fun r hr t => by
    rw [hΓ1 r hr, hν1 r hr]
    have := pushVector_once hf hper (Γ r t).1 (Γ r t).2 (ε * (ν r t).1) (ε * (ν r t).2)
    rw [← mul_assoc, hεε, one_mul] at this
    exact this
  refine isBandPath_comp hf hΓ hν (fun r hr t => himm _ _ (hΓl r hr t)) (fun r hr => ?_)
    (fun r hr t t' htt' => ?_) fun r hr t => area_ne_zero_iff.1 (hd r hr t)
  · rcases hε with h | h
    · refine .inl fun t => ?_
      rw [h1 r hr, h, one_smul]
    · refine .inr fun t => ?_
      rw [h1 r hr, h, neg_one_smul, pushVector_neg]
  · obtain ⟨k, hk1, hk2⟩ := hinj _ _ _ _ (hΓl r hr t) (hΓl r hr t') htt'
    have e1 := Skein.apply_add_int_of_add_one (g := fun t => (Γ r t).1) (c := 2 * Real.pi)
      (fun t => by rw [hΓ1 r hr]) k t
    have e2 := apply_add_int hε (g := fun t => (Γ r t).2) (fun t => by rw [hΓ1 r hr]) k t
    exact ⟨k, hi r hr (Prod.ext (hk1.trans e1.symm) (hk2.trans e2.symm))⟩

end Band

section Same

variable [T2Space M] [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
  {b' : Fin n' → ℝ × ℝ → M}

/-- **A band with reflected parameters.** Reflecting one or both parameters of a band of a family
gives a map that closes up, is an immersion of the closed strip into the band, and is injective up
to going around. -/
theorem reflect_spec (hb : IsTwistedBandFamily I b) (i : Fin n) {ε κ e : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ k : ℤ, windSign b i k = ε ^ k) (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) ∧
      (∀ s u, b i (κ * (s + 2 * Real.pi), e * (ε * u)) = b i (κ * s, e * u)) ∧
      (∀ s u, |u| ≤ 1 →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) (s, u)) ∧
          b i (κ * s, e * u) ∈ band b i) ∧
      ∀ s u s' u', |u| ≤ 1 → |u'| ≤ 1 → b i (κ * s, e * u) = b i (κ * s', e * u') →
        ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = ε ^ k * u := by
  have hκκ : κ * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have habs : ∀ u : ℝ, |u| ≤ 1 → |e * u| ≤ 1 := fun u hu => by
    rcases he with h | h <;> simpa [h] using hu
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = κ := by
    rcases hκ with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have hεm : ∀ k : ℤ, ε ^ (m * k) = ε ^ k := fun k => by
    have h1 : m = 1 ∨ m = -1 := by
      rcases hκ with h | h <;> rw [h] at hm
      · exact .inl (by exact_mod_cast hm)
      · exact .inr (by exact_mod_cast hm)
    rcases h1 with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, zpow_neg, ← inv_zpow, inv_eq_of_mul_eq_one_right hεε]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (κ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLapp : ∀ q : ℝ × ℝ, L q = (κ * q.1, e * q.2) := fun _ => rfl
  have hLL : ∀ q, L (L q) = q := fun q => by
    rw [hLapp, hLapp]
    simp only [← mul_assoc, hκκ, hee, one_mul]
  refine ⟨(hb.1 i).comp L.contMDiff, fun s u => ?_, fun s u hu => ⟨?_, ?_⟩,
    fun s u s' u' hu hu' h => ?_⟩
  · have h1 := hb.apply_add_int_mul i m (κ * s) (e * (ε * u))
    rw [hw, hm, ← mul_add, ← mul_one m, hεm, zpow_one] at h1
    rw [h1]
    congr 2
    linear_combination e * u * hεε
  · have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      ((s, u) : ℝ × ℝ) (g := b i) (f := L) ((hb.1 i).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    rw [show (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) = b i ∘ L from rfl, h, mfderiv_eq_fderiv,
      L.fderiv]
    exact (hb.2.2.1 i _ _ (abs_le.1 (habs u hu))).comp (LeftInverse.injective hLL)
  · exact ⟨_, ⟨mem_univ _, abs_le.1 (habs u hu)⟩, rfl⟩
  · obtain ⟨-, k, hk1, hk2⟩ := hb.eq_and_exists_int_of_apply_eq (habs u hu) (habs u' hu') h
    refine ⟨m * k, ?_, ?_⟩
    · push_cast
      rw [hm]
      linear_combination κ * hk1 - (s' - s) * hκκ
    · rw [hεm]
      rw [hw] at hk2
      linear_combination e * hk2 - (u' - ε ^ k * u) * hee

end Same

end Published2.Links.BandLink
