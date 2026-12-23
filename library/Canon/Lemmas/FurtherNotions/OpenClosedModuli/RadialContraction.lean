/-
Radial contractions of the half-plane towards the centres of collars.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Neck
import Canon.Lemmas.StatementNotions.OpenModuli.RadialFamily

/-!
# Radial contractions towards the centre of a collar

For an increasing function `σ` that vanishes near `0` and is `1` from `9` on, the maps that keep the
rays from the centre of a collar and contract them by `(1 + q² σ) / (1 + q²)` are diffeomorphisms of
the half-plane, smooth in `q`.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_contraction`
-/

open Set Function Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {c o : ℕ} (k : Fin c ⊕ Fin o)

/-- Points of the half-plane stay there when they are moved on their rays from the centre of a
collar, towards the centre or not far from it. -/
theorem zero_le_add_smul_of_le {v : Plane} {s : ℝ} (hs : 0 < s) (hv : 0 ≤ (collarCentre k + v) 0)
    (h : s ≤ 1 ∨ ‖s • v‖ ≤ 9) : 0 ≤ (collarCentre k + s • v) 0 := by
  rcases k with k | k
  · have h0 : (0 : ℝ) ≤ 9 + v 0 := hv
    show (0 : ℝ) ≤ 9 + s * v 0
    rcases h with h | h
    · nlinarith
    · have h1 := (abs_le.1 ((PiLp.norm_apply_le (s • v) 0).trans h)).1
      have h2 : (s • v) 0 = s * v 0 := rfl
      linarith
  · have h0 : (0 : ℝ) ≤ 0 + v 0 := hv
    show (0 : ℝ) ≤ 0 + s * v 0
    rw [zero_add] at h0 ⊢
    exact mul_nonneg hs.le h0

/-- **Radial contractions.**  The half-plane is contracted near the centre of a collar, by a factor
that is smooth in the parameter. -/
theorem exists_contraction {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hm : Monotone σ) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, σ r = 0) (h9 : ∀ r, 9 ≤ r → σ r = 1) {n : ℕ} {q : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ G : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2, IsEmbeddingFamily G ∧
      (∀ b, Surjective (G b)) ∧ ∀ b x, (1 + q b ^ 2) • ((G b x).1 - collarCentre k) =
        (1 + q b ^ 2 * σ (collarRadius k x)) • (x.1 - collarCentre k) := by
  obtain ⟨R, hR, hR1, hR2⟩ := exists_radialInverse hσ hm fun r hr => h0 r (hr.trans ha.le)
  have hσ0 : ∀ r, 0 ≤ σ r := fun r => (h0 _ (min_le_right r a)).ge.trans (hm (min_le_left r a))
  have hσ1 : ∀ r, σ r ≤ 1 := fun r => (hm (le_max_left r 9)).trans (h9 _ (le_max_right r 9)).le
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ → ℝ, s = fun t r => (1 + t ^ 2)⁻¹ * (1 + t ^ 2 * σ r) := ⟨_, rfl⟩
  have hl : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hspos : ∀ t r, 0 < s t r := fun t r => by
    have := hσ0 r
    rw [hs]
    positivity
  have hs1 : ∀ t r, s t r ≤ 1 := fun t r => by
    rw [hs]
    show (1 + t ^ 2)⁻¹ * (1 + t ^ 2 * σ r) ≤ 1
    rw [inv_mul_le_one₀ (hl t)]
    nlinarith [hσ1 r, sq_nonneg t]
  have hs9 : ∀ t r, 9 ≤ r → s t r = 1 := fun t r hr => by
    rw [hs]
    show (1 + t ^ 2)⁻¹ * (1 + t ^ 2 * σ r) = 1
    rw [h9 r hr, mul_one, inv_mul_cancel₀ (hl t).ne']
  have hls : ∀ t r, (1 + t ^ 2) * s t r = 1 + t ^ 2 * σ r := fun t r => by
    rw [hs]
    exact mul_inv_cancel_left₀ (hl t).ne' _
  have hcr : ∀ x : EuclideanHalfSpace 2, 0 ≤ (collarCentre k + (x.1 - collarCentre k)) 0 :=
    fun x => by
      rw [add_sub_cancel]
      exact x.2
  have hRs : ∀ t r, R (t, (1 + t ^ 2) * r) * s t (R (t, (1 + t ^ 2) * r)) = r := fun t r => by
    have h := hR2 (t, (1 + t ^ 2) * r)
    have := (hl t).ne'
    rw [hs]
    show _ * ((1 + t ^ 2)⁻¹ * (1 + t ^ 2 * σ (R (t, (1 + t ^ 2) * r)))) = r
    rw [mul_left_comm, h, inv_mul_cancel_left₀ this]
  have hF : ∀ t (v : Plane), ‖(s t (R (t, (1 + t ^ 2) * ‖v‖)))⁻¹ • v‖ = R (t, (1 + t ^ 2) * ‖v‖) :=
    fun t v => by
      have h1 := hspos t (R (t, (1 + t ^ 2) * ‖v‖))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_eq_iff_eq_mul₀ h1.ne',
        mul_comm, hRs]
  let G : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun b x =>
    ⟨collarCentre k + s (q b) ‖x.1 - collarCentre k‖ • (x.1 - collarCentre k),
      zero_le_add_smul_of_le k (hspos _ _) (hcr x) (.inl (hs1 _ _))⟩
  let F : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun b y =>
    ⟨collarCentre k + (s (q b) (R (q b, (1 + q b ^ 2) * ‖y.1 - collarCentre k‖)))⁻¹ •
      (y.1 - collarCentre k), zero_le_add_smul_of_le k (inv_pos.2 (hspos _ _)) (hcr y) (by
        rcases le_total 9 (R (q b, (1 + q b ^ 2) * ‖y.1 - collarCentre k‖)) with h | h
        · exact .inl (by rw [hs9 _ _ h, inv_one])
        · exact .inr ((hF _ _).trans_le h))⟩
  have hGF : ∀ b y, G b (F b y) = y := fun b y => Subtype.ext <| by
    show collarCentre k + s (q b) ‖(F b y).1 - collarCentre k‖ • ((F b y).1 - collarCentre k) = y.1
    have h1 : (F b y).1 - collarCentre k =
      (s (q b) (R (q b, (1 + q b ^ 2) * ‖y.1 - collarCentre k‖)))⁻¹ • (y.1 - collarCentre k) :=
        add_sub_cancel_left _ _
    rw [h1, hF, smul_inv_smul₀ (hspos _ _).ne', add_sub_cancel]
  have hGc : ∀ b x, (G b x).1 - collarCentre k =
      s (q b) ‖x.1 - collarCentre k‖ • (x.1 - collarCentre k) := fun b x => add_sub_cancel_left _ _
  have hFG : ∀ b x, F b (G b x) = x := fun b x => Subtype.ext <| by
    have h1 : R (q b, (1 + q b ^ 2) * ‖(G b x).1 - collarCentre k‖) = ‖x.1 - collarCentre k‖ := by
      rw [hGc, norm_smul, Real.norm_of_nonneg (hspos _ _).le, ← mul_assoc, hls, mul_comm]
      exact hR1 _ _
    show collarCentre k + (s (q b) (R (q b, (1 + q b ^ 2) * ‖(G b x).1 - collarCentre k‖)))⁻¹ •
      ((G b x).1 - collarCentre k) = x.1
    rw [h1, hGc, inv_smul_smul₀ (hspos _ _).ne', add_sub_cancel]
  have hv : ContMDiff ((𝓡 n).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × Plane) ∞
      fun p : ExtendedSimplex n × EuclideanHalfSpace 2 => (q p.1, p.2.1 - collarCentre k) :=
    (hq.comp contMDiff_fst).prodMk_space (((contDiff_id.sub contDiff_const).contMDiff.comp
      (𝓡∂ 2).contMDiff).comp contMDiff_snd)
  have hi : ContDiff ℝ ∞ fun p : ℝ × Plane => (1 + p.1 ^ 2)⁻¹ :=
    (contDiff_const.add (contDiff_fst.pow 2)).inv fun p => (hl _).ne'
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Plane => collarCentre k + s p.1 ‖p.2‖ • p.2 := by
    rw [hs]
    exact contDiff_const.add ((hi.mul (contDiff_const.add ((contDiff_fst.pow 2).mul
      (contDiff_comp_norm (f := fun p => σ p.2) (by fun_prop) ha fun _ r hr => h0 r hr.2)))).smul
        contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × Plane =>
      collarCentre k + (s p.1 (R (p.1, (1 + p.1 ^ 2) * ‖p.2‖)))⁻¹ • p.2 := by
    have h := (contDiff_comp_norm (f := fun p => σ (R p)) (c := 0) (by fun_prop) ha fun t r hr => by
      have h := hR1 t r
      rw [h0 r hr.2, mul_zero, add_zero, mul_one] at h
      rw [h, h0 r hr.2]).comp (f := fun p : ℝ × Plane => (p.1, (1 + p.1 ^ 2) • p.2)) (by fun_prop)
    have h' : ∀ p : ℝ × Plane, ‖(1 + p.1 ^ 2) • p.2‖ = (1 + p.1 ^ 2) * ‖p.2‖ := fun p => by
      rw [norm_smul, Real.norm_of_nonneg (hl _).le]
    simp only [comp_def, h'] at h
    refine contDiff_const.add
      (ContDiff.smul (ContDiff.inv ?_ fun p => (hspos _ _).ne') contDiff_snd)
    rw [hs]
    exact hi.mul (contDiff_const.add ((contDiff_fst.pow 2).mul h))
  let Φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2))
      (ExtendedSimplex n × EuclideanHalfSpace 2) (ExtendedSimplex n × EuclideanHalfSpace 2) ∞ :=
    { toFun := fun p => (p.1, G p.1 p.2)
      invFun := fun p => (p.1, F p.1 p.2)
      left_inv := fun p => Prod.ext rfl (hFG _ _)
      right_inv := fun p => Prod.ext rfl (hGF _ _)
      contMDiff_toFun := contMDiff_fst.prodMk
        (FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
          (h1.contMDiff.comp hv))
      contMDiff_invFun := contMDiff_fst.prodMk
        (FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
          (h2.contMDiff.comp hv)) }
  refine ⟨G, ⟨fun b => LeftInverse.injective (hFG b), Φ.isLocalDiffeomorph⟩,
    fun b y => ⟨_, hGF b y⟩, fun b x => ?_⟩
  rw [hGc, smul_smul, hls, collarRadius_eq]

end FurtherNotions.OpenClosedModuli

end
