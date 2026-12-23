/-
Profiles of stretches, paths of points of a cross section and families of frames.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Profiles, paths and frames

The elementary pieces of the moves that straighten data over an edge: an increasing change of the
coordinate along an edge, paths that carry finitely many distinct points of the cross section to
prescribed ones without meeting, and linear maps of the plane that turn a vector into the
direction of the top sheet.

## Main results

* `LatticeConjectures.Skein.exists_profile`: the change of coordinate.
* `LatticeConjectures.Skein.exists_crossPaths`: the paths.
* `LatticeConjectures.Skein.exists_frameFamily`: the linear maps.
-/

open Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The derivative of the smooth transition vanishes outside the unit interval. -/
theorem deriv_smoothTransition_eq_zero {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition z = 0 := by
  rcases not_and_or.1 hz with h | h
  · refine (EventuallyEq.deriv_eq (f₁ := Real.smoothTransition) (f := fun _ => (0 : ℝ)) ?_).trans
      (deriv_const _ _)
    filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
  · refine (EventuallyEq.deriv_eq (f₁ := Real.smoothTransition) (f := fun _ => (1 : ℝ)) ?_).trans
      (deriv_const _ _)
    filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx
    exact Real.smoothTransition.one_of_one_le (le_of_lt hx)

/-- **A change of coordinate.** The identity is joined through increasing maps, fixed outside
`Ioo l r`, to a map that moves the points of `[l', r']` most of the way to the values of a
monotone map `st`. -/
theorem exists_profile {l l' r' r : ℝ} (hl : l < l') (hr : r' < r) {st : ℝ → ℝ}
    (hst : ContDiff ℝ ∞ st) (hmono : Monotone st) (hlo : ∀ t ∈ Icc l l', t ≤ st t)
    (hhi : ∀ t ∈ Icc r' r, st t ≤ t) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) ∧ (∀ t, φ 0 t = t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, StrictMono (φ s) ∧ ∀ t, 0 < deriv (φ s) t) ∧
      (∀ s, ∀ t ∉ Ioo l r, φ s t = t) ∧ ∀ t ∈ Icc l' r', φ 1 t = t + (1 - κ) * (st t - t) := by
  set u : ℝ → ℝ := fun t => Real.smoothTransition ((t - l) / (l' - l)) with hu
  set d : ℝ → ℝ := fun t => Real.smoothTransition ((r - t) / (r - r')) with hd
  have hS := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
  have huc : ContDiff ℝ ∞ u := hS.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hdc : ContDiff ℝ ∞ d := hS.comp ((contDiff_const.sub contDiff_id).div_const _)
  set β : ℝ → ℝ := fun t => u t * d t with hβ
  have hβc : ContDiff ℝ ∞ β := huc.mul hdc
  have hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hsign : ∀ t, 0 ≤ deriv β t * (st t - t) := by
    intro t
    have hdu : HasDerivAt u (deriv Real.smoothTransition ((t - l) / (l' - l)) * (1 / (l' - l)))
        t :=
      ((hS.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).sub_const l).div_const _)
    have hdd : HasDerivAt d (deriv Real.smoothTransition ((r - t) / (r - r')) * (-1 / (r - r')))
        t :=
      ((hS.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).const_sub r).div_const _)
    have hd' : HasDerivAt β _ t := hdu.mul hdd
    rw [hd'.deriv, add_mul]
    refine add_nonneg ?_ ?_
    · by_cases h : (t - l) / (l' - l) ∈ Icc (0 : ℝ) 1
      · obtain ⟨h0, h1⟩ := h
        rw [le_div_iff₀ (sub_pos.2 hl), zero_mul] at h0
        rw [div_le_iff₀ (sub_pos.2 hl), one_mul] at h1
        exact mul_nonneg (mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
          (by have := sub_pos.2 hl; positivity)) (Real.smoothTransition.nonneg _))
          (sub_nonneg.2 (hlo t ⟨by linarith, by linarith⟩))
      · simp [deriv_smoothTransition_eq_zero h]
    · by_cases h : (r - t) / (r - r') ∈ Icc (0 : ℝ) 1
      · obtain ⟨h0, h1⟩ := h
        rw [le_div_iff₀ (sub_pos.2 hr), zero_mul] at h0
        rw [div_le_iff₀ (sub_pos.2 hr), one_mul] at h1
        refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (Real.smoothTransition.nonneg _) (mul_nonpos_of_nonneg_of_nonpos
            Real.smoothTransition.monotone.deriv_nonneg ?_))
          (sub_nonpos.2 (hhi t ⟨by linarith, by linarith⟩))
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.2 hr).le
      · simp [deriv_smoothTransition_eq_zero h]
  refine ⟨fun s t => t + s * (1 - κ) * β t * (st t - t), ?_, fun t => by simp, fun s hs => ?_,
    fun s t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_snd.add (((contDiff_fst.mul contDiff_const).mul (hβc.comp contDiff_snd)).mul
      ((hst.comp contDiff_snd).sub contDiff_snd))
  · have hpos : ∀ t, 0 < deriv (fun t => t + s * (1 - κ) * β t * (st t - t)) t := fun t => by
      have h : HasDerivAt (fun t => t + s * (1 - κ) * β t * (st t - t))
          (1 + (s * (1 - κ) * deriv β t * (st t - t) + s * (1 - κ) * β t * (deriv st t - 1))) t :=
        (hasDerivAt_id t).add ((((hβc.differentiable (by simp) t).hasDerivAt.const_mul
          (s * (1 - κ))).mul ((hst.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id t))))
      rw [h.deriv]
      have hc : 0 ≤ s * (1 - κ) := mul_nonneg hs.1 (by linarith [hκ.2])
      have hc1 : s * (1 - κ) ≤ 1 - κ := mul_le_of_le_one_left (by linarith [hκ.2]) hs.2
      have hle : s * (1 - κ) * β t ≤ 1 - κ := (mul_le_of_le_one_right hc (hβ01 t).2).trans hc1
      have h1 : 0 ≤ s * (1 - κ) * β t * deriv st t :=
        mul_nonneg (mul_nonneg hc (hβ01 t).1) hmono.deriv_nonneg
      nlinarith [mul_nonneg hc (hsign t), hκ.1]
    exact ⟨strictMono_of_deriv_pos hpos, hpos⟩
  · have h0 : β t = 0 := by
      rcases not_and_or.1 ht with h | h
      · simp only [hβ, hu, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) (sub_pos.2 hl).le), zero_mul]
      · simp only [hβ, hd, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) (sub_pos.2 hr).le), mul_zero]
    simp [h0]
  · have h1 : β t = 1 := by
      simp only [hβ, hu, hd]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hl)).2 (by linarith [ht.1])),
        Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hr)).2 (by linarith [ht.2])),
        mul_one]
    simp [h1]

/-- **Paths in the cross section** carry finitely many distinct points to given ones and stay
distinct. -/
theorem exists_crossPaths {ι : Type*} [Finite ι] {p q : ι → ℝ × ℝ} (hp : Injective p)
    (hq : Injective q) (hpm : ∀ i, p i ∈ crossSection) (hqm : ∀ i, q i ∈ crossSection) :
    ∃ γ : ι → ℝ → ℝ × ℝ, (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, γ i 0 = p i) ∧ (∀ i, γ i 1 = q i) ∧
      ∀ s, (Injective fun i => γ i s) ∧ ∀ i, γ i s ∈ crossSection := by
  set φ : ℝ × ℝ → ℝ × ℝ := fun w =>
    (Real.tan (2 * Real.pi / 3 * w.1), Real.tan (2 * Real.pi * w.2)) with hφdef
  set h : ℝ × ℝ → ℝ × ℝ := fun a =>
    (3 / (2 * Real.pi) * Real.arctan a.1, 1 / (2 * Real.pi) * Real.arctan a.2) with hhdef
  have hpi := Real.pi_pos
  have hφ : ∀ w ∈ crossSection, h (φ w) = w := by
    rintro ⟨u, z⟩ ⟨⟨hu0, hu1⟩, hz0, hz1⟩
    simp only [hhdef, hφdef]
    rw [Real.arctan_tan (by nlinarith) (by nlinarith),
      Real.arctan_tan (by nlinarith) (by nlinarith)]
    exact Prod.ext (by field_simp) (by field_simp)
  have hmem : ∀ a, h a ∈ crossSection := by
    intro a
    have h1 := Real.neg_pi_div_two_lt_arctan a.1
    have h2 := Real.arctan_lt_pi_div_two a.1
    have h3 := Real.neg_pi_div_two_lt_arctan a.2
    have h4 := Real.arctan_lt_pi_div_two a.2
    simp only [hhdef, crossSection, mem_prod, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div] <;>
      first
      | (rw [lt_div_iff₀ (by positivity)]; nlinarith)
      | (rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have hinj : Injective h := fun a b e => by
    simp only [hhdef, Prod.mk.injEq] at e
    exact Prod.ext (Real.arctan_injective (mul_left_cancel₀ (by positivity) e.1))
      (Real.arctan_injective (mul_left_cancel₀ (by positivity) e.2))
  have hhc : ContDiff ℝ ∞ h :=
    (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst)).prodMk
      (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  obtain ⟨Φ, hΦ, -, hiso⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓘(ℝ, ℝ × ℝ))
    (M := ℝ × ℝ) (by simp) (fun x => BoundarylessManifold.isInteriorPoint)
    (x := fun i => φ (p i)) (y := fun i => φ (q i))
    (fun i j e => hp (by rw [← hφ _ (hpm i), ← hφ _ (hpm j)]; exact congrArg h e))
    (fun i j e => hq (by rw [← hφ _ (hqm i), ← hφ _ (hqm j)]; exact congrArg h e))
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hiso.exists_family
  refine ⟨fun i s => h (Ψ s (φ (p i))), fun i => hhc.comp ?_, fun i => ?_, fun i => ?_,
    fun s => ⟨fun i j e => hp ?_, fun i => hmem _⟩⟩
  · exact (hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  · change h (Ψ 0 (φ (p i))) = p i
    rw [h0, hφ _ (hpm i)]
  · change h (Ψ 1 (φ (p i))) = q i
    rw [h1, hΦ i, hφ _ (hqm i)]
  · rw [← hφ _ (hpm i), ← hφ _ (hpm j)]
    exact congrArg h ((Ψ s).injective (hinj e))

/-- **Frames.** Near a time at which a moving vector of the plane does not vanish, linear maps of
the plane that begin at the identity turn it to a positive multiple of `(0, 1)`. -/
theorem exists_frameFamily {m : ℝ → ℝ × ℝ} {O : Set ℝ} (hO : IsOpen O) (hm : ContDiffOn ℝ ∞ m O)
    {t₀ : ℝ} (ht₀ : t₀ ∈ O) (h0 : m t₀ ≠ 0) :
    ∃ (O' : Set ℝ) (A : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ), IsOpen O' ∧ t₀ ∈ O' ∧ O' ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => A p.1 p.2.1 p.2.2) (univ ×ˢ O' ×ˢ univ) ∧
      (∀ t w, A 0 t w = w) ∧ (∀ s t (c : ℝ) w, A s t (c • w) = c • A s t w) ∧
      (∀ s t w, A s t w = 0 → w = 0) ∧ ∀ t ∈ O', ∃ b > (0 : ℝ), A 1 t (m t) = (0, b) := by
  set z : ℂ := ⟨(m t₀).1, (m t₀).2⟩ with hz
  have hz0 : z ≠ 0 := fun h => h0 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  set θ : ℝ := Real.pi / 2 - z.arg with hθ
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ × ℝ → ℝ × ℝ, R = fun s w =>
      (Real.cos (s * θ) * w.1 - Real.sin (s * θ) * w.2,
        Real.sin (s * θ) * w.1 + Real.cos (s * θ) * w.2) := ⟨_, rfl⟩
  have hRc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => R p.1 p.2 := by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.cos (p.1 * θ) :=
      Real.contDiff_cos.comp (contDiff_fst.mul contDiff_const)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.sin (p.1 * θ) :=
      Real.contDiff_sin.comp (contDiff_fst.mul contDiff_const)
    rw [hR]
    exact ((hc.mul contDiff_snd.fst).sub (hs.mul contDiff_snd.snd)).prodMk
      ((hs.mul contDiff_snd.fst).add (hc.mul contDiff_snd.snd))
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ × ℝ, b = fun t => R 1 (m t) := ⟨_, rfl⟩
  have hbc : ContDiffOn ℝ ∞ b O := hb ▸ hRc.comp_contDiffOn (contDiffOn_const.prodMk hm)
  have hb0 : 0 < (b t₀).2 := by
    have h1 : (m t₀).1 = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have h2 : (m t₀).2 = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
    have e : (b t₀).2 = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by
      subst hb hR
      simp only [one_mul, hθ, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, h1, h2]
      ring
    rw [e, Real.cos_sq_add_sin_sq, mul_one]
    exact norm_pos_iff.2 hz0
  refine ⟨O ∩ (fun t => (b t).2) ⁻¹' Ioi 0,
    fun s t w => ((R s w).1 - s * ((b t).1 / (b t).2) * (R s w).2, (R s w).2),
    hbc.continuousOn.snd.isOpen_inter_preimage hO isOpen_Ioi, ⟨ht₀, hb0⟩, inter_subset_left, ?_,
    fun t w => ?_, fun s t c w => ?_, fun s t w hw => ?_, fun t ht => ⟨(b t).2, ht.2, ?_⟩⟩
  · have hR' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => R p.1 p.2.2)
        (univ ×ˢ (O ∩ (fun t => (b t).2) ⁻¹' Ioi 0) ×ˢ univ) :=
      (hRc.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn
    have hb' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => b p.2.1)
        (univ ×ˢ (O ∩ (fun t => (b t).2) ⁻¹' Ioi 0) ×ˢ univ) :=
      hbc.comp contDiff_snd.fst.contDiffOn fun p hp => hp.2.1.1
    exact ((hR'.fst).sub ((contDiff_fst.contDiffOn.mul
      ((hb'.fst).div hb'.snd fun p hp => ne_of_gt (show 0 < (b p.2.1).2 from hp.2.1.2))).mul
        hR'.snd)).prodMk hR'.snd
  · subst hR
    simp
  · subst hR
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    exact Prod.ext (by ring) (by ring)
  · simp only [Prod.mk_eq_zero] at hw
    obtain ⟨h1, h2⟩ := hw
    rw [h2, mul_zero, sub_zero] at h1
    subst hR
    simp only at h1 h2
    have key := Real.sin_sq_add_cos_sq (s * θ)
    refine Prod.ext ?_ ?_
    · change w.1 = 0
      linear_combination Real.cos (s * θ) * h1 + Real.sin (s * θ) * h2 - w.1 * key
    · change w.2 = 0
      linear_combination -Real.sin (s * θ) * h1 + Real.cos (s * θ) * h2 - w.2 * key
  · have e : R 1 (m t) = b t := (congrFun hb t).symm
    have : (b t).2 ≠ 0 := ne_of_gt (show 0 < (b t).2 from ht.2)
    simp only
    rw [e, one_mul, div_mul_cancel₀ _ this, sub_self]

end LatticeConjectures.Skein
