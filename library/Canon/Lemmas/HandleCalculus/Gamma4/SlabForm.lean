/-
In a thin slab a regular sublevel set of a function on ℂ × ℝ is level-preservingly isotopic to one
given by a function which is linear in the height.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.HorizontalIsotopy
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The linear form of a thin slab

Let the surface `F = 0` in `ℂ × ℝ` be regular and let `c` be a level. Near the points where the
surface is tangent to the level it is a graph over the level, so there it can be given by a
function linear in the height; elsewhere it is transversal to the levels. Hence in a thin slab
around `c` a level-preserving isotopy carries it to `g x + (z - c) Λ x = 0`, where `g` has the
signs of `F (·, c)` and `Λ` is supported near the points of tangency.

## Main result

* `HandleCalculus.Gamma4.exists_slabForm`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

/-- The horizontal differential of a function on `ℂ × ℝ`. -/
def horizDeriv (F : ℂ × ℝ → ℝ) (p : ℂ × ℝ) : ℂ →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)

/-- The vertical derivative of a function on `ℂ × ℝ`. -/
def vertDeriv (F : ℂ × ℝ → ℝ) (p : ℂ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

/-- The points of tangency of the zero set of `F` with the level `c`. -/
def tangencies (F : ℂ × ℝ → ℝ) (c : ℝ) : Set ℂ := {x | F (x, c) = 0 ∧ horizDeriv F (x, c) = 0}

/-- A linear functional on the plane vanishing at `1` and `I` is zero. -/
theorem clm_eq_zero_of_one_of_I {T : ℂ →L[ℝ] ℝ} (h1 : T 1 = 0) (hI : T Complex.I = 0) : T = 0 := by
  ext v
  have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul, Complex.re_add_im]
  rw [e, map_add, map_smul, map_smul, h1, hI]
  simp

/-- The horizontal differential is the differential of the restriction to a level. -/
theorem hasFDerivAt_slice {F : ℂ × ℝ → ℝ} {x : ℂ} {z : ℝ} (hF : DifferentiableAt ℝ F (x, z)) :
    HasFDerivAt (fun y => F (y, z)) (horizDeriv F (x, z)) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)

/-- The vertical derivative is the derivative along a vertical line. -/
theorem hasDerivAt_vertical {F : ℂ × ℝ → ℝ} {x : ℂ} {z : ℝ} (hF : DifferentiableAt ℝ F (x, z)) :
    HasDerivAt (fun u => F (x, u)) (vertDeriv F (x, z)) z :=
  hF.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))

/-- **Graph form near the tangencies.** Near the tangencies with a level the zero set is the graph
of a smooth function, and `F` has the sign of `σ (z - φ)` there, where `σ = ±1` is the sign of
the vertical derivative. -/
theorem exists_graphForm {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {c : ℝ}
    (hK : IsCompact (tangencies F c)) {U : Set ℂ} (hU : IsOpen U) (hKU : tangencies F c ⊆ U)
    (hreg : ∀ x ∈ tangencies F c, vertDeriv F (x, c) ≠ 0) :
    ∃ (W : Set ℂ) (δ : ℝ) (φ σ : ℂ → ℝ), IsOpen W ∧ tangencies F c ⊆ W ∧ W ⊆ U ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ φ W ∧ ContDiffOn ℝ ∞ σ W ∧ (∀ x ∈ W, σ x = 1 ∨ σ x = -1) ∧
      ∀ x ∈ W, F (x, φ x) = 0 ∧ |φ x - c| < δ ∧ σ x * vertDeriv F (x, φ x) > 0 ∧
        ∀ z, |z - c| ≤ δ → (F (x, z) < 0 ↔ σ x * (z - φ x) < 0) ∧
          (F (x, z) = 0 ↔ z = φ x) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hv : Continuous (vertDeriv F) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : IsOpen {x : ℂ | vertDeriv F (x, c) ≠ 0} :=
    isOpen_ne_fun (hv.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨V, hV, hKV, hVA⟩ := exists_compact_between hK (hA.inter hU)
    fun x hx => ⟨hreg x hx, hKU hx⟩
  obtain ⟨r, hr, hrne⟩ : ∃ r > 0, ∀ x ∈ V, ∀ z, |z - c| ≤ r → vertDeriv F (x, z) ≠ 0 := by
    have h : ∀ᶠ z in 𝓝 c, ∀ x ∈ V, vertDeriv F (x, z) ≠ 0 := by
      refine hV.eventually_forall_of_forall_eventually fun x hx => ?_
      exact (hv.comp continuous_swap).continuousAt.eventually_ne (hVA hx).1
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos hr, fun x hx z hz =>
      hball (by rw [Real.dist_eq]; linarith) x hx⟩
  let σ : ℂ → ℝ := fun x => if 0 < vertDeriv F (x, c) then 1 else -1
  have hσ : ∀ x ∈ V, ∀ z, |z - c| ≤ r → 0 < σ x * vertDeriv F (x, z) := by
    intro x hx z hz
    have hpre : IsPreconnected (Icc (c - r) (c + r)) := isPreconnected_Icc
    have hcont : ContinuousOn (fun u => vertDeriv F (x, u)) (Icc (c - r) (c + r)) :=
      (hv.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hz' : z ∈ Icc (c - r) (c + r) := by
      rw [abs_le] at hz; exact ⟨by linarith, by linarith⟩
    have hc' : c ∈ Icc (c - r) (c + r) := ⟨by linarith, by linarith⟩
    have hne : ∀ u ∈ Icc (c - r) (c + r), vertDeriv F (x, u) ≠ 0 := fun u hu =>
      hrne x hx u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    simp only [σ]
    split_ifs with hpos
    · rw [one_mul]
      by_contra! hle
      obtain ⟨u, hu, hu0⟩ := hpre.intermediate_value hz' hc' hcont ⟨hle, hpos.le⟩
      exact hne u hu hu0
    · rw [neg_one_mul, neg_pos]
      by_contra! hle
      obtain ⟨u, hu, hu0⟩ := hpre.intermediate_value hc' hz' hcont ⟨not_lt.1 hpos, hle⟩
      exact hne u hu hu0
  have hmono : ∀ x ∈ V, StrictMonoOn (fun u => σ x * F (x, u)) (Icc (c - r) (c + r)) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_const.mul (hF.continuous.comp (continuous_const.prodMk continuous_id)))
        |>.continuousOn) fun u hu => ?_
    rw [((hasDerivAt_vertical (hFd (x, u))).const_mul (σ x)).deriv]
    rw [interior_Icc] at hu
    exact hσ x hx u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  let W : Set ℂ := interior V ∩ {x | σ x * F (x, c - r) < 0 ∧ 0 < σ x * F (x, c + r)}
  have hσsmooth : ∀ x, vertDeriv F (x, c) ≠ 0 → ∀ᶠ y in 𝓝 x, σ y = σ x := fun x hx => by
    have hc : ContinuousAt (fun y => vertDeriv F (y, c)) x :=
      (hv.comp (continuous_id.prodMk continuous_const)).continuousAt
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [hc.eventually_lt_const h] with y hy
      simp [σ, not_lt.2 hy.le, not_lt.2 h.le]
    · filter_upwards [hc.eventually_const_lt h] with y hy
      simp [σ, hy, h]
  have hWopen : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hxA := (hVA (interior_subset hx.1)).1
    have h1 : ∀ᶠ y in 𝓝 x, σ x * F (y, c - r) < 0 :=
      (continuous_const.mul (hF.continuous.comp (continuous_id.prodMk continuous_const)))
        |>.continuousAt.eventually_lt_const hx.2.1
    have h2 : ∀ᶠ y in 𝓝 x, 0 < σ x * F (y, c + r) :=
      (continuous_const.mul (hF.continuous.comp (continuous_id.prodMk continuous_const)))
        |>.continuousAt.eventually_const_lt hx.2.2
    filter_upwards [isOpen_interior.mem_nhds hx.1, hσsmooth x hxA, h1, h2] with y h0 hs ha hb
    exact ⟨h0, by rw [hs]; exact ha, by rw [hs]; exact hb⟩
  have hroot : ∀ x ∈ W, ∃ u ∈ Ioo (c - r) (c + r), σ x * F (x, u) = 0 := fun x hx =>
    intermediate_value_Ioo (by linarith)
      ((continuous_const.mul (hF.continuous.comp (continuous_const.prodMk continuous_id)))
        |>.continuousOn) ⟨hx.2.1, hx.2.2⟩
  choose! φ hφ hφ0 using hroot
  have hσne : ∀ x, σ x ≠ 0 := fun x => by simp only [σ]; split_ifs <;> norm_num
  have hW : ∀ x ∈ W, F (x, φ x) = 0 ∧ |φ x - c| < r ∧ ∀ z, |z - c| ≤ r →
      (F (x, z) < 0 ↔ σ x * (z - φ x) < 0) ∧ (F (x, z) = 0 ↔ z = φ x) := by
    intro x hx
    have h0 : F (x, φ x) = 0 := (mul_eq_zero.1 (hφ0 x hx)).resolve_left (hσne x)
    refine ⟨h0, abs_lt.2 ⟨by linarith [(hφ x hx).1], by linarith [(hφ x hx).2]⟩,
      fun z hz => ?_⟩
    have hz' : z ∈ Icc (c - r) (c + r) := by
      rw [abs_le] at hz; exact ⟨by linarith, by linarith⟩
    have hm := hmono x (interior_subset hx.1)
    have hφ' := Ioo_subset_Icc_self (hφ x hx)
    have hlt : σ x * F (x, z) < 0 ↔ z < φ x := by
      have h := hm.lt_iff_lt hz' hφ'
      simpa [hφ0 x hx] using h
    have heq : F (x, z) = 0 ↔ z = φ x := ⟨fun h => hm.injOn hz' hφ' (by simp [h, h0]),
      fun h => h ▸ h0⟩
    refine ⟨?_, heq⟩
    have hσ2 : σ x = 1 ∨ σ x = -1 := by simp only [σ]; split_ifs <;> simp
    rcases hσ2 with h | h <;> rw [h] at hlt ⊢
    · simpa [sub_neg] using hlt
    · simp only [neg_one_mul, neg_lt_zero, sub_pos] at hlt ⊢
      constructor
      · intro hneg
        rcases lt_trichotomy z (φ x) with h' | h' | h'
        · exact absurd (hlt.2 h') (not_lt.2 hneg.le)
        · exact absurd (heq.2 h') hneg.ne
        · exact h'
      · intro h'
        rcases lt_trichotomy (F (x, z)) 0 with h'' | h'' | h''
        · exact h''
        · exact absurd (heq.1 h'') h'.ne'
        · exact absurd (hlt.1 h'') (not_lt.2 h'.le)
  refine ⟨W, r, φ, σ, hWopen, fun x hx => ?_, fun x hx => (hVA (interior_subset hx.1)).2, hr,
    fun x hx => ?_, fun x hx => ?_, fun x _ => by simp only [σ]; split_ifs <;> simp,
    fun x hx => ⟨(hW x hx).1, (hW x hx).2.1,
      hσ x (interior_subset hx.1) _ (hW x hx).2.1.le, (hW x hx).2.2⟩⟩
  · have hxV := interior_subset (hKV hx)
    have hm := hmono x hxV
    have h0 : σ x * F (x, c) = 0 := by rw [hx.1, mul_zero]
    refine ⟨hKV hx, ?_, ?_⟩
    · rw [← h0]; exact hm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · rw [← h0]; exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  · have hev : ∀ᶠ q in 𝓝 (x, φ x), F q = 0 → q.2 = φ q.1 := by
      have hmem : W ×ˢ Ioo (c - r) (c + r) ∈ 𝓝 (x, φ x) :=
        (hWopen.prod isOpen_Ioo).mem_nhds ⟨hx, hφ x hx⟩
      filter_upwards [hmem] with q hq hq0
      exact ((hW q.1 hq.1).2.2 q.2
        (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)).2.1 hq0
    exact (contDiffAt_of_eventually_root (f := F) (by simp) hF.contDiffAt
      (right_ne_zero_of_mul (hσ x (interior_subset hx.1) _ (hW x hx).2.1.le).ne')
      (hW x hx).1 hev).contDiffWithinAt
  · exact ((contDiffAt_const (c := σ x)).congr_of_eventuallyEq
      (hσsmooth x (hVA (interior_subset hx.1)).1)).contDiffWithinAt

/-- The function which is linear in the height. -/
def linearForm (c : ℝ) (g Λ : ℂ → ℝ) (p : ℂ × ℝ) : ℝ := g p.1 + (p.2 - c) * Λ p.1

/-- The linear form is smooth. -/
theorem contDiff_linearForm {c : ℝ} {g Λ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ) :
    ContDiff ℝ ∞ (linearForm c g Λ) :=
  (hg.comp contDiff_fst).add ((contDiff_snd.sub contDiff_const).mul (hΛ.comp contDiff_fst))

/-- A convex combination of two numbers of one sign has that sign. -/
theorem sign_combination {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hneg : a < 0 ↔ b < 0)
    (hzero : a = 0 ↔ b = 0) :
    ((1 - t) * a + t * b < 0 ↔ a < 0) ∧ ((1 - t) * a + t * b = 0 ↔ a = 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb := hneg.1 ha
    have : (1 - t) * a + t * b < 0 := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa using ha
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) ha.le,
          mul_neg_of_pos_of_neg h hb]
    simp [ha, ha.ne, this, this.ne]
  · have hb := hzero.1 ha
    simp [ha, hb]
  · have hb : 0 < b := lt_of_le_of_ne (not_lt.1 (mt hneg.2 (not_lt.2 ha.le)))
      fun h => ha.ne' (hzero.2 h.symm)
    have : 0 < (1 - t) * a + t * b := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa using ha
      · linarith [mul_nonneg (sub_nonneg.2 ht.2) ha.le, mul_pos h hb]
    simp [not_lt.2 ha.le, ha.ne', not_lt.2 this.le, this.ne']

/-- **The linear form of a thin slab.** A regular zero set with compact sublevel set is carried in
a thin slab around any level, by a compactly supported level-preserving isotopy, to a zero set
linear in the height; the function `g` has the signs of `F (·, c)`, and `Λ` is supported in any
given neighbourhood of the tangencies, is `±1` near them, where the zero set
is the graph of `c - g Λ`, and is nonzero wherever `g` has a critical zero. -/
theorem exists_slabForm {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {K : Set (ℂ × ℝ)}
    (hK : IsCompact K) (hout : ∀ p ∉ K, 0 < F p) {c : ℝ}
    (hreg : ∀ x ∈ tangencies F c, vertDeriv F (x, c) ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hKU : tangencies F c ⊆ U) :
    ∃ (ε : ℝ) (g Λ : ℂ → ℝ) (θ θi : ℝ → ℂ × ℝ → ℂ × ℝ), 0 < ε ∧ ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ Λ ∧ HasCompactSupport Λ ∧ tsupport Λ ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ (tangencies F c), |Λ x| = 1 ∧ F (x, c - g x * Λ x) = 0) ∧
      (∀ x, (F (x, c) < 0 ↔ g x < 0) ∧ (F (x, c) = 0 ↔ g x = 0)) ∧
      (∀ x, g x = 0 → fderiv ℝ g x = 0 → x ∈ tangencies F c) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θi q.1 q.2) ∧ (∀ s p, θi s (θ s p) = p) ∧
      (∀ s p, θ s (θi s p) = p) ∧ (∀ p, θ 0 p = p) ∧ (∀ s p, (θ s p).2 = p.2) ∧
      (∃ L, IsCompact L ∧ ∀ s, ∀ p ∉ L, θ s p = p) ∧
      ∀ p : ℂ × ℝ, |p.2 - c| ≤ ε →
        (F p = 0 ↔ linearForm c g Λ (θ 1 p) = 0) ∧ (F p < 0 ↔ linearForm c g Λ (θ 1 p) < 0) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hhd : Continuous (horizDeriv F) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hKc : IsCompact (tangencies F c) := by
    refine (hK.image continuous_fst).of_isClosed_subset ?_ fun x hx => ⟨(x, c), ?_, rfl⟩
    · exact (isClosed_eq (hF.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const).inter (isClosed_eq (hhd.comp (continuous_id.prodMk continuous_const))
          continuous_const)
    · by_contra h
      exact (hout _ h).ne' hx.1
  obtain ⟨W, δ, φ, σ, hW, hKW, hWU, hδ, hφ, hσ, hσ1, hgraph⟩ :=
    exists_graphForm hF hKc hU hKU hreg
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCW, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hKc hW hKW
  let Λ : ℂ → ℝ := fun x => χ x * σ x
  let B : ℂ → ℝ := fun x => χ x * σ x * (c - φ x)
  have hglob : ∀ f : ℂ → ℝ, ContDiffOn ℝ ∞ f W → ContDiff ℝ ∞ fun x => χ x * f x := by
    intro f hf
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hW.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCW h)] with y hy
      simp [hχ0 y hy]
  have hΛ : ContDiff ℝ ∞ Λ := hglob σ hσ
  have hB : ContDiff ℝ ∞ B := by
    simpa only [B, mul_assoc] using
      hglob (fun x => σ x * (c - φ x)) (hσ.mul (contDiffOn_const.sub hφ))
  let g : ℂ → ℝ := fun x => (1 - χ x) * F (x, c) + B x
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub hχ).mul (hF.comp (contDiff_id.prodMk contDiff_const))).add hB
  let G : ℂ × ℝ → ℝ := fun p => (1 - χ p.1) * F p + (p.2 - c) * Λ p.1 + B p.1
  have hG : ContDiff ℝ ∞ G :=
    (((contDiff_const.sub (hχ.comp contDiff_fst)).mul hF).add
      ((contDiff_snd.sub contDiff_const).mul (hΛ.comp contDiff_fst))).add (hB.comp contDiff_fst)
  have hGsign : ∀ p : ℂ × ℝ, |p.2 - c| ≤ δ → (G p < 0 ↔ F p < 0) ∧ (G p = 0 ↔ F p = 0) := by
    rintro ⟨x, z⟩ hz
    by_cases hx : x ∈ W
    · have h := (hgraph x hx).2.2.2 z hz
      have hσx : σ x ≠ 0 := by rcases hσ1 x hx with h | h <;> simp [h]
      have e : G (x, z) = (1 - χ x) * F (x, z) + χ x * (σ x * (z - φ x)) := by
        simp only [G, Λ, B]; ring
      rw [e]
      exact sign_combination (hχI x) h.1 (h.2.trans (by simp [hσx, sub_eq_zero]))
    · have h0 : χ x = 0 := hχ0 x fun h => hx (hCW h)
      simp [G, Λ, B, h0]
  have hgsign : ∀ x, (F (x, c) < 0 ↔ g x < 0) ∧ (F (x, c) = 0 ↔ g x = 0) := fun x => by
    have h := hGsign (x, c) (by simp [hδ.le])
    simp only [G, sub_self, zero_mul, add_zero] at h
    exact ⟨h.1.symm, h.2.symm⟩
  -- the differential of `g` at its zeros away from the tangencies
  have hgd : ∀ x, g x = 0 → fderiv ℝ g x = 0 → x ∈ tangencies F c := by
    intro x hx hdx
    have h0 : F (x, c) = 0 := (hgsign x).2.2 hx
    refine ⟨h0, ?_⟩
    have hf := hasFDerivAt_slice (hFd (x, c))
    by_cases hxW : x ∈ W
    · have hφx : φ x = c :=
        (((hgraph x hxW).2.2.2 c (by simp [hδ.le])).2.1 h0).symm
      have hφd : HasFDerivAt φ (fderiv ℝ φ x) x :=
        ((hφ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hxW)).hasFDerivAt
      have hvd : HasFDerivAt (fun y => F (y, φ y))
          (horizDeriv F (x, c) + vertDeriv F (x, c) • fderiv ℝ φ x) x := by
        refine ((hFd (x, φ x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk hφd)).congr_fderiv ?_
        rw [hφx]
        ext v
        simp only [horizDeriv, vertDeriv, ContinuousLinearMap.comp_apply, _root_.add_apply,
          _root_.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
        simp [Prod.smul_mk]
      have hzero : horizDeriv F (x, c) + vertDeriv F (x, c) • fderiv ℝ φ x = 0 :=
        hvd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (eventually_of_mem (hW.mem_nhds hxW) fun y hy => (hgraph y hy).1))
      have hσd : HasFDerivAt σ (0 : ℂ →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (σ x) x).congr_of_eventuallyEq ?_
        have hc : ContinuousAt σ x := hσ.continuousOn.continuousAt (hW.mem_nhds hxW)
        filter_upwards [hW.mem_nhds hxW, Metric.eventually_nhds_iff.2
          (Metric.continuousAt_iff.1 hc 1 one_pos)] with y hy hd
        rw [Real.dist_eq] at hd
        rcases hσ1 x hxW with h | h <;> rcases hσ1 y hy with h' | h' <;>
          rw [h, h'] at hd ⊢ <;> norm_num at hd
      have hgd' := ((((hχ.differentiable (by simp) x).hasFDerivAt.const_sub 1).fun_mul hf).fun_add
        (((hχ.differentiable (by simp) x).hasFDerivAt.fun_mul hσd).fun_mul (hφd.const_sub c)))
      have hgd'' : fderiv ℝ g x = (1 - χ x) • horizDeriv F (x, c) -
          (χ x * σ x) • fderiv ℝ φ x := by
        refine (hgd'.congr_fderiv ?_).fderiv
        simp [h0, hφx, sub_eq_add_neg]
      have hvne : 0 < σ x * vertDeriv F (x, c) := by
        have := (hgraph x hxW).2.2.1
        rwa [hφx] at this
      rw [hdx, eq_neg_of_add_eq_zero_left hzero] at hgd''
      have hcoef : ((1 - χ x) * vertDeriv F (x, c) + χ x * σ x) • fderiv ℝ φ x = 0 := by
        rw [eq_comm, ← neg_eq_zero] at hgd''
        rw [← hgd'']
        module
      have hne : (1 - χ x) * vertDeriv F (x, c) + χ x * σ x ≠ 0 := fun h => by
        have h2 : σ x * σ x = 1 := by rcases hσ1 x hxW with h | h <;> simp [h]
        have h3 : (1 - χ x) * (σ x * vertDeriv F (x, c)) + χ x = 0 := by
          linear_combination σ x * h - χ x * h2
        nlinarith [mul_nonneg (sub_nonneg.2 (hχI x).2) hvne.le, (hχI x).1]
      rw [eq_neg_of_add_eq_zero_left hzero,
        (smul_eq_zero.1 hcoef).resolve_left hne, smul_zero, neg_zero]
    · have hev : (fun y => g y) =ᶠ[𝓝 x] fun y => F (y, c) := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hxW (hCW h)] with y hy
        simp [g, B, hχ0 y hy]
      rw [← hf.fderiv, ← hev.fderiv_eq]
      exact hdx
  -- the interpolation
  let Ψ : ℝ × (ℂ × ℝ) → ℝ := fun q => (1 - q.1) * G q.2 + q.1 * linearForm c g Λ q.2
  have hΨ : ContDiff ℝ ∞ Ψ := ((contDiff_const.sub contDiff_fst).mul (hG.comp contDiff_snd)).add
    (contDiff_fst.mul ((contDiff_linearForm hg hΛ).comp contDiff_snd))
  have hΨlev : ∀ (s : ℝ) (x : ℂ), Ψ (s, (x, c)) = g x := fun s x => by
    simp only [Ψ, G, g, linearForm, sub_self, zero_mul, add_zero]; ring
  set O : Set ℂ := interior {x | χ x = 1}
  have hKO : tangencies F c ⊆ O := fun x hx =>
    mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hx))
  set X : Set ℂ := Prod.fst '' K ∪ C
  have hX : IsCompact X := (hK.image continuous_fst).union hC
  have hsq : ContDiff ℝ ∞ (horizSq Ψ) :=
    (((hΨ.fderiv_right (by simp)).clm_apply contDiff_const).pow 2).add
      (((hΨ.fderiv_right (by simp)).clm_apply contDiff_const).pow 2)
  set Bad : Set (ℝ × (ℂ × ℝ)) := (Icc (0 : ℝ) 1 ×ˢ ((X \ O) ×ˢ Icc (c - δ) (c + δ))) ∩
    {q | Ψ q = 0 ∧ horizSq Ψ q = 0}
  have hBad : IsCompact Bad :=
    (isCompact_Icc.prod ((hX.diff isOpen_interior).prod isCompact_Icc)).inter_right
      ((isClosed_eq hΨ.continuous continuous_const).inter
        (isClosed_eq hsq.continuous continuous_const))
  have hBadc : ∀ q ∈ Bad, q.2.2 ≠ c := by
    rintro ⟨s, x, z⟩ ⟨⟨-, ⟨-, hxO⟩, -⟩, h0, hd⟩ rfl
    simp only at hxO h0 hd
    rw [hΨlev] at h0
    refine hxO (hKO (hgd x h0 (clm_eq_zero_of_one_of_I ?_ ?_)))
    all_goals
      have h := (hΨ.differentiable (by simp) (s, (x, z))).hasFDerivAt.comp (f := fun y => (s, (y,
          z)))
        x ((hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)))
      rw [show fderiv ℝ g x = _ from (h.congr_of_eventuallyEq
        (.of_forall fun y => (hΨlev s y).symm)).fderiv]
      have h2 : horizPartial Ψ (s, (x, z)) = 0 ∧ horizPartial' Ψ (s, (x, z)) = 0 := by
        simp only [horizSq] at hd
        constructor <;> nlinarith [sq_nonneg (horizPartial Ψ (s, (x, z))),
          sq_nonneg (horizPartial' Ψ (s, (x, z)))]
    · simpa [horizPartial] using h2.1
    · simpa [horizPartial'] using h2.2
  obtain ⟨ε, hε, hεδ, hεBad⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ q ∈ Bad, ε < |q.2.2 - c| := by
    have hD : IsCompact ((fun q : ℝ × (ℂ × ℝ) => |q.2.2 - c|) '' Bad) :=
      hBad.image (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
    have h0 : (0 : ℝ) ∉ (fun q : ℝ × (ℂ × ℝ) => |q.2.2 - c|) '' Bad := by
      rintro ⟨q, hq, hq0⟩
      exact hBadc q hq (sub_eq_zero.1 (abs_eq_zero.1 hq0))
    obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.1 (hD.isClosed.isOpen_compl.mem_nhds h0)
    refine ⟨min (r / 2) δ, lt_min (half_pos hr) hδ, min_le_right _ _, fun q hq => ?_⟩
    by_contra! hle
    refine hrball ?_ (mem_image_of_mem (fun q : ℝ × (ℂ × ℝ) => |q.2.2 - c|) hq)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_abs]
    linarith [min_le_left (r / 2) δ]
  have hmemX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, Ψ (s, p) = 0 → p.1 ∈ X := by
    rintro s hs ⟨x, z⟩ h0
    by_contra hx
    simp only [X, mem_union, not_or] at hx
    have hχx : χ x = 0 := hχ0 x hx.2
    have h1 : ∀ u, 0 < F (x, u) := fun u => hout _ fun h => hx.1 ⟨_, h, rfl⟩
    simp only [Ψ, G, linearForm, g, B, Λ, hχx] at h0
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; linarith [h1 z]
    · linarith [mul_pos h (h1 c), mul_nonneg (sub_nonneg.2 hs.2) (h1 z).le]
  have hsteady : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, |p.2 - c| ≤ ε → Ψ (s, p) = 0 →
      horizSq Ψ (s, p) ≠ 0 ∨ ∀ᶠ q in 𝓝 (s, p), timePartial Ψ q = 0 := by
    intro s hs p hp h0
    by_cases hO : p.1 ∈ O
    · refine Or.inr ?_
      have hOpen : IsOpen {q : ℝ × (ℂ × ℝ) | q.2.1 ∈ O} :=
        isOpen_interior.preimage (continuous_fst.comp continuous_snd)
      filter_upwards [hOpen.mem_nhds hO] with q hq
      have hev : Ψ =ᶠ[𝓝 q] fun r => G r.2 := by
        filter_upwards [hOpen.mem_nhds hq] with r hr
        have hr1 : χ r.2.1 = 1 := interior_subset (s := {x | χ x = 1}) hr
        simp only [Ψ, G, linearForm, g, hr1]
        ring
      have hd : HasFDerivAt (fun r : ℝ × (ℂ × ℝ) => G r.2)
          ((fderiv ℝ G q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))) q :=
        ((hG.differentiable (by simp)) q.2).hasFDerivAt.comp q hasFDerivAt_snd
      simp [timePartial, hev.fderiv_eq, hd.fderiv]
    · refine Or.inl fun hd => ?_
      have hq : (s, p) ∈ Bad :=
        ⟨⟨hs, ⟨hmemX s hs p h0, hO⟩,
          ⟨by linarith [(abs_le.1 hp).1, hεδ], by linarith [(abs_le.1 hp).2, hεδ]⟩⟩, h0, hd⟩
      exact (hεBad _ hq).not_ge hp
  have hS : IsClosed {z : ℝ | |z - c| ≤ ε} :=
    isClosed_le (continuous_id.sub continuous_const).abs continuous_const
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hlev, hsupp, hkeep⟩ := exists_horizontal_isotopy hΨ hS
    (hX.prod (isCompact_Icc (a := c - ε) (b := c + ε)))
    (fun s hs p (hp : |p.2 - c| ≤ ε) h0 => ⟨hmemX s hs p h0, ⟨by linarith [(abs_le.1 hp).1],
      by linarith [(abs_le.1 hp).2]⟩⟩)
    hsteady
  have hΛC : tsupport Λ ⊆ C := closure_minimal (fun x hx => by
    by_contra h; exact hx (by simp [Λ, hχ0 x h])) hC.isClosed
  refine ⟨ε, g, Λ, θ, θi, hε, hg, hΛ,
    HasCompactSupport.intro hC fun x hx => by simp [Λ, hχ0 x hx],
    fun x hx => hWU (hCW (hΛC hx)), ?_, hgsign, hgd, hθ, hθi, hl, hr, h0, hlev, hsupp,
    fun p hp => ?_⟩
  · filter_upwards [hχ1, hW.mem_nhdsSet.2 hKW] with x h1 h2
    have e : c - g x * Λ x = φ x := by
      rcases hσ1 x h2 with h | h <;> simp [g, B, Λ, h1, h]
    rw [e]
    exact ⟨by rcases hσ1 x h2 with h | h <;> simp [Λ, h1, h], (hgraph x h2).1⟩
  · have h := hkeep 1 ⟨zero_le_one, le_rfl⟩ p hp
    simp only [Ψ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h
    have h' := hGsign p (hp.trans hεδ)
    exact ⟨h'.2.symm.trans h.1, h'.1.symm.trans h.2⟩

end HandleCalculus.Gamma4
