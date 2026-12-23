/-
Functions that are flat at depth zero of polar coordinates are smooth across the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Descent of flat functions from polar coordinates

Let `F (y, t, u)` be smooth on an open set and vanish at `t = 0` with all its derivatives.  Then
for every `m` the function `(y, z) ↦ ‖z‖ ^ (-m) • F (y, ‖z‖, z / ‖z‖)`, extended by zero at the
origin, is smooth.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.timeDeriv`: the derivative in the depth `t`.
* `Gauge.AxelrodSinger.Parametrix.IsFlat`: all derivatives vanish at depth zero.
* `Gauge.AxelrodSinger.Parametrix.polarDescent`: the function of `(y, z)`.

## Main results

* `Gauge.AxelrodSinger.Parametrix.timeDeriv_iterate_fderiv`: the depth derivatives commute with
  the others.
* `Gauge.AxelrodSinger.Parametrix.isFlat_of_iteratedDeriv_eq_zero`: vanishing of the depth
  derivatives suffices.
* `Gauge.AxelrodSinger.Parametrix.IsFlat.contDiffOn_polarDescent`: smoothness.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {D : Set (Y × ℝ × E)} {F : Y × ℝ × E → W}

/-- The derivative in the depth. -/
def timeDeriv (F : Y × ℝ × E → W) (q : Y × ℝ × E) : W :=
  fderiv ℝ F q (0, 1, 0)

/-- All depth derivatives are smooth. -/
theorem contDiffOn_timeDeriv_iterate (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ∀ k, ContDiffOn ℝ ∞ (timeDeriv^[k] F) D
  | 0 => hF
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((contDiffOn_timeDeriv_iterate hD hF k).fderiv_of_isOpen hD (by simp)).clm_apply
      contDiffOn_const

/-- The depth derivatives are the derivatives along the lines of constant `(y, u)`. -/
theorem iteratedDeriv_time (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ∀ (k : ℕ) {y : Y} {t : ℝ} {u : E}, (y, t, u) ∈ D →
      iteratedDeriv k (fun s => F (y, s, u)) t = timeDeriv^[k] F (y, t, u) := by
  intro k
  induction k with
  | zero => intro y t u _; simp
  | succ k ih =>
    intro y t u hq
    have hc : Continuous fun s : ℝ => ((y, s, u) : Y × ℝ × E) := by fun_prop
    have he : iteratedDeriv k (fun s => F (y, s, u)) =ᶠ[𝓝 t]
        fun s => timeDeriv^[k] F (y, s, u) :=
      eventually_of_mem (hc.continuousAt.preimage_mem_nhds (hD.mem_nhds hq)) fun s hs => ih hs
    rw [iteratedDeriv_succ, he.deriv_eq, Function.iterate_succ_apply']
    have hl : HasDerivAt (fun s : ℝ => ((y, s, u) : Y × ℝ × E)) (0, 1, 0) t :=
      (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
    exact (((contDiffOn_timeDeriv_iterate hD hF k).contDiffAt (hD.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hl |>.deriv

/-- **The depth derivatives commute with the others.** -/
theorem timeDeriv_iterate_fderiv (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) (v : Y × ℝ × E) :
    ∀ (k : ℕ), ∀ q ∈ D,
      timeDeriv^[k] (fun x => fderiv ℝ F x v) q = fderiv ℝ (timeDeriv^[k] F) q v := by
  intro k
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', timeDeriv,
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hD.mem_nhds hq) ih)]
    have hG := contDiffOn_timeDeriv_iterate hD hF k
    set G := timeDeriv^[k] F
    have hd : DifferentiableAt ℝ (fderiv ℝ G) q :=
      ((hG.fderiv_of_isOpen (m := ∞) hD (by simp)).contDiffAt (hD.mem_nhds hq)).differentiableAt
        (by simp)
    have hs : IsSymmSndFDerivAt ℝ G q :=
      (hG.contDiffAt (hD.mem_nhds hq)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    show _ = fderiv ℝ (fun x => fderiv ℝ G x (0, 1, 0)) q v
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hs.eq (0, 1, 0) v

/-- The map is smooth on `D` and all its derivatives vanish at the points of depth zero. -/
structure IsFlat (D : Set (Y × ℝ × E)) (F : Y × ℝ × E → W) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen D
  /-- The map is smooth. -/
  smooth : ContDiffOn ℝ ∞ F D
  /-- The derivatives vanish at depth zero. -/
  vanish : ∀ q ∈ D, q.2.1 = 0 → ∀ n, iteratedFDeriv ℝ n F q = 0

/-- **Vanishing of the depth derivatives makes a map flat.** -/
theorem isFlat_of_iteratedDeriv_eq_zero (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    (h0 : ∀ (y : Y) (u : E), (y, 0, u) ∈ D → ∀ k, iteratedDeriv k (fun t => F (y, t, u)) 0 = 0) :
    IsFlat D F := by
  refine ⟨hD, hF, fun q hq hq0 n => ?_⟩
  have key : ∀ (n : ℕ) (G : Y × ℝ × E → W), ContDiffOn ℝ ∞ G D →
      (∀ x ∈ D, x.2.1 = 0 → ∀ k, timeDeriv^[k] G x = 0) →
      ∀ x ∈ D, x.2.1 = 0 → iteratedFDeriv ℝ n G x = 0 := by
    intro n
    induction n with
    | zero =>
      intro G _ h x hx hx0
      ext m
      simpa using h x hx hx0 0
    | succ n ih =>
      intro G hG h x hx hx0
      ext m
      set v := m (Fin.last n)
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) D := hG.fderiv_of_isOpen hD (by simp)
      have hv : ∀ x ∈ D, x.2.1 = 0 → ∀ k, timeDeriv^[k] (fun z => fderiv ℝ G z v) x = 0 := by
        intro x hx hx0 k
        rw [timeDeriv_iterate_fderiv hD hG v k x hx]
        set H := timeDeriv^[k] G
        have hH : DifferentiableAt ℝ H x :=
          ((contDiffOn_timeDeriv_iterate hD hG k).contDiffAt (hD.mem_nhds hx)).differentiableAt
            (by simp)
        have h1 : fderiv ℝ H x (0, 1, 0) = 0 := by
          have := h x hx hx0 (k + 1)
          rwa [Function.iterate_succ_apply'] at this
        have h2 : fderiv ℝ H x (v.1, 0, v.2.2) = 0 := by
          have hl : HasDerivAt (fun s : ℝ => x + s • ((v.1, 0, v.2.2) : Y × ℝ × E))
              (v.1, 0, v.2.2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              ((v.1, 0, v.2.2) : Y × ℝ × E)).const_add x
          have hz : (fun s : ℝ => H (x + s • ((v.1, 0, v.2.2) : Y × ℝ × E))) =ᶠ[𝓝 0] fun _ => 0 :=
            eventually_of_mem ((hl.continuousAt).preimage_mem_nhds
              (by simpa using hD.mem_nhds hx)) fun s hs => h _ hs (by simp [hx0]) k
          have hc : HasDerivAt (fun s : ℝ => H (x + s • ((v.1, 0, v.2.2) : Y × ℝ × E)))
              (fderiv ℝ H x (v.1, 0, v.2.2)) 0 :=
            HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hH.hasFDerivAt) hl
          exact hc.unique ((hasDerivAt_const (0 : ℝ) (0 : W)).congr_of_eventuallyEq hz)
        have hsplit : v = (v.1, 0, v.2.2) + v.2.1 • ((0, 1, 0) : Y × ℝ × E) := by
          ext <;> simp
        rw [hsplit, map_add, map_smul, h1, h2, smul_zero, add_zero]
      have := congrArg (fun M => M (Fin.init m))
        (ih (fun z => fderiv ℝ G z v) (hfd.clm_apply contDiffOn_const) hv x hx hx0)
      rw [show (fun z => fderiv ℝ G z v) = ContinuousLinearMap.apply ℝ W v ∘ fderiv ℝ G from rfl,
        (ContinuousLinearMap.apply ℝ W v).iteratedFDeriv_comp_left
          (hfd.contDiffAt (hD.mem_nhds hx))
          (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))] at this
      rw [iteratedFDeriv_succ_apply_right]
      simpa using this
  refine key n F hF (fun x hx hx0 k => ?_) q hq hq0
  obtain ⟨y, t, u⟩ := x
  obtain rfl : t = 0 := hx0
  rw [← iteratedDeriv_time hD hF k hx]
  exact h0 y u hx k

namespace IsFlat

/-- A flat map vanishes at depth zero. -/
theorem eq_zero (hF : IsFlat D F) {q : Y × ℝ × E} (hq : q ∈ D) (h0 : q.2.1 = 0) : F q = 0 := by
  simpa using congrArg (fun M => M 0) (hF.vanish q hq h0 0)

/-- A sum of flat maps is flat. -/
theorem add {F' : Y × ℝ × E → W} (hF : IsFlat D F) (hF' : IsFlat D F') :
    IsFlat D fun q => F q + F' q := by
  refine ⟨hF.isOpen, hF.smooth.add hF'.smooth, fun q hq h0 n => ?_⟩
  rw [fun_iteratedFDeriv_add_apply
    ((hF.smooth.contDiffAt (hF.isOpen.mem_nhds hq)).of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    ((hF'.smooth.contDiffAt (hF.isOpen.mem_nhds hq)).of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))), hF.vanish q hq h0 n, hF'.vanish q hq h0 n,
    add_zero]

/-- The derivative of a flat map is flat. -/
theorem fderiv (hF : IsFlat D F) : IsFlat D (fderiv ℝ F) :=
  ⟨hF.isOpen, hF.smooth.fderiv_of_isOpen hF.isOpen (by simp), fun q hq h0 n => norm_eq_zero.1 <| by
    rw [norm_iteratedFDeriv_fderiv, hF.vanish q hq h0 (n + 1), norm_zero]⟩

/-- A bilinear map of a flat and a smooth map is flat. -/
theorem bilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hF : IsFlat D F)
    (B : W →L[ℝ] V →L[ℝ] W') {f : Y × ℝ × E → V} (hf : ContDiffOn ℝ ∞ f D) :
    IsFlat D fun q => B (F q) (f q) := by
  refine ⟨hF.isOpen, ((B.contDiff.comp_contDiffOn hF.smooth).clm_apply hf), fun q hq h0 n => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n hF.isOpen hq]
  refine norm_le_zero_iff.1 ((B.norm_iteratedFDerivWithin_le_of_bilinear hF.smooth hf
    hF.isOpen.uniqueDiffOn hq (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
  rw [iteratedFDerivWithin_of_isOpen i hF.isOpen hq, hF.vanish q hq h0 i]
  simp

/-- A flat map is bounded by every power of the depth near a compact set of depth zero. -/
theorem exists_norm_le_pow {K : Set Y} {δ : ℝ} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    (hD : K ×ˢ (Icc (-δ) δ ×ˢ S) ⊆ D) :
    ∀ (k : ℕ) {F : Y × ℝ × E → W}, IsFlat D F →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t, |t| ≤ δ → ∀ u ∈ S, ‖F (y, t, u)‖ ≤ C * |t| ^ k := by
  intro k
  induction k with
  | zero =>
    intro F hF
    obtain ⟨C, hC⟩ := ((hK.prod (isCompact_Icc.prod hS))).exists_bound_of_continuousOn
      (hF.smooth.continuousOn.mono hD)
    refine ⟨max C 0, le_max_right _ _, fun y hy t ht u hu => ?_⟩
    rw [pow_zero, mul_one]
    exact (hC (y, t, u) ⟨hy, abs_le.1 ht, hu⟩).trans (le_max_left _ _)
  | succ k ih =>
    intro F hF
    have hT : IsFlat D (timeDeriv F) :=
      hF.fderiv.bilinear (ContinuousLinearMap.id ℝ _) (contDiffOn_const (c := (0, 1, 0)))
    obtain ⟨C, hC0, hC⟩ := ih hT
    refine ⟨C, hC0, fun y hy t ht u hu => ?_⟩
    have hmem : ∀ s ∈ uIcc (0 : ℝ) t, |s| ≤ |t| := fun s hs => by
      simpa using abs_sub_left_of_mem_uIcc hs
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s => F (y, s, u)) (timeDeriv F (y, s, u)) s := fun s hs => by
      have hs' : ((y, s, u) : Y × ℝ × E) ∈ D :=
        hD ⟨hy, abs_le.1 ((hmem s hs).trans ht), hu⟩
      exact ((hF.smooth.contDiffAt (hF.isOpen.mem_nhds hs')).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s y).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s u)))
    have hδ : (0 : ℝ) ≤ δ := (abs_nonneg t).trans ht
    have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hd s hs).hasDerivWithinAt)
      (fun s hs => (hC y hy s ((hmem s hs).trans ht) u hu).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (hmem s hs) k) hC0))
      left_mem_uIcc right_mem_uIcc
    rw [hF.eq_zero (hD (show ((y, 0, u) : Y × ℝ × E) ∈ _ from
      ⟨hy, ⟨neg_nonpos.2 hδ, hδ⟩, hu⟩)) rfl, sub_zero, sub_zero, Real.norm_eq_abs] at h
    rwa [pow_succ, ← mul_assoc]

end IsFlat

/-- The function of `(y, z)` that is `‖z‖ ^ (-m) • F (y, ‖z‖, z / ‖z‖)` off the origin and zero
at the origin. -/
def polarDescent (m : ℕ) (F : Y × ℝ × E → W) (p : Y × E) : W :=
  open Classical in
  if p.2 = 0 then 0 else (‖p.2‖ ^ m)⁻¹ • F (p.1, ‖p.2‖, ‖p.2‖⁻¹ • p.2)

/-- The direction of a non-zero vector. -/
theorem hasFDerivAt_direction {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖⁻¹ • x) (‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E -
      (innerSL ℝ (‖z‖⁻¹ • z)).smulRight (‖z‖⁻¹ • z))) z ∧
      HasFDerivAt (fun x : E => ‖x‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hr : HasFDerivAt (fun x : E => ‖x‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v
    simp
    field_simp
  refine ⟨?_, hr⟩
  refine (((hasDerivAt_inv hn).comp_hasFDerivAt z hr).smul (hasFDerivAt_id z)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, smul_eq_mul]
  match_scalars <;> field_simp

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E]

/-- **A flat map descends to a smooth map.** -/
theorem IsFlat.contDiffOn_polarDescent (hF : IsFlat D F) {Ω : Set (Y × E)} (hΩ : IsOpen Ω)
    (hpos : ∀ p ∈ Ω, p.2 ≠ 0 → (p.1, ‖p.2‖, ‖p.2‖⁻¹ • p.2) ∈ D)
    (hzero : ∀ p ∈ Ω, p.2 = 0 → ∀ u : E, ‖u‖ = 1 → (p.1, 0, u) ∈ D) (m : ℕ) :
    ContDiffOn ℝ ∞ (polarDescent m F) Ω := by
  have hsmall : ∀ (m : ℕ) {F : Y × ℝ × E → W}, IsFlat D F → ∀ p ∈ Ω, p.2 = 0 →
      polarDescent m F =O[𝓝 p] fun x => ‖x - p‖ ^ 2 := by
    intro m F hF p hp hp0
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_singleton.prod (isCompact_singleton.prod
      (isCompact_sphere (0 : E) 1))).exists_cthickening_subset_open hF.isOpen
      (show ({p.1} : Set Y) ×ˢ (({0} : Set ℝ) ×ˢ Metric.sphere (0 : E) 1) ⊆ D by
        rintro ⟨y, t, u⟩ ⟨rfl, rfl, hu⟩
        exact hzero p hp hp0 u (by simpa using hu))
    have hbox : Metric.closedBall p.1 δ ×ˢ (Icc (-δ) δ ×ˢ Metric.sphere (0 : E) 1) ⊆ D := by
      rintro ⟨y, t, u⟩ ⟨hy, ht, hu⟩
      refine hsub (Metric.mem_cthickening_of_dist_le _ (p.1, 0, u) δ _ ⟨rfl, rfl, hu⟩ ?_)
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_le hy (max_le (abs_le.2 ht) hδ.le)
    obtain ⟨C, hC0, hC⟩ := hF.exists_norm_le_pow (isCompact_closedBall _ _) (isCompact_sphere _ _)
      hbox (m + 2)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds p hδ] with x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, hp0, dist_zero_right] at hx
    rw [norm_pow, norm_norm]
    unfold polarDescent
    split_ifs with h
    · rw [norm_zero]
      positivity
    · have hn : 0 < ‖x.2‖ := norm_pos_iff.2 h
      have hb := hC x.1 hx.1 ‖x.2‖ (by simpa using hx.2) (‖x.2‖⁻¹ • x.2)
        (by simp [norm_smul, hn.ne'])
      rw [abs_norm] at hb
      rw [norm_smul, norm_inv, norm_pow, norm_norm]
      calc (‖x.2‖ ^ m)⁻¹ * ‖F (x.1, ‖x.2‖, ‖x.2‖⁻¹ • x.2)‖
          ≤ (‖x.2‖ ^ m)⁻¹ * (C * ‖x.2‖ ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = C * ‖x.2‖ ^ 2 := by rw [pow_add]; field_simp
        _ ≤ C * ‖x - p‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le ?_ 2) hC0
            simpa [hp0] using norm_snd_le (x - p)
  have key : ∀ (N : ℕ) (m : ℕ) (F : Y × ℝ × E → W), IsFlat D F →
      ContDiffOn ℝ N (polarDescent m F) Ω := by
    intro N
    induction N with
    | zero =>
      intro m F hF
      refine contDiffOn_zero.2 fun p hp => ContinuousAt.continuousWithinAt ?_
      by_cases h0 : p.2 = 0
      · exact ((hsmall m hF p hp h0).hasFDerivAt (𝕜 := ℝ) (by norm_num)).continuousAt
      · have hd := hasFDerivAt_direction h0
        have hev : polarDescent m F =ᶠ[𝓝 p] fun x => (‖x.2‖ ^ m)⁻¹ •
            F (x.1, ‖x.2‖, ‖x.2‖⁻¹ • x.2) :=
          eventually_of_mem ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds h0)
            fun x hx => if_neg hx
        refine (continuousAt_congr hev).2 (ContinuousAt.smul ?_ ?_)
        · exact ((hd.2.continuousAt.comp continuousAt_snd).pow m).inv₀
            (pow_ne_zero _ (norm_ne_zero_iff.2 h0))
        · exact ((hF.smooth.contDiffAt (hF.isOpen.mem_nhds (hpos p hp h0))).continuousAt).comp
            (f := fun x : Y × E => (x.1, ‖x.2‖, ‖x.2‖⁻¹ • x.2))
            (continuousAt_fst.prodMk ((hd.2.continuousAt.comp continuousAt_snd).prodMk
              (hd.1.continuousAt.comp continuousAt_snd)))
    | succ N ih =>
      intro m F hF
      let H : Y × E → Y × ℝ × E → W := fun v q =>
        (-(m : ℝ) * ⟪q.2.2, v.2⟫) • F q +
          _root_.fderiv ℝ F q (q.2.1 • v.1, q.2.1 * ⟪q.2.2, v.2⟫, v.2 - ⟪q.2.2, v.2⟫ • q.2.2)
      have hH : ∀ v, IsFlat D (H v) := fun v => by
        have hi : ContDiff ℝ ∞ fun q : Y × ℝ × E => ⟪q.2.2, v.2⟫ :=
          (contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const
        refine (hF.bilinear ((ContinuousLinearMap.lsmul ℝ ℝ).flip) (f := fun q =>
          -(m : ℝ) * ⟪q.2.2, v.2⟫) (contDiff_const.mul hi).contDiffOn).add
          (hF.fderiv.bilinear (ContinuousLinearMap.id ℝ _) ?_)
        exact ((((contDiff_fst.comp contDiff_snd).smul contDiff_const).prodMk
          (((contDiff_fst.comp contDiff_snd).mul hi).prodMk
            (contDiff_const.sub (hi.smul (contDiff_snd.comp contDiff_snd)))))).contDiffOn
      have hval : ∀ p ∈ Ω, DifferentiableAt ℝ (polarDescent m F) p ∧
          ∀ v, _root_.fderiv ℝ (polarDescent m F) p v = polarDescent (m + 1) (H v) p := by
        intro p hp
        by_cases h0 : p.2 = 0
        · have h := (hsmall m hF p hp h0).hasFDerivAt (𝕜 := ℝ) (by norm_num : 1 < 2)
          exact ⟨h.differentiableAt, fun v => by simp [h.fderiv, polarDescent, h0]⟩
        · have hn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
          have hd := hasFDerivAt_direction h0
          have hev : polarDescent m F =ᶠ[𝓝 p] fun x => (‖x.2‖ ^ m)⁻¹ •
              F (x.1, ‖x.2‖, ‖x.2‖⁻¹ • x.2) :=
            eventually_of_mem ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds h0)
              fun x hx => if_neg hx
          have hq := hpos p hp h0
          have hrp := hd.2.comp p (hasFDerivAt_snd (p := p))
          have hc : HasFDerivAt (fun x : Y × E => (x.1, ‖x.2‖, ‖x.2‖⁻¹ • x.2))
              ((ContinuousLinearMap.fst ℝ Y E).prod
                (((innerSL ℝ (‖p.2‖⁻¹ • p.2)).comp (ContinuousLinearMap.snd ℝ Y E)).prod
                  ((‖p.2‖⁻¹ • (ContinuousLinearMap.id ℝ E -
                    (innerSL ℝ (‖p.2‖⁻¹ • p.2)).smulRight (‖p.2‖⁻¹ • p.2))).comp
                    (ContinuousLinearMap.snd ℝ Y E)))) p :=
            hasFDerivAt_fst.prodMk (hrp.prodMk (hd.1.comp p hasFDerivAt_snd))
          have h := (((hasDerivAt_inv (pow_ne_zero m hn)).comp_hasFDerivAt p (hrp.pow m)).smul
            (((hF.smooth.contDiffAt (hF.isOpen.mem_nhds hq)).differentiableAt
              (by simp)).hasFDerivAt.comp p hc)).congr_of_eventuallyEq hev
          refine ⟨h.differentiableAt, fun v => ?_⟩
          rw [h.fderiv]
          simp only [polarDescent, if_neg h0, H, add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
          have e : ((v.1, ⟪‖p.2‖⁻¹ • p.2, v.2⟫,
              ‖p.2‖⁻¹ • (v.2 - ⟪‖p.2‖⁻¹ • p.2, v.2⟫ • (‖p.2‖⁻¹ • p.2))) : Y × ℝ × E) =
              ‖p.2‖⁻¹ • ((‖p.2‖ • v.1, ‖p.2‖ * ⟪‖p.2‖⁻¹ • p.2, v.2⟫,
                v.2 - ⟪‖p.2‖⁻¹ • p.2, v.2⟫ • (‖p.2‖⁻¹ • p.2)) : Y × ℝ × E) := by
            simp [smul_smul, hn]
          simp only [Function.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
            ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
            smul_apply, ContinuousLinearMap.smulRight_apply]
          rw [e, map_smul]
          generalize ⟪‖p.2‖⁻¹ • p.2, v.2⟫ = s
          generalize _root_.fderiv ℝ F _ _ = A
          generalize F _ = B
          simp only [smul_eq_mul, nsmul_eq_mul, smul_add, smul_smul]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
            match_scalars <;> field_simp <;> ring
      rw [show ((N + 1 : ℕ) : ℕ∞ω) = (N : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_fderiv_apply hΩ.uniqueDiffOn]
      refine ⟨fun p hp => (hval p hp).1.differentiableWithinAt, by simp, fun v => ?_⟩
      exact (ih (m + 1) (H v) (hH v)).congr fun p hp => by
        rw [fderivWithin_of_isOpen hΩ hp, (hval p hp).2 v]
  exact contDiffOn_infty.2 fun N => key N m F hF

end Gauge.AxelrodSinger.Parametrix

end
