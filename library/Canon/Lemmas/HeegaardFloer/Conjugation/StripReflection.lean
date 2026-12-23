/-
The reflection of the strip and maps that converge exponentially at its ends.
-/
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The reflection of the strip

The reflection `(s, t) ↦ (1 - s, t)` of the strip corresponds to the reflection `z ↦ -z̄` of the
disk.  It keeps the norms of all derivatives, so the decaying sections and the maps that converge
at an end are preserved.  A smooth function of a map that converges exponentially to a point
converges exponentially as well.

## Main results

* `HeegaardFloer.Conjugation.stripPoint_reflectStrip`: the two reflections correspond.
* `HeegaardFloer.Conjugation.reflectSection_mem_stripSections`: decaying sections are preserved.
* `HeegaardFloer.Conjugation.convergesAtEnd_comp`: functions of converging maps converge.
-/

open Set Filter Metric
open scoped ContDiff Topology ComplexConjugate Pointwise

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

/-- The reflection `(s, t) ↦ (1 - s, t)` of the strip. -/
def reflectStrip (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.1, p.2)

/-- The first component of a reflected point. -/
@[simp] theorem reflectStrip_fst (p : ℝ × ℝ) : (reflectStrip p).1 = 1 - p.1 := rfl

/-- The time of a reflected point. -/
@[simp] theorem reflectStrip_snd (p : ℝ × ℝ) : (reflectStrip p).2 = p.2 := rfl

/-- The reflection is an involution. -/
@[simp] theorem reflectStrip_reflectStrip (p : ℝ × ℝ) : reflectStrip (reflectStrip p) = p :=
  Prod.ext (by simp) rfl

/-- The reflection preserves the strip. -/
@[simp] theorem reflectStrip_mem_strip_iff {p : ℝ × ℝ} : reflectStrip p ∈ strip ↔ p ∈ strip := by
  simp only [HeegaardFloer.strip, mem_prod, mem_univ, and_true, reflectStrip_fst, mem_Icc]
  exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The reflection is smooth. -/
theorem contDiff_reflectStrip : ContDiff ℝ ∞ reflectStrip :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The derivative of the reflection. -/
def reflectDeriv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of the derivative of the reflection. -/
@[simp] theorem reflectDeriv_apply (v : ℝ × ℝ) : reflectDeriv v = (-v.1, v.2) := rfl

/-- The reflection has this derivative everywhere. -/
theorem hasFDerivAt_reflectStrip (p : ℝ × ℝ) : HasFDerivAt reflectStrip reflectDeriv p :=
  (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_sub 1).prodMk hasFDerivAt_snd)

/-- The reflection of the strip is the reflection of the disk. -/
theorem stripPoint_reflectStrip (p : ℝ × ℝ) :
    stripPoint (reflectStrip p) = -conj (stripPoint p) := by
  have hconj : conj (Complex.exp (Complex.I * Real.pi * (p.1 + Complex.I * p.2))) =
      -Complex.exp (Complex.I * Real.pi * ((1 - p.1 : ℝ) + Complex.I * p.2)) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
    rw [show -Complex.exp (Complex.I * Real.pi * ((1 - p.1 : ℝ) + Complex.I * p.2)) =
      Complex.exp (-(Real.pi * Complex.I)) *
        Complex.exp (Complex.I * Real.pi * ((1 - p.1 : ℝ) + Complex.I * p.2)) by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [stripPoint, reflectStrip_fst, reflectStrip_snd, map_div₀, map_mul, map_add, map_neg,
    map_sub, Complex.conj_I, hconj]
  set e := Complex.exp (Complex.I * Real.pi * ((1 - p.1 : ℝ) + Complex.I * p.2))
  ring_nf
  rw [show -Complex.I - e = -(Complex.I + e) by ring, inv_neg]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The reflection keeps the norms of all derivatives. -/
theorem norm_iteratedFDerivWithin_reflectStrip (f : ℝ × ℝ → F) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ strip) :
    ‖iteratedFDerivWithin ℝ n (f ∘ reflectStrip) strip p‖ =
      ‖iteratedFDerivWithin ℝ n f strip (reflectStrip p)‖ := by
  let L : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ :=
    { toLinearEquiv := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
      norm_map' := fun v => by simp [Prod.norm_def] }
  set a : ℝ × ℝ := (1, 0)
  set T : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ univ
  have hL : ∀ v, L v = (-v.1, v.2) := fun v => rfl
  have hpre : L ⁻¹' T = strip := by
    ext v
    simp only [T, mem_preimage, hL, HeegaardFloer.strip, mem_prod, mem_univ, and_true, mem_Icc]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hT : a +ᵥ T = strip := by
    ext v
    simp only [T, a, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_prod, mem_univ, and_true,
      HeegaardFloer.strip, Prod.fst_add, Prod.fst_neg, mem_Icc]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hf : f ∘ reflectStrip = (fun v => f (v + a)) ∘ L := funext fun v => congrArg f
    (Prod.ext (by simp [hL, a, reflectStrip]; ring) (by simp [hL, a, reflectStrip]))
  have hLp : L p + a = reflectStrip p :=
    Prod.ext (by simp [hL, a, reflectStrip]; ring) (by simp [hL, a, reflectStrip])
  have hmem : L p ∈ T := hpre.ge hp
  rw [hf]
  conv_lhs => rw [← hpre]
  rw [L.norm_iteratedFDerivWithin_comp_right _
      ((uniqueDiffOn_Icc (by norm_num)).prod uniqueDiffOn_univ) hmem,
    iteratedFDerivWithin_comp_add_right, hT, hLp]

/-- The derivative of a map read after the reflection. -/
theorem fderivWithin_reflectStrip {f : ℝ × ℝ → F} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hf : DifferentiableWithinAt ℝ f strip (reflectStrip p)) :
    fderivWithin ℝ (f ∘ reflectStrip) strip p =
      (fderivWithin ℝ f strip (reflectStrip p)).comp reflectDeriv :=
  (hf.hasFDerivWithinAt.comp p (hasFDerivAt_reflectStrip p).hasFDerivWithinAt
    fun _ hq => reflectStrip_mem_strip_iff.2 hq).fderivWithin (TR.uniqueDiffOn_strip p hp)

/-- The section read after the reflection, with the opposite sign. -/
def reflectSection {d : ℕ} (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  fun p => c • f (reflectStrip p)

variable {d : ℕ}

/-- Multiples of reflected decaying sections decay. -/
theorem reflectSection_mem_stripTargets (c : ℝ) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) : reflectSection c f ∈ stripTargets d := by
  have hsm : ContDiffOn ℝ ∞ (f ∘ reflectStrip) strip :=
    hf.2.1.comp contDiff_reflectStrip.contDiffOn fun _ hq => reflectStrip_mem_strip_iff.2 hq
  refine ⟨fun p hp => ?_, hsm.const_smul c, fun n => ?_⟩
  · show c • f (reflectStrip p) = 0
    rw [hf.1 _ fun h => hp (reflectStrip_mem_strip_iff.1 h), smul_zero]
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 n
  refine ⟨δ, hδ, ‖c‖ * C, fun p hp => ?_⟩
  rw [show reflectSection c f = c • (f ∘ reflectStrip) from rfl,
    iteratedFDerivWithin_const_smul_apply ((hsm p hp).of_le (by exact_mod_cast le_top))
      TR.uniqueDiffOn_strip hp, norm_smul, norm_iteratedFDerivWithin_reflectStrip f n hp,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ (reflectStrip_mem_strip_iff.2 hp)) (norm_nonneg c)

/-- Multiples of reflected sections that are real on the edges are real there. -/
theorem reflectSection_mem_stripSections (c : ℝ) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripSections d) : reflectSection c f ∈ stripSections d := by
  have hreal : ∀ v ∈ realVectors d, c • v ∈ realVectors d := fun v hv k => by simp [hv k]
  refine ⟨reflectSection_mem_stripTargets c hf.1, fun t => ⟨?_, ?_⟩⟩
  · exact hreal _ (by rw [show reflectStrip (0, t) = (1, t) by simp [reflectStrip]]; exact (hf.2 t).2)
  · exact hreal _ (by rw [show reflectStrip (1, t) = (0, t) by simp [reflectStrip]]; exact (hf.2 t).1)

/-- A map that converges at an end converges there after the reflection, and so do its
multiples. -/
theorem convergesAtEnd_reflectStrip {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ}
    (hf : ConvergesAtEnd f l σ) :
    ConvergesAtEnd (fun p => f (reflectStrip p)) (fun s => l (1 - s)) σ := fun n => by
  obtain ⟨δ, hδ, C, R, hC⟩ := hf n
  refine ⟨δ, hδ, C, R, fun p hp hpR => ?_⟩
  refine (norm_iteratedFDerivWithin_reflectStrip (fun q => f q - l q.1) n hp).trans_le ?_
  exact hC (reflectStrip p) (reflectStrip_mem_strip_iff.2 hp) hpR

/-- The negative of a converging map converges. -/
theorem convergesAtEnd_neg {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (hf : ConvergesAtEnd f l σ) :
    ConvergesAtEnd (fun p => -f p) (fun s => -l s) σ := fun n => by
  obtain ⟨δ, hδ, C, R, hC⟩ := hf n
  refine ⟨δ, hδ, C, R, fun p hp hpR => ?_⟩
  rw [show (fun q => -f q - -l q.1) = -(fun q : ℝ × ℝ => f q - l q.1) from
      funext fun q => by simp; abel,
    iteratedFDerivWithin_neg_apply TR.uniqueDiffOn_strip hp, norm_neg]
  exact hC p hp hpR

/-- Two converging maps that are smooth near the end converge as a pair. -/
theorem convergesAtEnd_prodMk {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → F} {g : ℝ × ℝ → G} {a : F} {b : G} {σ : ℤˣ} {R : ℝ}
    (hfs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞ f strip p)
    (hgs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞ g strip p)
    (hf : ConvergesAtEnd f (fun _ => a) σ) (hg : ConvergesAtEnd g (fun _ => b) σ) :
    ConvergesAtEnd (fun p => (f p, g p)) (fun _ => (a, b)) σ := fun n => by
  obtain ⟨δ₁, hδ₁, C₁, R₁, h₁⟩ := hf n
  obtain ⟨δ₂, hδ₂, C₂, R₂, h₂⟩ := hg n
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, |C₁| + |C₂|, max R (max R₁ R₂), fun p hp hpR => ?_⟩
  have hs := (le_max_left R (max R₁ R₂)).trans hpR
  have hw : ∀ {C δ : ℝ}, min δ₁ δ₂ ≤ δ →
      C * Real.exp (-δ * |p.2|) ≤ |C| * Real.exp (-(min δ₁ δ₂) * |p.2|) := fun {C δ} hδ =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [abs_nonneg p.2]))
        (abs_nonneg C))
  rw [show (fun q => (f q, g q) - (a, b)) = fun q => (f q - a, g q - b) from rfl,
    iteratedFDerivWithin_prodMk (((hfs p hp hs).sub contDiffWithinAt_const).of_le le_rfl)
      ((hgs p hp hs).sub contDiffWithinAt_const) TR.uniqueDiffOn_strip hp
      (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod, add_mul]
  refine max_le ((h₁ p hp ((le_max_left _ _).trans ((le_max_right _ _).trans hpR))).trans
    ((hw (min_le_left _ _)).trans (le_add_of_nonneg_right (by positivity)))) ?_
  exact (h₂ p hp ((le_max_right _ _).trans ((le_max_right _ _).trans hpR))).trans
    ((hw (min_le_right _ _)).trans (le_add_of_nonneg_left (by positivity)))

/-- **A smooth function of a map converging exponentially to a point converges exponentially.** -/
theorem convergesAtEnd_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ × ℝ → E} {φ : ℝ × ℝ → F} {c : E} {G : ℝ × E → F} {σ : ℤˣ}
    {ρ R : ℝ} (hρ : 0 < ρ) (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ ball c ρ))
    (hsm : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞ f strip p)
    (hf : ConvergesAtEnd f (fun _ => c) σ)
    (hφ : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → φ p = G (p.1, f p)) :
    ConvergesAtEnd φ (fun s => G (s, c)) σ := by
  obtain ⟨δ, hδ, C, R₀, hC⟩ := hf 0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul |C|).eventually_le_const (half_pos hρ))
  set T := max (max R R₀) T₀
  have hσ : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * (Transverse.endMap σ p).2 = p.2 := fun p => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Transverse.endMap_apply]
  have habs : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := fun p => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have hdist : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p - c‖ ≤ |C| * Real.exp (-δ * |p.2|) :=
    fun p hp hpT => by
      have h := hC p hp (((le_max_right _ _).trans (le_max_left _ _)).trans hpT)
      rw [norm_iteratedFDerivWithin_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hsmall : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p - c‖ ≤ ρ / 2 := fun p hp hpT =>
    (hdist p hp hpT).trans (hT₀ _ ((le_max_right _ _).trans (hpT.trans (habs p))))
  set g := f ∘ Transverse.endMap σ
  have hgs : ContDiffOn ℝ ∞ g (halfStrip T) := fun p hp => by
    refine (hsm _ (Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip T hp)) ?_).comp p
      (Transverse.endMap σ).contDiff.contDiffWithinAt fun q hq =>
        Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip T hq)
    rw [hσ]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans hp.2
  have hgb : HasBoundedDerivs g (T + 1) := by
    have hsub : halfStrip (T + 1) ⊆ halfStrip T :=
      prod_mono Subset.rfl (Ici_subset_Ici.2 (le_add_of_nonneg_right zero_le_one))
    refine ⟨hgs.mono hsub, fun n => ?_⟩
    obtain ⟨δ', hδ', C', R', hC'⟩ := hf n
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := T + 1) (b := max R' (T + 1)))).exists_bound_of_continuousOn
      ((hgs.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
        (uniqueDiffOn_halfStrip T)).mono fun p hp =>
          ⟨hp.1, show T ≤ p.2 by linarith [hp.2.1]⟩)
    refine ⟨max B (|C'| + ‖c‖), fun p hp => ?_⟩
    have hpT : T < p.2 := by linarith [show T + 1 ≤ p.2 from hp.2]
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip _) (uniqueDiffOn_halfStrip T)
      (hgs.of_le (by exact_mod_cast le_top)) hp]
    rcases le_or_gt p.2 (max R' (T + 1)) with h | h
    · exact (hB p ⟨hp.1, hp.2, h⟩).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have hps : Transverse.endMap σ p ∈ strip :=
      Transverse.endMap_mem_strip σ ⟨hp.1, mem_univ _⟩
    rw [iteratedFDerivWithin_halfStrip g n hpT,
      show (Icc 0 1 ×ˢ univ : Set (ℝ × ℝ)) = strip from rfl,
      Transverse.norm_iteratedFDerivWithin_endMap f σ n ⟨hp.1, mem_univ _⟩]
    have hd := hC' _ hps (by rw [hσ]; exact ((le_max_left _ _).trans h.le))
    have hfs : ContDiffWithinAt ℝ n f strip (Transverse.endMap σ p) :=
      (hsm _ hps (by
        rw [hσ]; exact (((le_max_left _ _).trans (le_max_left _ _)).trans hpT.le))).of_le
        (by exact_mod_cast le_top)
    have hb : ‖iteratedFDerivWithin ℝ n (fun q => f q - c) strip (Transverse.endMap σ p)‖ ≤ |C'| :=
      hd.trans ((mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2
          (by nlinarith [abs_nonneg (Transverse.endMap σ p).2]))))
    rcases n with _ | n
    · rw [norm_iteratedFDerivWithin_zero] at hb ⊢
      calc ‖f (Transverse.endMap σ p)‖ = ‖(f (Transverse.endMap σ p) - c) + c‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb le_rfl)
    · rw [show (fun q => f q - c) = f - fun _ => c from rfl,
        iteratedFDerivWithin_sub_apply hfs contDiffWithinAt_const TR.uniqueDiffOn_strip hps,
        iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n)] at hb
      simp only [Pi.zero_apply, sub_zero] at hb
      exact hb.trans (le_add_of_nonneg_right (norm_nonneg c))
  obtain ⟨hcomp, L, hL⟩ := Transverse.hasBoundedDerivs_comp_static (half_pos hρ).le
    (half_lt_self hρ) hG
  refine Transverse.convergesAtEnd_of_decay σ (T := T + 1) (Transverse.hasBoundedDerivs_congr
      (hcomp hgb fun p hp => hsmall _ (Transverse.endMap_mem_strip σ
        (Transverse.halfStrip_subset_strip _ hp)) (by rw [hσ]; linarith [show T + 1 ≤ p.2 from hp.2]))
      fun p hp => ?_)
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_ball_self hρ⟩)
    hδ (C := |L| * |C|) fun p hp hpT => ?_
  · show φ (Transverse.endMap σ p) = G (p.1, g p)
    rw [hφ _ (Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip _ hp))
      (by rw [hσ]; linarith [show T + 1 ≤ p.2 from hp.2, le_max_left (max R R₀) T₀,
        le_max_left R R₀])]
    simp [g, Transverse.endMap_apply]
  · have hT : T ≤ ((σ : ℤ) : ℝ) * p.2 := by linarith
    rw [hφ p hp (((le_max_left _ _).trans (le_max_left _ _)).trans hT)]
    refine (hL p.1 hp.1 (f p) (hsmall p hp hT)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self L) (hdist p hp hT) (norm_nonneg _) (abs_nonneg L)

end Conjugation
end HeegaardFloer
