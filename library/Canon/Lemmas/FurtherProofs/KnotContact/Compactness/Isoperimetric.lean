/-
The action of paths near a nondegenerate chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ConeLines
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The isoperimetric inequality near a chord

The action of a path between points of a conical Lagrangian, near a nondegenerate chord, differs
from the length of the chord by at most a constant times the square integral of the contact part of
its velocity.

## Main definition

* `KnotContact.Compactness.Chord.IsControlled`: a chord is nondegenerate with given constants.

## Main result

* `KnotContact.Compactness.exists_abs_action_sub_le`.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {L : Set Phase}

/-- The contact part bounds the motion of the line. -/
theorem norm_fderiv_orientedLine_le {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ‖fderiv ℝ orientedLine x v‖ ≤ (1 + 2 * ‖x.1‖) * ‖contactPart x v‖ := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_orientedLine hx
  rw [hD.fderiv, hDv]
  set a := contactPart x v
  have h1 : ‖a.1‖ ≤ ‖a‖ := _root_.norm_fst_le a
  have h2 : ‖a.2‖ ≤ ‖a‖ := _root_.norm_snd_le a
  have he : ‖‖x.2‖⁻¹ • x.2‖ = 1 := by simp [norm_smul, hx]
  set e := ‖x.2‖⁻¹ • x.2
  have h3 : ‖⟪x.1, a.2⟫ • e‖ ≤ ‖x.1‖ * ‖a‖ := by
    rw [norm_smul, he, mul_one]
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  have h4 : ‖⟪x.1, e⟫ • a.2‖ ≤ ‖x.1‖ * ‖a‖ := by
    rw [norm_smul]
    refine mul_le_mul ((norm_inner_le_norm _ _).trans_eq ?_) h2 (norm_nonneg _) (norm_nonneg _)
    rw [he, mul_one]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le a.1 (⟪x.1, a.2⟫ • e)
    show ‖a.1 - ⟪x.1, a.2⟫ • e‖ + ‖⟪x.1, e⟫ • a.2‖ ≤ _
    linarith
  · show ‖a.2‖ ≤ _
    nlinarith [norm_nonneg x.1, norm_nonneg a]

theorem continuousOn_contactPart {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → Phase}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h0 : MapsTo f s punctured) :
    ContinuousOn (fun t => contactPart (f t) (g t)) s := by
  have h1 : ContinuousOn (fun t => ‖(f t).2‖⁻¹) s :=
    hf.snd.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (h0 ht)
  have h2 : ContinuousOn (fun t => ‖(f t).2‖⁻¹ • (f t).2) s := h1.smul hf.snd
  unfold contactPart
  refine ContinuousOn.prodMk ?_ (h1.smul ?_)
  · exact hg.fst.sub ((hg.fst.inner (𝕜 := ℝ) h2).smul h2)
  · exact hg.snd.sub ((hg.snd.inner (𝕜 := ℝ) h2).smul h2)

section Path

variable {γ v : ℝ → Phase} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
  (hv : ContinuousOn v (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
  (h0 : MapsTo γ (Icc a b) punctured)

include hab hγ hv hd h0

/-- The contact part of the velocity bounds how far the line moves along a path. -/
theorem norm_orientedLine_sub_le {M : ℝ} (hM : ∀ t ∈ Icc a b, ‖(γ t).1‖ ≤ M) :
    ‖orientedLine (γ b) - orientedLine (γ a)‖ ≤
      (1 + 2 * M) * ∫ t in a..b, ‖contactPart (γ t) (v t)‖ := by
  have h1 : ContDiffOn ℝ ∞ orientedLine punctured := fun x hx =>
    (contDiffAt_orientedLine hx).contDiffWithinAt
  have h2 : ContinuousOn (fun t => fderiv ℝ orientedLine (γ t) (v t)) (Icc a b) :=
    ((h1.continuousOn_fderiv_of_isOpen isOpen_punctured (by simp)).comp hγ h0).clm_apply hv
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => orientedLine (γ t)) hab
    (h1.continuousOn.comp hγ h0)
    (fun t ht => ((contDiffAt_orientedLine (h0 (Ioo_subset_Icc_self ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t ht)) (h2.intervalIntegrable_of_Icc hab),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_)
    (((continuousOn_contactPart hγ hv h0).norm.intervalIntegrable_of_Icc hab).const_mul _)
  refine (norm_fderiv_orientedLine_le (h0 (Ioc_subset_Icc_self ht)) (v t)).trans ?_
  have := hM t (Ioc_subset_Icc_self ht)
  gcongr

/-- The action of a path is the change of the position on its line, up to the motion of the
line. -/
theorem abs_action_sub_le (y : Phase) {A : ℝ} (hA : ∀ t ∈ Icc a b, ‖orientedLine (γ t) - y‖ ≤ A) :
    |(∫ t in a..b, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫) -
      (⟪(γ b).1 - y.1, ‖(γ b).2‖⁻¹ • (γ b).2⟫ - ⟪(γ a).1 - y.1, ‖(γ a).2‖⁻¹ • (γ a).2⟫)| ≤
        A * ∫ t in a..b, ‖contactPart (γ t) (v t)‖ := by
  have h1 : ContinuousOn (fun t => ‖(γ t).2‖⁻¹ • (γ t).2) (Icc a b) :=
    (hγ.snd.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (h0 ht)).smul hγ.snd
  have h2 : ContinuousOn (fun t => (γ t).1 - y.1) (Icc a b) := hγ.fst.sub continuousOn_const
  have h3 := continuousOn_contactPart hγ hv h0
  have h4 : ContinuousOn (fun t => ⟪(γ t).1 - y.1, (contactPart (γ t) (v t)).2⟫) (Icc a b) :=
    h2.inner h3.snd
  have h5 : ContinuousOn (fun t => ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫) (Icc a b) := h1.inner hv.fst
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (h2.inner h1)
    (f' := fun t => ⟪(γ t).1 - y.1, (contactPart (γ t) (v t)).2⟫ +
      ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫) (fun t ht => by
      obtain ⟨D, hD, hDv⟩ := hasFDerivAt_direction (h0 (Ioo_subset_Icc_self ht))
      have h7 := ((hasFDerivAt_fst (p := γ t) (𝕜 := ℝ)).comp_hasDerivAt t (hd t ht)).sub_const y.1
      have h8 := h7.inner ℝ (hD.comp_hasDerivAt t (hd t ht))
      rw [hDv, real_inner_comm _ ((ContinuousLinearMap.fst ℝ Space Space) (v t))] at h8
      exact h8) ((h4.add h5).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_add (h4.intervalIntegrable_of_Icc hab)
    (h5.intervalIntegrable_of_Icc hab)] at h6
  rw [← h6, sub_add_cancel_right, abs_neg, ← Real.norm_eq_abs,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_)
    ((h3.norm.intervalIntegrable_of_Icc hab).const_mul _)
  have ht' := Ioc_subset_Icc_self ht
  rw [← inner_orientedLine_fst_sub _ _ (inner_contactPart_snd (h0 ht') (v t))]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul ((le_max_left _ _).trans (hA t ht'))
    (le_max_right _ _) (norm_nonneg _) ((norm_nonneg _).trans (hA t ht')))

end Path

private theorem sq_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set m := (∫ t in a..b, f t) / (b - a) with hm
  have h1 : (∫ t in a..b, f t) = m * (b - a) := (div_mul_cancel₀ _ hba.ne').symm
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have h2 : 0 ≤ ∫ t in a..b, (f t ^ 2 - (2 * m * f t - m ^ 2)) :=
    intervalIntegral.integral_nonneg hab.le fun t _ => by nlinarith [sq_nonneg (f t - m)]
  rw [intervalIntegral.integral_sub hi2 ((hi.const_mul _).sub intervalIntegrable_const),
    intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, h1, smul_eq_mul] at h2
  rw [h1]
  nlinarith

/-- What holds near a covector holds at small relative distance from it. -/
theorem exists_forall_of_relDist_le {x : Phase} (hx : x.2 ≠ 0) {p : Phase → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∃ ε > 0, ∀ y, relDist y x ≤ ε → p y := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / (2 * (1 + ‖x.2‖)), by positivity, fun y hy => h ?_⟩
  rw [le_div_iff₀ (by positivity)] at hy
  have h1 : ‖y.1 - x.1‖ ≤ relDist y x := le_add_of_nonneg_right (by positivity)
  have h2 := norm_snd_sub_le hx y
  have h3 := relDist_nonneg y x
  have h4 := mul_nonneg h3 (norm_nonneg x.2)
  exact max_lt ((dist_eq_norm y.1 x.1).trans_lt (by linarith))
    ((dist_eq_norm y.2 x.2).trans_lt (by linarith))

/-- Near `x₀` the position of the points of `L` on their lines is stationary, with the constant `C`
up to the relative distance `ε`. -/
def IsStationaryAt (L : Set Phase) (x₀ : Phase) (C ε : ℝ) : Prop :=
  ∀ x ∈ L, relDist x x₀ ≤ ε →
    |⟪x.1 - (orientedLine x₀).1, ‖x.2‖⁻¹ • x.2⟫ - ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫| ≤
      C * ‖orientedLine x - orientedLine x₀‖ ^ 2

/-- A chord is nondegenerate with the constants `C` and `ε`. -/
structure Chord.IsControlled (c : Chord L) (C ε : ℝ) : Prop where
  norm_le : ‖c.start.1‖ + c.length ≤ C
  line_le : ∀ x ∈ L, ∀ y ∈ L, relDist x c.start ≤ ε → relDist y (reebFlow c.length c.start) ≤ ε →
    ‖orientedLine x - orientedLine c.start‖ ≤ C * ‖orientedLine x - orientedLine y‖
  start : IsStationaryAt L c.start C ε
  finish : IsStationaryAt L (reebFlow c.length c.start) C ε

theorem Chord.IsControlled.nonneg {c : Chord L} {C ε : ℝ} (h : c.IsControlled C ε) : 0 ≤ C :=
  (add_nonneg (norm_nonneg _) c.length_pos.le).trans h.norm_le

/-- A nondegenerate chord of a conical Lagrangian has such constants. -/
theorem Chord.IsNondegenerate.exists_isControlled (hL : IsLagrangianCone L) {c : Chord L}
    (hc : c.IsNondegenerate) : ∃ C ε : ℝ, 0 < ε ∧ c.IsControlled C ε := by
  obtain ⟨C₁, ε₁, hε₁, h₁⟩ := hc
  have key {x₀ : Phase} (hx₀ : x₀ ∈ L) : ∃ C ε : ℝ, 0 < ε ∧ IsStationaryAt L x₀ C ε := by
    obtain ⟨C, -, h⟩ := hL.eventually_abs_inner_sub_le hx₀
    obtain ⟨ε, hε, h⟩ := exists_forall_of_relDist_le (hL.subset hx₀) h
    exact ⟨C, ε, hε, fun x hx hxε => h x hxε hx⟩
  obtain ⟨C₂, ε₂, hε₂, h₂⟩ := key c.start_mem
  obtain ⟨C₃, ε₃, hε₃, h₃⟩ := key c.finish_mem
  set C := max (max C₁ C₂) (max C₃ (‖c.start.1‖ + c.length))
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃ : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, min ε₁ (min ε₂ ε₃), by positivity, (le_max_right _ _).trans (le_max_right _ _),
    fun x hx y hy hxε hyε => ?_, fun x hx hxε => ?_, fun x hx hxε => ?_⟩
  · exact (h₁ x hx y hy (hxε.trans (min_le_left _ _)) (hyε.trans (min_le_left _ _))).trans
      (by gcongr)
  · exact (h₂ x hx (hxε.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans (by gcongr)
  · exact (h₃ x hx (hxε.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans (by gcongr)

/-- **Isoperimetric inequality.**  The action of a path near a nondegenerate chord differs from its
length by at most a constant times the square integral of the contact part of its velocity.  The
constant depends on those of the chord only. -/
theorem exists_abs_action_sub_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ C' η : ℝ, 0 ≤ C' ∧ 0 < η ∧ ∀ L : Set Phase,
      (∀ x ∈ L, ∀ a : ℝ, 0 < a → scaleFibre a x ∈ L) → ∀ c : Chord L, c.IsControlled C ε →
      ∀ (γ : ℝ → Phase) (s : ℝ), 0 < s → ContDiffOn ℝ 1 γ (Icc 0 Real.pi) →
      γ 0 ∈ L → γ Real.pi ∈ L → (∀ t ∈ Icc 0 Real.pi,
        relDist (γ t) (scaleFibre s (flowCylinder c.start c.length (t * Complex.I))) ≤ η) →
      |(∫ t in (0 : ℝ)..Real.pi, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (deriv γ t).1⟫) - c.length| ≤
        C' * ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (deriv γ t)‖ ^ 2 := by
  set M := C + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set K := 1 + 2 * M with hK
  set A := (C + 1) * K with hA
  set η := min ε (1 / 2) with hη
  have hη₂ : η ≤ 1 / 2 := min_le_right _ _
  refine ⟨(A + (C + C) * A ^ 2) * Real.pi, η, by positivity, by positivity,
    fun L hL c hc γ s hs hγ hγ0 hγπ hγc => ?_⟩
  set x₀ := c.start with hx₀
  set x₁ := reebFlow c.length c.start with hx₁
  have hn : ‖x₀.2‖ = 1 := c.norm_start
  -- the line of the chord
  have hself : ⟪x₀.2, x₀.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hline : orientedLine x₁ = orientedLine x₀ := by
    refine Prod.ext ?_ rfl
    simp only [orientedLine, hx₁, reebFlow, ← hx₀, hn, inv_one, one_smul, inner_add_left,
      real_inner_smul_left, hself]
    module
  have hpos : ⟪x₁.1, ‖x₁.2‖⁻¹ • x₁.2⟫ - ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫ = c.length := by
    simp only [hx₁, reebFlow, ← hx₀, hn, inv_one, one_smul, inner_add_left, real_inner_smul_left,
      hself]
    ring
  have hπ := Real.pi_pos
  have hl := left_mem_Icc.2 hπ.le
  have hr := right_mem_Icc.2 hπ.le
  set v := fun t => derivWithin γ (Icc 0 Real.pi) t with hv
  have hvc : ContinuousOn v (Icc 0 Real.pi) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hπ) le_rfl
  have hvd : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt γ (v t) t := fun t ht =>
    ((hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hcyl (t : ℝ) : flowCylinder x₀ c.length (t * Complex.I) =
      (x₀.1 + (t / Real.pi * c.length) • x₀.2, x₀.2) := by
    simp [flowCylinder]
  have h0 : MapsTo γ (Icc 0 Real.pi) punctured := fun t ht h0 => by
    have h4 : (scaleFibre s (flowCylinder x₀ c.length (t * Complex.I))).2 ≠ 0 := by
      rw [hcyl]
      exact smul_ne_zero hs.ne' (norm_ne_zero_iff.1 (by simp [hn]))
    have h5 := norm_snd_sub_le h4 (γ t)
    rw [h0, zero_sub, norm_neg] at h5
    have h6 := (hγc t ht).trans hη₂
    nlinarith [norm_pos_iff.2 h4]
  have hγM : ∀ t ∈ Icc 0 Real.pi, ‖(γ t).1‖ ≤ M := fun t ht => by
    have h4 := (le_add_of_nonneg_right (by positivity)).trans ((hγc t ht).trans hη₂)
    rw [hcyl] at h4
    have h5 : ‖(t / Real.pi * c.length) • x₀.2‖ ≤ c.length := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (mul_nonneg (div_nonneg ht.1 hπ.le)
        c.length_pos.le)]
      exact mul_le_of_le_one_left c.length_pos.le ((div_le_one hπ).2 ht.2)
    have h6 := norm_le_norm_sub_add (γ t).1 (x₀.1 + (t / Real.pi * c.length) • x₀.2)
    have h8 := hc.norm_le
    have h7 := norm_add_le x₀.1 ((t / Real.pi * c.length) • x₀.2)
    change ‖(γ t).1 - (x₀.1 + (t / Real.pi * c.length) • x₀.2)‖ ≤ _ at h4
    linarith
  set P := ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (v t)‖ with hP
  have hPc : ContinuousOn (fun t => ‖contactPart (γ t) (v t)‖) (Icc 0 Real.pi) :=
    (continuousOn_contactPart hγ.continuousOn hvc h0).norm
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg hπ.le fun t _ => norm_nonneg _
  have hmove : ∀ t ∈ Icc 0 Real.pi, ‖orientedLine (γ t) - orientedLine (γ 0)‖ ≤ K * P := by
    intro t ht
    have h4 : Icc 0 t ⊆ Icc 0 Real.pi := Icc_subset_Icc_right ht.2
    refine (norm_orientedLine_sub_le ht.1 (hγ.continuousOn.mono h4) (hvc.mono h4)
      (fun y hy => hvd y ⟨hy.1, hy.2.trans_le ht.2⟩) (h0.mono_left h4)
      fun y hy => hγM y (h4 hy)).trans ?_
    gcongr
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun t => norm_nonneg _) (hPc.intervalIntegrable_of_Icc hπ.le)
  have hend {t : ℝ} (ht : t ∈ Icc 0 Real.pi) {x : Phase}
      (hx : flowCylinder x₀ c.length (t * Complex.I) = x) :
      relDist (scaleFibre s⁻¹ (γ t)) x ≤ η := by
    have h4 := hγc t ht
    rwa [hx, ← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne'] at h4
  have hstart : relDist (scaleFibre s⁻¹ (γ 0)) x₀ ≤ η := hend hl (by rw [hcyl]; simp)
  have hfinish : relDist (scaleFibre s⁻¹ (γ Real.pi)) x₁ ≤ η := hend hr (by
    rw [hcyl]
    simp [hx₁, reebFlow, hπ.ne', ← hx₀])
  have hs' := inv_pos.2 hs
  have h4 := hc.line_le _ (hL _ hγ0 _ hs') _ (hL _ hγπ _ hs') (hstart.trans (min_le_left _ _))
    (hfinish.trans (min_le_left _ _))
  have h5 := hc.start _ (hL _ hγ0 _ hs') (hstart.trans (min_le_left _ _))
  have h6 := hc.finish _ (hL _ hγπ _ hs') (hfinish.trans (min_le_left _ _))
  rw [orientedLine_scaleFibre hs', orientedLine_scaleFibre hs'] at h4
  rw [orientedLine_scaleFibre hs', direction_scaleFibre hs'] at h5 h6
  rw [hline] at h6
  have h7 : ∀ t ∈ Icc 0 Real.pi, ‖orientedLine (γ t) - orientedLine x₀‖ ≤ A * P := fun t ht => by
    have h8 := norm_sub_le_norm_sub_add_norm_sub (orientedLine (γ t)) (orientedLine (γ 0))
      (orientedLine x₀)
    have h9 : C * ‖orientedLine (γ 0) - orientedLine (γ Real.pi)‖ ≤ C * (K * P) := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hmove _ hr) hC
    have h10 := hmove t ht
    rw [hA]
    linarith
  have h8 := KnotContact.Compactness.abs_action_sub_le hπ.le hγ.continuousOn hvc hvd h0
    (orientedLine x₀) h7
  rw [← hP] at h8
  have h9 : ‖orientedLine (γ 0) - orientedLine x₀‖ ^ 2 ≤ (A * P) ^ 2 := by
    gcongr
    exact h7 _ hl
  have h10 : ‖orientedLine (γ Real.pi) - orientedLine x₀‖ ^ 2 ≤ (A * P) ^ 2 := by
    gcongr
    exact h7 _ hr
  have h11 : |⟪(γ 0).1 - (orientedLine x₀).1, ‖(γ 0).2‖⁻¹ • (γ 0).2⟫ -
      ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫| ≤ C * (A * P) ^ 2 := h5.trans (mul_le_mul_of_nonneg_left h9 hC)
  have h12 : |⟪(γ Real.pi).1 - (orientedLine x₀).1, ‖(γ Real.pi).2‖⁻¹ • (γ Real.pi).2⟫ -
      ⟪x₁.1, ‖x₁.2‖⁻¹ • x₁.2⟫| ≤ C * (A * P) ^ 2 := h6.trans (mul_le_mul_of_nonneg_left h10 hC)
  have h13 : |(∫ t in (0 : ℝ)..Real.pi, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫) - c.length| ≤
      (A + (C + C) * A ^ 2) * P ^ 2 := by
    have h14 : (A + (C + C) * A ^ 2) * P ^ 2 =
        A * P * P + C * (A * P) ^ 2 + C * (A * P) ^ 2 := by ring
    rw [h14, abs_le]
    rw [abs_le] at h8 h11 h12
    constructor <;> linarith
  have h14 := (sq_integral_le hπ hPc).trans_eq (by rw [sub_zero])
  have h15 : ∀ t ∈ Ioo 0 Real.pi, deriv γ t = v t := fun t ht => (hvd t ht).deriv
  have h16 : ∫ t in (0 : ℝ)..Real.pi, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (deriv γ t).1⟫ =
      ∫ t in (0 : ℝ)..Real.pi, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫ :=
    intervalIntegral.integral_congr_Ioo_of_le hπ.le fun t ht => by simp only [h15 t ht]
  have h17 : ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (deriv γ t)‖ ^ 2 =
      ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (v t)‖ ^ 2 :=
    intervalIntegral.integral_congr_Ioo_of_le hπ.le fun t ht => by simp only [h15 t ht]
  rw [h16, h17]
  refine h13.trans ?_
  rw [mul_assoc]
  gcongr

end KnotContact.Compactness
