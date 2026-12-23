/-
Identity sectors of functions.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.PointFusion

/-!
# Identity sectors of functions

The fusion of a defect of functions with an identity defect has the points of the defect. The sector
of all these points joins it to the defect: it is a left, respectively right, identity sector.

## Main results

* `FurtherNotions.ConformalNets.isLeftIdentity_pointSector`,
  `FurtherNotions.ConformalNets.isRightIdentity_pointSector`: the two identity sectors.
-/

open ConformalNet ConformalNet.Sector GroupVonNeumann
open ConformalNet.BiInterval (standard)
open scoped ContDiff

noncomputable section

namespace FurtherNotions.ConformalNets

/-- There is a left collapse. -/
theorem exists_isLeftCollapse : ∃ Φ : ℝ → ℝ, IsLeftCollapse Φ := by
  let b : ContDiffBump (-(1 / 6) : ℝ) := ⟨2 / 5, 9 / 20, by norm_num, by norm_num⟩
  have hb : Continuous fun x => b x := b.continuous
  have hn : ∀ x, 0 ≤ b x := fun _ => b.nonneg
  have hv : ∀ u v : ℝ, (∀ x ∈ Set.uIcc u v, 9 / 20 ≤ |x + 1 / 6|) → ∫ x in u..v, b x = 0 := by
    intro u v h
    have e : ∫ x in u..v, b x = ∫ _ in u..v, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx => b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_neg_eq_add]
        exact h x hx)
    rw [e]
    simp
  have hc : 2 / 3 < ∫ x in (-(2 / 3) : ℝ)..(1 / 3), b x := by
    have e : ∫ x in (-(17 / 30) : ℝ)..(7 / 30), b x = ∫ _ in (-(17 / 30) : ℝ)..(7 / 30), (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx => b.one_of_mem_closedBall (by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have h : |x + 1 / 6| ≤ 2 / 5 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add]
        exact h)
    have h : ∫ x in (-(17 / 30) : ℝ)..(7 / 30), b x ≤ ∫ x in (-(2 / 3) : ℝ)..(1 / 3), b x :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        (Filter.Eventually.of_forall hn) (hb.intervalIntegrable _ _)
    rw [e, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hk : ∀ c : ℝ, 2 / 3 < c → ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ k * c = 2 / 3 := fun c hc => by
    have h : 0 < c := by linarith
    have h' : c ≠ 0 := h.ne'
    exact ⟨2 / 3 / c, div_nonneg (by norm_num) h.le, (div_lt_one h).2 hc, by field_simp⟩
  obtain ⟨k, hk₀, hk₁, hkc⟩ := hk _ hc
  let Φ : ℝ → ℝ := fun s => s + 1 / 3 - k * ∫ x in (-(2 / 3) : ℝ)..s, b x
  have hd : ∀ s, HasDerivAt Φ (1 - k * b s) s := fun s => by
    have h₁ := (hasDerivAt_id' s).add_const (1 / 3 : ℝ)
    have h₂ := (hb.integral_hasStrictDerivAt (-(2 / 3)) s).hasDerivAt.const_mul k
    have h₃ := h₁.sub h₂
    exact h₃
  have hpos : ∀ s, 0 < 1 - k * b s := fun s => by
    have h : k * b s ≤ k := mul_le_of_le_one_right hk₀ b.le_one
    linarith
  have e : deriv Φ = fun s => 1 - k * b s := funext fun s => (hd s).deriv
  have hs : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, by
    rw [e]
    exact contDiff_const.sub (contDiff_const.mul b.contDiff)⟩
  have hlo : ∀ s < -(2 / 3) + 1 / 20, Φ s = s + 1 / 3 := fun s hs => by
    have h : ∫ x in (-(2 / 3) : ℝ)..s, b x = 0 := hv _ _ fun x hx => by
      have hx' : x ≤ -(2 / 3) + 1 / 20 := hx.2.trans (sup_le (by norm_num) hs.le)
      exact le_abs.2 (Or.inr (by linarith))
    show s + 1 / 3 - k * ∫ x in (-(2 / 3) : ℝ)..s, b x = s + 1 / 3
    rw [h, mul_zero, sub_zero]
  have hhi : ∀ s > 1 / 3 - 1 / 20, Φ s = s - 1 / 3 := fun s hs => by
    have h : ∫ x in (1 / 3 : ℝ)..s, b x = 0 := hv _ _ fun x hx => by
      have hx' : 1 / 3 - 1 / 20 ≤ x := (le_inf (by norm_num) (le_of_lt hs)).trans hx.1
      exact le_abs.2 (Or.inl (by linarith))
    have h' : (∫ x in (-(2 / 3) : ℝ)..(1 / 3), b x) + ∫ x in (1 / 3 : ℝ)..s, b x =
        ∫ x in (-(2 / 3) : ℝ)..s, b x :=
      intervalIntegral.integral_add_adjacent_intervals (hb.intervalIntegrable _ _)
        (hb.intervalIntegrable _ _)
    show s + 1 / 3 - k * ∫ x in (-(2 / 3) : ℝ)..s, b x = s - 1 / 3
    rw [← h', h, add_zero, hkc]
    ring
  exact ⟨Φ, hs, fun s => (hpos s).trans_eq (hd s).deriv.symm, 1 / 20, by norm_num, hlo, hhi⟩

/-- There is a right collapse. -/
theorem exists_isRightCollapse : ∃ Φ : ℝ → ℝ, IsRightCollapse Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isLeftCollapse
  refine ⟨fun s => -Φ (-s), ?_⟩
  show IsLeftCollapse fun s => - -Φ (- -s)
  simpa only [neg_neg] using hΦ

/-- An increasing function that maps `[-4/3, 4/3]` onto `[-1, 1]`, moved by `c` and restricted to an
interval inside. -/
def collapseEmb {Φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ Φ) (hd : ∀ s, 0 < deriv Φ s)
    (h₁ : Φ (-(4 / 3)) = -1) (h₂ : Φ (4 / 3) = 1) (J : Interval) (c : ℝ) (hl : -(4 / 3) ≤ J.lo + c)
    (hr : J.hi + c ≤ 4 / 3) : Interval.Emb J standard.toInterval :=
  Interval.Emb.ofFun (fun u => Φ (u + c)) (hs.comp (contDiff_id.add contDiff_const))
    (fun u _ => by rw [deriv_comp_add_const]; exact (hd _).ne') fun u hu =>
      have hm := (strictMono_of_deriv_pos hd).monotone
      ⟨h₁.symm.le.trans (hm (by linarith [hu.1])), (hm (by linarith [hu.2])).trans h₂.le⟩

/-- The embeddings of the two parts of the upper half along a left collapse. -/
theorem exists_embs_of_isLeftCollapse {Φ : ℝ → ℝ} (h : IsLeftCollapse Φ) :
    ∃ (l : BiInterval.WhiteEmb standard.leftPart.oriented standard)
      (r : BiInterval.Emb standard.rightPart standard),
      (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3) := by
  obtain ⟨hs, hd, ε, hε, hlo, hhi⟩ := h
  have h₁ : Φ (-(4 / 3)) = -1 := by rw [hlo _ (by linarith)]; norm_num
  have h₂ : Φ (4 / 3) = 1 := by rw [hhi _ (by linarith)]; norm_num
  have h₀ : Φ (1 / 3) = 0 := by rw [hhi _ (by linarith)]; norm_num
  refine ⟨⟨collapseEmb hs hd h₁ h₂ standard.leftPart.oriented (-(1 / 3))
      (by norm_num [BiInterval.oriented, BiInterval.leftPart, standard])
      (by norm_num [BiInterval.oriented, BiInterval.leftPart, standard]), fun u => ?_⟩,
    ⟨collapseEmb hs hd h₁ h₂ standard.rightPart.toInterval (1 / 3)
      (by norm_num [BiInterval.rightPart, standard])
      (by norm_num [BiInterval.rightPart, standard]), ε, hε, fun u hu => ?_⟩, fun u => ?_,
    fun u => rfl⟩
  · have hu : (u : ℝ) ≤ 1 / 3 := u.2.2
    exact (strictMono_of_deriv_pos hd (show (u : ℝ) + -(1 / 3) < 1 / 3 by linarith)).trans_eq h₀
  · exact (hhi _ (by linarith [(abs_lt.1 hu).1])).trans (add_sub_cancel_right _ _)
  · exact congrArg Φ (sub_eq_add_neg _ _).symm

/-- The embeddings of the two parts of the upper half along a right collapse. -/
theorem exists_embs_of_isRightCollapse {Φ : ℝ → ℝ} (h : IsRightCollapse Φ) :
    ∃ (l : BiInterval.Emb standard.leftPart standard)
      (r : BiInterval.BlackEmb standard.rightPart.oriented standard),
      (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3) := by
  obtain ⟨hs, hd, ε, hε, hlo, hhi⟩ := h
  replace hlo : ∀ s < -(2 / 3) + ε, -Φ (-s) = s + 1 / 3 := hlo
  replace hhi : ∀ s > 1 / 3 - ε, -Φ (-s) = s - 1 / 3 := hhi
  have hs' : ContDiff ℝ ∞ Φ := by simpa [Function.comp_def] using (hs.comp contDiff_neg).neg
  have hd' : ∀ s, 0 < deriv Φ s := fun s => by
    have h := hd (-s)
    rwa [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h
  have h₁ : Φ (-(4 / 3)) = -1 := by
    have h := hhi (4 / 3) (by linarith)
    linarith
  have h₂ : Φ (4 / 3) = 1 := by
    have h := hlo (-(4 / 3)) (by linarith)
    rw [neg_neg] at h
    linarith
  have h₀ : Φ (-(1 / 3)) = 0 := by
    have h := hhi (1 / 3) (by linarith)
    linarith
  refine ⟨⟨collapseEmb hs' hd' h₁ h₂ standard.leftPart.toInterval (-(1 / 3))
      (by norm_num [BiInterval.leftPart, standard])
      (by norm_num [BiInterval.leftPart, standard]), ε, hε, fun u hu => ?_⟩,
    ⟨collapseEmb hs' hd' h₁ h₂ standard.rightPart.oriented (1 / 3)
      (by norm_num [BiInterval.oriented, BiInterval.rightPart, standard])
      (by norm_num [BiInterval.oriented, BiInterval.rightPart, standard]), fun u => ?_⟩,
    fun u => ?_, fun u => rfl⟩
  · have h := hhi (1 / 3 - u) (by linarith [(abs_lt.1 hu).2])
    show Φ ((u : ℝ) + -(1 / 3)) = u
    rw [neg_sub] at h
    rw [← sub_eq_add_neg]
    linarith
  · have hu : -(1 / 3 : ℝ) ≤ u := u.2.1
    exact h₀.symm.trans_lt
      (strictMono_of_deriv_pos hd' (show -(1 / 3 : ℝ) < (u : ℝ) + 1 / 3 by linarith))
  · exact congrArg Φ (sub_eq_add_neg _ _).symm

variable {A B : Net} {D F : BicolouredNet A B} {S : Type} {d : S → DefectPoint D}
  {f : S → DefectPoint F}

/-- The sector of all points of a defect of functions is a left identity sector. -/
theorem isLeftIdentity_pointSector {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    (hD : IsPointDefect d) (h : ∀ s, IsFusionPoint φ (d s).white.identity (d s) (f s))
    (hw : ∀ s, (f s).white = (d s).white) (hb : ∀ s, (f s).black = (d s).black) :
    (pointSector f d hw hb).IsLeftIdentity φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isLeftCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_embs_of_isLeftCollapse hΦ
  refine ⟨Φ, hΦ, pointSector d d (fun _ => rfl) fun _ => rfl,
    LinearIsometryEquiv.refl ℂ (GroupL2 S), l, r, isVacuum_pointSector hD, hl, hr, fun x v => ?_,
    fun y v => ?_, fun _ _ => rfl⟩
  · exact congrArg (fun T : GroupL2 S →L[ℂ] GroupL2 S => T v) (multiply_congr fun s =>
      ((d s).natural_white l x).trans ((h s).left standard x).symm)
  · exact congrArg (fun T : GroupL2 S →L[ℂ] GroupL2 S => T v) (multiply_congr fun s =>
      ((d s).natural r y).trans ((h s).right standard y).symm)

/-- The sector of all points of a defect of functions is a right identity sector. -/
theorem isRightIdentity_pointSector {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    (hD : IsPointDefect d) (h : ∀ s, IsFusionPoint φ (d s) (d s).black.identity (f s))
    (hw : ∀ s, (f s).white = (d s).white) (hb : ∀ s, (f s).black = (d s).black) :
    (pointSector f d hw hb).IsRightIdentity φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isRightCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_embs_of_isRightCollapse hΦ
  refine ⟨Φ, hΦ, pointSector d d (fun _ => rfl) fun _ => rfl,
    LinearIsometryEquiv.refl ℂ (GroupL2 S), l, r, isVacuum_pointSector hD, hl, hr, fun x v => ?_,
    fun y v => ?_, fun _ _ => rfl⟩
  · exact congrArg (fun T : GroupL2 S →L[ℂ] GroupL2 S => T v) (multiply_congr fun s =>
      ((d s).natural l x).trans ((h s).left standard x).symm)
  · exact congrArg (fun T : GroupL2 S →L[ℂ] GroupL2 S => T v) (multiply_congr fun s =>
      ((d s).natural_black r y).trans ((h s).right standard y).symm)

end FurtherNotions.ConformalNets
