/-
A circle in which a strip crosses a level bounds in the level a disc off the lines.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.RayLoop
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripMap
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Jordan.SmoothDisc

/-!
# The disc of a circle of the strip in its level

In its level the image of such a circle is a smooth Jordan curve of the open unit disc.  A line
through its disc would cross it once and transversally, so the straightened position would wind
around the point of the line along the circle; but there it lies on a ray or on a parallel line.
A connected part of the level of the strip that reaches the side misses the disc as well.

## Main result

* `FloerLinks.GrigsbyNi.IsStripDirection.exists_levelDisc`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable {ι : Type*} {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ} {P : ι → ℂ} {x y : ι → ℝ} {k : ι}
  {e : ℂ} {X δ : ℝ}

/-- **The disc in the level.**  The circle `ψ '' sphere 0 1` lies in the open strip on a level and,
within it, apart from the compact set `rest`.  Its image bounds in the level a disc which is in the
open cylinder, off the lines and off the connected parts of the level that reach the side. -/
theorem IsStripDirection.exists_levelDisc (hd : IsStripDirection Ψ ρ P k e X δ)
    (hP : IsCrossedByLines Ψ ρ P x y) {c : ℝ} (hc : c = 0 ∨ c = 1) (ψ : ℂ ≃ₘ[ℝ] ℂ)
    (hre : ∀ u ∈ ψ '' sphere 0 1, u.re ∈ Ioo 0 X)
    (hlev : ∀ u ∈ ψ '' sphere 0 1, (stripMap Ψ (P k) e u).2 = c) {rest : Set ℂ}
    (hrest : IsCompact rest) (hrestc : ∀ v ∈ rest, (stripMap Ψ (P k) e v).2 = c)
    (hdisj : Disjoint rest (ψ '' sphere 0 1))
    (hcover : ∀ v : ℂ, v.re ∈ Ioo 0 X → (stripMap Ψ (P k) e v).2 = c →
      v ∈ ψ '' sphere 0 1 ∨ v ∈ rest) :
    ∃ (α : ℂ → ℂ) (O : Set ℂ), ContDiff ℝ ∞ α ∧ IsOpen O ∧ closedBall 0 1 ⊆ O ∧ InjOn α O ∧
      (∀ z ∈ O, Injective (fderiv ℝ α z)) ∧
      α '' sphere 0 1 = (fun u => (stripMap Ψ (P k) e u).1) '' (ψ '' sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖α z‖ < 1 ∧ (∀ j t, Ψ (P j, t) ≠ (α z, c)) ∧
        ∀ A : Set ℂ, IsPreconnected A → (∀ w ∈ A, (stripMap Ψ (P k) e w).2 = c) →
          Disjoint A (ψ '' sphere 0 1) → (X : ℂ) + (c : ℂ) * Complex.I ∈ A →
            ∀ v ∈ A, stripMap Ψ (P k) e v ≠ (α z, c) := by
  classical
  set f := stripMap Ψ (P k) e
  set C := ψ '' sphere 0 1
  have hfs : ContDiff ℝ ∞ f := contDiff_stripMap Ψ (P k) e
  have hfst : ∀ u v, (f u).2 = c → (f v).2 = c → (f u).1 = (f v).1 → u = v := fun u v hu hv huv =>
    injective_stripMap Ψ (P k) hd.ne_zero (Prod.ext huv (hu.trans hv.symm))
  have hmem : ∀ ζ : Circle, ψ ζ ∈ C := fun ζ =>
    mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ))
  set γ : Circle → ℂ := fun ζ => (f (ψ ζ)).1
  have hγ : Continuous γ :=
    (continuous_fst.comp (hfs.continuous.comp ψ.continuous)).comp continuous_subtype_val
  have hγi : Injective γ := fun a b hab => Circle.coe_injective (ψ.injective
    (hfst _ _ (hlev _ (hmem a)) (hlev _ (hmem b)) hab))
  have hγr : range γ = (fun u => (f u).1) '' C := by
    rw [image_image, ← Jordan.range_coe_circle, ← range_comp]
    rfl
  -- the straightened position in the level
  set φ : ℂ → ℂ := fun z => (Ψ.symm (z, c)).1
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_fst.comp (Ψ.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
  set ξ : ℂ → ℝ := fun z => ((φ z - P k) * conj e).re
  have hbase : ∀ v, (f v).2 = c → φ (f v).1 = P k + v.re • e := fun v hv => by
    show (Ψ.symm ((f v).1, c)).1 = _
    rw [show ((f v).1, c) = f v from Prod.ext rfl hv.symm]
    exact congrArg Prod.fst (symm_stripMap Ψ (P k) e v)
  have hξ : ∀ v, (f v).2 = c → ξ (f v).1 = v.re := fun v hv => by
    simp only [ξ, hbase v hv]
    exact (lineDist_add_smul hd.norm _ _).2
  have hcurve : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p := by
    rintro _ ⟨ζ, rfl⟩
    have hu := hlev _ (hmem ζ)
    refine ⟨{z | ξ z ∈ Ioo 0 X} ∩ ((fun v => (f v).1) '' rest)ᶜ,
      fun z => lineDist e (P k) (φ z), ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (isOpen_Ioo.preimage (Complex.continuous_re.comp ((hφs.continuous.sub
        continuous_const).mul continuous_const))).inter
          (hrest.image (continuous_fst.comp hfs.continuous)).isClosed.isOpen_compl
    · show ξ (f (ψ ζ)).1 ∈ Ioo 0 X
      rw [hξ _ hu]
      exact hre _ (hmem ζ)
    · rintro ⟨v, hv, hve⟩
      obtain rfl := hfst v (ψ ζ) (hrestc v hv) hu hve
      exact hdisj.le_bot ⟨hv, hmem ζ⟩
    · exact (Complex.imCLM.contDiff.comp
        ((hφs.sub contDiff_const).mul contDiff_const)).contDiffOn
    · exact hd.regular c hc _ ⟨(ψ ζ).re, (hre _ (hmem ζ)).1, hbase _ hu⟩
    · ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨ξ', rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        show lineDist e (P k) (φ (f (ψ ξ')).1) = 0
        rw [hbase _ (hlev _ (hmem ξ'))]
        exact (lineDist_add_smul hd.norm _ _).1
      · rintro ⟨hz0 : lineDist e (P k) (φ z) = 0, hzξ, hzr⟩
        refine ⟨?_, hzξ, hzr⟩
        set v : ℂ := ⟨ξ z, (Ψ.symm (z, c)).2⟩
        have hfv : f v = (z, c) := by
          show Ψ (P k + v.re • e, v.im) = (z, c)
          rw [show (P k + v.re • e, v.im) = Ψ.symm (z, c) from
            Prod.ext (eq_add_smul_of_lineDist_eq_zero hd.norm hz0).symm rfl, Ψ.apply_symm_apply]
        rcases hcover v hzξ (congrArg Prod.snd hfv) with ⟨w, hw, hwv⟩ | hv
        · exact ⟨⟨w, hw⟩, by simp [γ, hwv, hfv]⟩
        · exact absurd ⟨v, hv, congrArg Prod.fst hfv⟩ hzr
  obtain ⟨α, O, hα, hO, hαO, hαi, hαd, hαs, -, hαc⟩ := PlaneCurve.exists_smoothDisc hγ hγi hcurve
  refine ⟨α, O, hα, hO, hαO, hαi, hαd, hαs.trans hγr, fun z hz => ?_⟩
  have hball : range γ ⊆ ball 0 1 := by
    rintro _ ⟨ζ, rfl⟩
    exact mem_ball_zero_iff.2
      (hd.norm_fst_lt hP ⟨(hre _ (hmem ζ)).1.le, (hre _ (hmem ζ)).2⟩)
  have hcellb : Jordan.cell (range γ) ⊆ ball 0 1 := by
    rintro v (hv | hv)
    · by_contra hb
      exact (Jordan.disjoint_inside_outside _).le_bot
        ⟨hv, Jordan.compl_ball_subset_outside (isCompact_range hγ) hball hb⟩
    · exact hball hv
  have hzb : α z ∈ ball 0 1 := hcellb (hαc.subset (mem_image_of_mem α hz))
  refine ⟨mem_ball_zero_iff.1 hzb, fun j t hqt => ?_, fun A hAp hAh hAC hr v hv hve => ?_⟩
  · -- the point of a line would be the only zero
    have hzu : ∀ w ∈ closedBall (0 : ℂ) 1, φ (α w) = P j → w = z := fun w hw hwe => by
      have h1 : Ψ (P j, (Ψ.symm (α w, c)).2) = (α w, c) := by
        rw [show (P j, (Ψ.symm (α w, c)).2) = Ψ.symm (α w, c) from Prod.ext hwe.symm rfl,
          Ψ.apply_symm_apply]
      have e1 := ((hP.height hc j _).1).1 (congrArg Prod.snd h1)
      have e2 := ((hP.height hc j t).1).1 (congrArg Prod.snd hqt)
      rw [e1, ← e2, hqt] at h1
      exact hαi (hαO hw) (hαO hz) (congrArg Prod.fst h1).symm
    have hφz : φ (α z) = P j := by simp [φ, ← hqt]
    have hrimval : ∀ w ∈ sphere (0 : ℂ) 1, ∃ u ∈ C, φ (α w) = P k + u.re • e := fun w hw => by
      obtain ⟨u, hu, hue⟩ := (hαs.trans hγr).subset (mem_image_of_mem α hw)
      refine ⟨u, hu, ?_⟩
      rw [← hue]
      exact hbase u (hlev u hu)
    have hzlt : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun heq => by
      obtain ⟨u, hu, hue⟩ := hrimval z (mem_sphere_zero_iff_norm.2 heq)
      obtain ⟨-, hu0⟩ := hd.eq_of_mem_line (w := u) (i := j) (t := u.im)
        (by rw [← hφz, hue]; rfl)
      exact (hre u hu).1.ne' hu0
    set s : ℝ := ((P k - P j) * conj e).im
    refine false_of_loop_in_halfPlane (g := fun w => φ (α w) - P j)
      ((hφs.comp hα).sub contDiff_const) hzlt (sub_eq_zero.2 hφz) ?_
      (fun w hw hw0 => hzu w hw (sub_eq_zero.1 hw0)) (if j = k then e else s • (Complex.I * e))
      fun w hw => ?_
    · rw [fderiv_sub_const, show (fun w => φ (α w)) = φ ∘ α from rfl, fderiv_comp z
        (hφs.differentiable (by simp) _) (hα.differentiable (by simp) z)]
      exact (hP.injective_fderiv_fst_symm hc j hqt).comp (hαd z (hαO hz))
    · obtain ⟨u, hu, hue⟩ := hrimval w hw
      rw [hue]
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, (lineDist_add_smul hd.norm _ _).2]
        exact (hre u hu).1
      · rw [if_neg hjk]
        have hs0 : s ≠ 0 := fun hs => hjk (hd.line j (by
          show ((P j - P k) * conj e).im = 0
          rw [← neg_sub, neg_mul, Complex.neg_im, neg_eq_zero]
          exact hs)).symm
        have h1 : ((P k + u.re • e - P j) * conj e).im = s := by
          have h := (lineDist_add_smul hd.norm (P k) u.re).1
          rw [lineDist] at h
          rw [show P k + u.re • e - P j = (P k - P j) + (P k + u.re • e - P k) by ring, add_mul,
            Complex.add_im, h, add_zero]
        have hgoal : ((P k + u.re • e - P j) * conj (s • (Complex.I * e))).re = s * s := by
          rw [Complex.real_smul (x := s), map_mul, Complex.conj_ofReal, map_mul, Complex.conj_I,
            show (P k + u.re • e - P j) * ((s : ℂ) * (-Complex.I * conj e)) =
              (s : ℂ) * (-Complex.I) * ((P k + u.re • e - P j) * conj e) by ring]
          generalize (P k + u.re • e - P j) * conj e = Q at h1 ⊢
          simp [Complex.mul_re, h1]
        rw [hgoal]
        exact mul_self_pos.2 hs0
  · -- the parts reaching the side are outside
    set S := (fun w => (f w).1) '' A
    have hS : IsPreconnected S := hAp.image _ (continuous_fst.comp hfs.continuous).continuousOn
    have hSd : Disjoint S (range γ) := by
      rw [hγr]
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hAC.le_bot ⟨ha, hfst b a (hlev b hb) (hAh a ha) hab ▸ hb⟩
    have hvS : α z ∈ S := ⟨v, hv, congrArg Prod.fst hve⟩
    rcases hαc.subset (mem_image_of_mem α hz) with hin | hon
    · have h1 := mem_ball_zero_iff.1
        (hcellb (Or.inl (Jordan.subset_inside_of_isPreconnected hS hSd hvS hin
          (mem_image_of_mem _ hr))))
      simp only [f] at h1
      rw [hd.stripMap_eq hP (show X - δ ≤ ((X : ℂ) + (c : ℂ) * Complex.I).re by simp; linarith [hd.pos.1])] at h1
      rw [show ((X : ℂ) + (c : ℂ) * Complex.I).re = X by simp, hd.side] at h1
      exact lt_irrefl (1 : ℝ) h1
    · exact hSd.le_bot ⟨hvS, hon⟩

end GrigsbyNi

end FloerLinks
