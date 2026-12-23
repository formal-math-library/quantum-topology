/-
Two nearby parallel copies of a sheet are a sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Doubled.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# A doubled sheet

Composed with the doubling map of a small width, the map of a sheet is a sheet: at the copies the
differential of its imaginary part is a positive multiple of that of the sheet, and transversality
to the piece, its edge and its sutures is open.

## Main results

* `FloerLinks.Detection.isSheet_doubled`
* `FloerLinks.Detection.exists_forall_isSheet_doubled`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- At a copy the differential of the imaginary part of the doubled map. -/
theorem mvfderiv_im_doubled {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {δ : ℝ} (hδ : δ ≠ 0)
    (hδ₁ : δ ^ 2 < 1) {x : N} (hn : ‖φ x‖ = 1) (hre : (φ x).re = doubledEnd δ)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (doubledMap δ (φ y)).im) x v =
      2 / doubledEnd δ * mvfderiv (𝓡 3) (fun y => (φ y).im) x v := by
  have h := ((hφ x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := (hasFDerivAt_im_doubledMap hδ hδ₁ hn hre).hasMFDerivAt.comp x h
  have h₂ := (Complex.imCLM.hasFDerivAt (x := φ x)).hasMFDerivAt.comp x h
  exact (DFunLike.congr_fun h₁.mfderiv v).trans (congrArg (2 / doubledEnd δ * ·)
    (DFunLike.congr_fun h₂.mfderiv v).symm)

omit [IsManifold (𝓡 3) ∞ N] in
/-- **A doubled map is a sheet** when at its copies the imaginary part is regular, with the height
on the edge and with both on the sutures. -/
theorem isSheet_doubled {P : Piece N} {φ : N → ℂ} {δ : ℝ} (hφ : P.IsSheet φ)
    (hfill : P.filled = ∅) (hδ : δ ≠ 0) (hδ₁ : δ ^ 2 < 1)
    (hreg : ∀ x, 0 ≤ P.height x → (φ x).re = doubledEnd δ →
      ∃ v, mvfderiv (𝓡 3) (fun y => (φ y).im) x v ≠ 0)
    (hedge : ∀ x, P.height x = 0 → (φ x).re = doubledEnd δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x))
    (hsuture : ∀ x, P.height x = 0 → P.sign x = 0 → (φ x).re = doubledEnd δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) x)) :
    P.IsSheet (doubledMap δ ∘ φ) := by
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hr : 0 < doubledEnd δ := Real.sqrt_pos.2 (by linarith)
  have hc : (2 / doubledEnd δ) ≠ 0 := (div_pos two_pos hr).ne'
  have hcopy : ∀ x, 0 ≤ P.height x → (doubledMap δ ∘ φ) x = 1 →
      (φ x).re = doubledEnd δ ∧ ∀ v, mvfderiv (𝓡 3) (fun y => ((doubledMap δ ∘ φ) y).im) x v =
        2 / doubledEnd δ * mvfderiv (𝓡 3) (fun y => (φ y).im) x v := fun x hx h1 =>
    have hn := hφ.norm_eq_one x hx
    have hre := (doubledMap_eq_one_iff hδ hn).1 h1
    ⟨hre, mvfderiv_im_doubled hφ.contMDiff hδ hδ₁ hn hre⟩
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (doubledMap δ ∘ φ) :=
    (contDiff_doubledMap hδ).contMDiff.comp hφ.contMDiff
  have hIψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ((doubledMap δ ∘ φ) y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hψ
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hH := P.isCompactSide.contMDiff
  refine ⟨hψ, fun x hx => norm_doubledMap hδ (hφ.norm_eq_one x hx), fun x hx h1 h0 => ?_,
    fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx => absurd hx (by simp [hfill])⟩
  · obtain ⟨hre, hd⟩ := hcopy x hx h1
    obtain ⟨v, hv⟩ := hreg x hx hre
    exact mul_ne_zero hc hv ((hd v).symm.trans (DFunLike.congr_fun h0 v))
  · obtain ⟨hre, hd⟩ := hcopy x hx.ge h1
    refine (Canon.surjective_mfderiv_pair_iff (hmd hH x) (hmd hIψ x)).2 fun a b => ?_
    obtain ⟨v, h₁, h₂⟩ := (Canon.surjective_mfderiv_pair_iff (hmd hH x) (hmd hI x)).1
      (hedge x hx hre) a (b / (2 / doubledEnd δ))
    exact ⟨v, h₁, by rw [hd v, h₂, mul_div_cancel₀ _ hc]⟩
  · obtain ⟨hre, hd⟩ := hcopy x hx.ge h1
    intro p
    obtain ⟨a, b, c⟩ := (p : ℝ × ℝ × ℝ)
    obtain ⟨v, hv⟩ := hsuture x hx hs hre (a, b, c / (2 / doubledEnd δ))
    have e := (mfderiv_pair_apply (hmd hH x) ((hmd P.contMDiff_sign x).prodMk_space (hmd hI x))
      v).symm.trans hv
    have e' := (mfderiv_pair_apply (hmd P.contMDiff_sign x) (hmd hI x) v).symm.trans
      (congrArg Prod.snd e)
    refine ⟨v, (mfderiv_pair_apply (hmd hH x)
      ((hmd P.contMDiff_sign x).prodMk_space (hmd hIψ x)) v).trans (Prod.ext ?_ ?_)⟩
    · exact (congrArg Prod.fst e :)
    refine (mfderiv_pair_apply (hmd P.contMDiff_sign x) (hmd hIψ x) v).trans (Prod.ext ?_ ?_)
    · exact (congrArg Prod.fst e' :)
    · show mvfderiv (𝓡 3) _ x v = c
      rw [hd v, show mvfderiv (𝓡 3) (fun y => (φ y).im) x v = c / (2 / doubledEnd δ) from
        congrArg Prod.snd e', mul_div_cancel₀ _ hc]

/-- **The doubled sheet**: for every small width the doubled map of a sheet is a sheet. -/
theorem exists_forall_isSheet_doubled {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (hfill : P.filled = ∅) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 / 2 ∧ ∀ δ ∈ Ioc 0 δ₀, P.IsSheet (doubledMap δ ∘ φ) := by
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hH := P.isCompactSide.contMDiff
  have hl := (Piece.contMDiff_cutGauge hφ.contMDiff).continuous
  have hone : ∀ y, Piece.cutGauge φ y ≤ 0 → φ y = 1 := fun y hy =>
    sub_eq_zero.1 (Complex.normSq_eq_zero.1 (hy.antisymm (Complex.normSq_nonneg _)))
  have h1 := Canon.exists_pos_surjective_mfderiv hI P.isCompact_side hl fun y hy hle t => by
    obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) (fun z => (φ z).im) y v ≠ 0 := by
      by_contra! h
      exact hφ.regular y hy (hone y hle) (ContinuousLinearMap.ext fun v => h v)
    exact ⟨((show ℝ from t) / mvfderiv (𝓡 3) (fun z => (φ z).im) y v : ℝ) • v,
      (map_smul _ _ _).trans (div_mul_cancel₀ _ hv)⟩
  have h2 := Canon.exists_pos_surjective_mfderiv (hH.prodMk_space hI) P.isCompact_edge hl
    fun y hy hle => hφ.transverse y hy (hone y hle)
  have h3 := Canon.exists_pos_surjective_mfderiv
    (hH.prodMk_space (P.contMDiff_sign.prodMk_space hI))
    P.isCompact_sutures hl fun y hy hle => hφ.transverse_sutures y hy.1 hy.2 (hone y hle)
  obtain ⟨τ, hτ, hτh⟩ := Metric.eventually_nhds_iff.1 ((h1.and h2).and h3)
  obtain ⟨⟨ha, hb⟩, hc⟩ := hτh (y := τ / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  refine ⟨min (1 / 2) (τ / 4), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun δ hδ => ?_⟩
  have hd₁ : δ ≤ 1 / 2 := hδ.2.trans (min_le_left _ _)
  have hsq : δ ^ 2 ≤ δ * (1 / 2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hd₁ hδ.1.le
  -- at a copy the gauge is small
  have hgauge : ∀ x, 0 ≤ P.height x → (φ x).re = doubledEnd δ →
      Piece.cutGauge φ x ≤ τ / 2 := fun x hx hre => by
    have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx, one_pow]
    have hr2 : doubledEnd δ * doubledEnd δ = 1 - δ ^ 2 := Real.mul_self_sqrt (by linarith)
    have hr1 := doubledEnd_lt_one hδ.1.ne'
    have hle := mul_le_of_le_one_left (doubledEnd_nonneg δ) hr1.le
    simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero, hre] at h ⊢
    linarith [hδ.2.trans (min_le_right (1 / 2) (τ / 4))]
  refine isSheet_doubled hφ hfill hδ.1.ne' (by linarith) (fun x hx hre => ?_)
    (fun x hx hre => hb x hx (hgauge x hx.ge hre))
    fun x hx hs hre => hc x ⟨hx, hs⟩ (hgauge x hx.ge hre)
  obtain ⟨v, hv⟩ := ha x hx (hgauge x hx hre) (1 : ℝ)
  exact ⟨v, fun h => one_ne_zero (α := ℝ) (hv.symm.trans h)⟩

end FloerLinks.Detection
