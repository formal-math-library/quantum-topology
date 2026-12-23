/-
Between two copies of a sheet at a width up to which all doubled maps are sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Product
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Between two copies of a sheet, at any width of sheets

A diffeomorphism carrying one side with a sign to another carries the parts that carry loops back.
If the doubled maps of all widths up to a given one are sheets, the cuts along them are carried to
one another, each within the windows, so at the given width either sign part of the edge of a
component between the copies carries its loops.

## Main results

* `FloerLinks.Detection.CarriesSide.image_connectedComponentIn`
* `FloerLinks.Detection.CarriesSide.isLoopCarrier`
* `FloerLinks.Detection.exists_forall_isLoopCarrier_of_sheets`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Real (smoothTransition)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {u S w T : N → ℝ}

/-- Carrying takes components of the side onto components. -/
theorem CarriesSide.image_connectedComponentIn (h : CarriesSide E u S w T) {x : N}
    (hx : 0 ≤ u x) :
    E.toHomeomorph '' connectedComponentIn {z | 0 ≤ u z} x =
      connectedComponentIn {z | 0 ≤ w z} (E x) := by
  rw [Homeomorph.image_connectedComponentIn _ (show x ∈ {z | 0 ≤ u z} from hx)]
  congr 1
  ext y
  have hy := h (E.symm y)
  rw [E.apply_symm_apply] at hy
  rw [show y ∈ E.toHomeomorph '' {z | 0 ≤ u z} ↔ 0 ≤ u (E.symm y) from
    ⟨fun ⟨z, hz, e⟩ => by rw [← e]; exact (E.symm_apply_apply z).symm ▸ hz,
      fun hy => ⟨_, hy, E.apply_symm_apply y⟩⟩]
  show 0 ≤ u (E.symm y) ↔ 0 ≤ w y
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ)) (b := w y), hy.1,
    hy.2.1]

/-- **Carrying takes signed parts that carry loops back.** -/
theorem CarriesSide.isLoopCarrier (h : CarriesSide E u S w T) {x : N} (hx : 0 ≤ u x) {b : ℝ}
    (hb : b ^ 2 = 1)
    (hw : IsLoopCarrier (connectedComponentIn {z | 0 ≤ w z} (E x))
      {z ∈ connectedComponentIn {z | 0 ≤ w z} (E x) | w z = 0 ∧ 0 ≤ b * T z}) :
    IsLoopCarrier (connectedComponentIn {z | 0 ≤ u z} x)
      {z ∈ connectedComponentIn {z | 0 ≤ u z} x | u z = 0 ∧ 0 ≤ b * S z} := by
  have himage := h.image_connectedComponentIn hx
  have hiff : ∀ z, (w (E z) = 0 ∧ 0 ≤ b * T (E z)) ↔ (u z = 0 ∧ 0 ≤ b * S z) := fun z => by
    rw [(h z).2.1]
    refine and_congr_right fun hz => ?_
    obtain ⟨h1, h2⟩ := (h z).2.2 hz
    rcases sq_eq_one_iff.1 hb with rfl | rfl
    · rw [one_mul, one_mul, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h2, eq_comm]
    · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← not_lt, ← not_lt, h1]
  have hpart : E.toHomeomorph '' {z ∈ connectedComponentIn {z | 0 ≤ u z} x |
        u z = 0 ∧ 0 ≤ b * S z} =
      {z ∈ connectedComponentIn {z | 0 ≤ w z} (E x) | w z = 0 ∧ 0 ≤ b * T z} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨himage.le (mem_image_of_mem _ hz), (hiff z).2 hz'⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨z, hz, rfl⟩ := himage.ge hy
      exact ⟨z, ⟨hz, (hiff z).1 hy'⟩, rfl⟩
  rw [← hpart, ← himage] at hw
  have := hw.image E.toHomeomorph.symm
  rwa [← image_comp, ← image_comp, E.toHomeomorph.symm_comp_self, image_id, image_id] at this

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The doubled maps of widths strictly between zero and one are jointly smooth. -/
theorem contMDiff_doubledMap_family {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d)
    (hd₁ : ∀ t, 0 < d t ∧ d t < 1) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × N => doubledMap (d p.1) (φ p.2) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hpos : ∀ t, 0 < 1 - d t ^ 2 := fun t => by nlinarith [hd₁ t]
  have hr : ContDiff ℝ ∞ fun t => doubledEnd (d t) :=
    (contDiff_const.sub (hd.pow 2)).sqrt fun t => (hpos t).ne'
  have hr₀ : ∀ q : ℝ × ℂ, doubledEnd (d q.1) ≠ 0 := fun q =>
    (Real.sqrt_pos.2 (hpos q.1)).ne'
  have hr' : ContDiff ℝ ∞ fun q : ℝ × ℂ => doubledEnd (d q.1) := hr.comp contDiff_fst
  have hD : ContDiff ℝ ∞ fun q : ℝ × ℂ => doubledDen (d q.1) q.2 :=
    (hn.comp (contDiff_const.sub
      ((Complex.ofRealCLM.contDiff.comp hr').mul contDiff_snd))).add
        (((hn.comp contDiff_snd).sub contDiff_const).pow 2)
  have hDinv := hD.inv fun q => (doubledDen_pos (hd₁ q.1).1.ne' q.2).ne'
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => doubledMap (d q.1) q.2 := by
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.sub ((contDiff_const.mul
        (((hre.comp contDiff_snd).sub hr').pow 2)).mul hDinv)).prodMk
      (((((him.comp contDiff_snd).div hr' hr₀).mul
        ((hn.comp contDiff_snd).sub contDiff_const)).sub
        ((contDiff_const.mul (him.comp contDiff_snd)).mul
          ((hre.comp contDiff_snd).sub hr'))).mul hDinv))
  exact h.contMDiff.comp (contMDiff_fst.prodMk_space (hφ.comp contMDiff_snd))

/-- **Between two copies at any width of sheets**: for small widths of the cut either sign part
of the edge of a component between the copies carries its loops. -/
theorem exists_forall_isLoopCarrier_of_sheets (hφ : P.IsSheet φ) (hfill : P.filled = ∅) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (hs : ∀ d ∈ Ioc 0 δ, P.IsSheet (doubledMap d ∘ φ)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, P.IsAdmissibleWidth (doubledMap δ ∘ φ) ε ∧
      ∀ x₀, 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x₀ → 0 < (φ x₀).re → |(φ x₀).im| < δ →
        ∀ b : ℝ, b ^ 2 = 1 →
          IsLoopCarrier (connectedComponentIn {x | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x} x₀)
            {x ∈ connectedComponentIn {x | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x} x₀ |
              P.cutHeight (doubledMap δ ∘ φ) ε x = 0 ∧
                0 ≤ b * P.cutSign (doubledMap δ ∘ φ) x} := by
  obtain ⟨δ₀, hδ₀, -, hsmall⟩ := exists_forall_isLoopCarrier hφ hfill
  set δ' := min δ₀ δ
  have hδ'0 : 0 < δ' := lt_min hδ₀ hδ.1
  obtain ⟨-, ε₁, hε₁, hcarry⟩ := hsmall δ' ⟨hδ'0, min_le_left _ _⟩
  set d : ℝ → ℝ := fun t => δ + (δ' - δ) * smoothTransition t
  have hdmem : ∀ t, d t ∈ Icc δ' δ := fun t => by
    have h0 := smoothTransition.nonneg t
    have h1 := smoothTransition.le_one t
    have : δ' ≤ δ := min_le_right _ _
    constructor <;> simp only [d] <;> nlinarith
  have hd0 : ∀ t, 0 < d t ∧ d t < 1 := fun t =>
    ⟨hδ'0.trans_le (hdmem t).1, by linarith [(hdmem t).2, hδ.2]⟩
  have hd : ContDiff ℝ ∞ d :=
    contDiff_const.add (contDiff_const.mul smoothTransition.contDiff)
  set Φ : ℝ → N → ℂ := fun t => doubledMap (d t) ∘ φ
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2 :=
    contMDiff_doubledMap_family hd hd0 hφ.contMDiff
  obtain ⟨ε₂, -, hε₂, hadm⟩ := Piece.exists_isAdmissibleWidth_family isCompact_Icc isCompact_univ
    (fun _ _ => subset_univ _) (P := fun _ => P) (Φ := Φ)
    (P.isCompactSide.contMDiff.comp contMDiff_snd) (P.contMDiff_sign.comp contMDiff_snd) hΦ
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => hs _ ⟨(hd0 t).1, (hdmem t).2⟩) one_pos
  have hdzero : d 0 = δ := by simp [d, smoothTransition.zero]
  have hdone : d 1 = δ' := by simp [d, smoothTransition.one]
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  have hεF : ∀ t ∈ Icc (0 : ℝ) 1, P.IsAdmissibleWidth (Φ t) ε := fun t ht =>
    (hadm t ht).mono ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  refine ⟨by simpa [Φ, hdzero] using hεF 0 (left_mem_Icc.2 zero_le_one),
    fun x₀ hx₀ hre him b hb => ?_⟩
  have hY : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (Φ p.1 p.2).im :=
    Complex.imCLM.contDiff.contMDiff.comp hΦ
  have hX : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (Φ p.1 p.2).re :=
    Complex.reCLM.contDiff.contMDiff.comp hΦ
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => Piece.cutGauge (Φ p.1) p.2 := by
    have e : (fun p : ℝ × N => Piece.cutGauge (Φ p.1) p.2) = fun p =>
        ((Φ p.1 p.2).re - 1) * ((Φ p.1 p.2).re - 1) + (Φ p.1 p.2).im * (Φ p.1 p.2).im :=
      funext fun p => by simp [Piece.cutGauge, Complex.normSq_apply]
    rw [e]
    exact ((hX.sub contMDiff_const).mul (hX.sub contMDiff_const)).add (hY.mul hY)
  obtain ⟨e, hec, he0, -, he⟩ := exists_isotopy_of_family
    (H := fun t => P.cutHeight (Φ t) ε) (S := fun t => P.cutSign (Φ t))
    ((hG.mul (P.isCompactSide.contMDiff.comp contMDiff_snd)).sub contMDiff_const)
    ((hG.mul (P.contMDiff_sign.comp contMDiff_snd)).sub
      ((P.isCompactSide.contMDiff.comp contMDiff_snd).mul hY))
    isCompact_univ isOpen_univ (subset_univ _) (fun _ _ _ _ => mem_univ _)
    (fun t ht x hx => ((hεF t ht).2 ε ⟨hε.1, le_rfl⟩).1.regular x hx)
    fun t ht x hx hsx => ((hεF t ht).2 ε ⟨hε.1, le_rfl⟩).2 x hx hsx
  have hE : CarriesSide (e 1) (P.cutHeight (Φ 0) ε) (P.cutSign (Φ 0)) (P.cutHeight (Φ 1) ε)
      (P.cutSign (Φ 1)) := he 1 (right_mem_Icc.2 zero_le_one)
  simp only [Φ, hdzero, hdone] at hE
  -- along the isotopy the point stays between the copies
  have hpath : ∀ r ∈ Icc (0 : ℝ) 1,
      0 < P.height (e r x₀) ∧ 0 < Piece.cutGauge (Φ r) (e r x₀) := fun r hr => by
    refine height_pos_and_gauge_pos hε.1 (P := P) ?_
    have h0 : 0 ≤ P.cutHeight (Φ 0) ε x₀ := by simpa [Φ, hdzero] using hx₀
    rcases h0.eq_or_lt with h | h
    · exact ((he r hr x₀).2.1.2 h.symm).ge
    · exact ((he r hr x₀).1.2 h).le
  set A : Set ℝ := {r | 0 < (φ (e r x₀)).re} ∩ {r | |(φ (e r x₀)).im| < d r}
  set B : Set ℝ := {r | (φ (e r x₀)).re < 0} ∪ {r | d r < |(φ (e r x₀)).im|}
  have hc : Continuous fun r => φ (e r x₀) :=
    hφ.contMDiff.continuous.comp (hec.comp (continuous_id.prodMk continuous_const))
  have hwin : Icc (0 : ℝ) 1 ⊆ A := by
    refine isPreconnected_Icc.subset_left_of_subset_union (v := B)
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hc)).inter
        (isOpen_lt (Complex.continuous_im.comp hc).abs hd.continuous))
      ((isOpen_lt (Complex.continuous_re.comp hc) continuous_const).union
        (isOpen_lt hd.continuous (Complex.continuous_im.comp hc).abs))
      (Set.disjoint_left.2 fun r h₁ h₂ => ?_) (fun r hr => ?_)
      ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    · rcases h₂ with (h : (φ (e r x₀)).re < 0) | (h : d r < |(φ (e r x₀)).im|)
      · exact lt_asymm (show 0 < (φ (e r x₀)).re from h₁.1) h
      · exact lt_asymm (show |(φ (e r x₀)).im| < d r from h₁.2) h
    · obtain ⟨hH, hg⟩ := hpath r hr
      have hn := hφ.norm_eq_one _ hH.le
      have hsq : (φ (e r x₀)).re * (φ (e r x₀)).re +
          (φ (e r x₀)).im * (φ (e r x₀)).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rcases lt_trichotomy (φ (e r x₀)).re 0 with hr0 | hr0 | hr0
      · exact .inr (.inl hr0)
      · refine .inr (.inr ?_)
        show d r < |(φ (e r x₀)).im|
        rw [hr0, mul_zero, zero_add, ← abs_mul_abs_self] at hsq
        nlinarith [abs_nonneg (φ (e r x₀)).im, (hd0 r).2]
      · rcases lt_trichotomy |(φ (e r x₀)).im| (d r) with hi | hi | hi
        · exact .inl ⟨hr0, hi⟩
        · refine absurd ?_ hg.ne'
          have hre' : (φ (e r x₀)).re = doubledEnd (d r) := by
            rw [re_eq_sqrt hn hr0.le, ← sq_abs, hi, doubledEnd]
          exact Complex.normSq_eq_zero.2
            (sub_eq_zero.2 ((doubledMap_eq_one_iff (hd0 r).1.ne' hn).2 hre'))
        · exact .inr (.inr hi)
    · exact ⟨by simpa [he0] using hre, by simpa [he0, hdzero] using him⟩
  obtain ⟨h1re, h1im⟩ := hwin (right_mem_Icc.2 zero_le_one)
  refine hE.isLoopCarrier hx₀ hb
    ((hcarry ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).2 (e 1 x₀) ?_ h1re
      (hdone ▸ h1im) b hb)
  rcases hx₀.eq_or_lt with h | h
  · exact ((hE x₀).2.1.2 h.symm).ge
  · exact ((hE x₀).1.2 h).le

end FloerLinks.Detection

end
