/-
A bound less than one for the dilatation of an equivariant barycentric extension.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Cusp
import Canon.Lemmas.Analysis.BarycentricExtension.Invariance
import Canon.Lemmas.Kleinian.FiniteArea.CompactCusps

/-!
# The dilatation in finite area

Let a map of the line intertwine each element of a group of finite area with some real Möbius
map.  The modulus of the dilatation of its extension is invariant, continuous and tends to zero
up every cusp, hence it is bounded by a number less than one.

## Main definitions and results

* `Kleinian.Gluing.Intertwines`: correspondence of two maps of the line under real Möbius maps.
* `Kleinian.Gluing.exists_intertwines`: a map in new coordinates.
* `Kleinian.Gluing.exists_norm_dilatationOf_le`: the bound.
-/

open Complex Filter MeasureTheory Set Topology
open BarycentricExtension Kleinian.FiniteArea
open UpperHalfPlane hiding I
open scoped MatrixGroups ENNReal

noncomputable section

namespace Kleinian.Gluing

/-- Almost everywhere `φ` after `x` is `x'` after `ψ`. -/
def Intertwines (φ ψ : ℝ → ℝ) (x x' : SL(2, ℝ)) : Prop :=
  ∀ᵐ t, φ ((x 0 0 * t + x 0 1) / (x 1 0 * t + x 1 1)) =
    (x' 0 0 * ψ t + x' 0 1) / (x' 1 0 * ψ t + x' 1 1)

/-- The determinant in entries. -/
theorem det_entries_pos (x : SL(2, ℝ)) : 0 < x 0 0 * x 1 1 - x 0 1 * x 1 0 :=
  (det_eq_one x).symm ▸ one_pos

/-- The action of a real matrix is its real Möbius map. -/
theorem coe_smul_eq_realMoebius (x : SL(2, ℝ)) (z : ℍ) :
    ((x • z : ℍ) : ℂ) = realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) z := by
  rw [coe_specialLinearGroup_apply]
  rfl

namespace Intertwines

variable {φ ψ : ℝ ≃o ℝ} {x x' : SL(2, ℝ)}

/-- The extensions correspond in the same way. -/
theorem extension_smul (h : Intertwines φ ψ x x') (z : ℍ) :
    extension φ ↑(x • z) =
      ((x' • (⟨extension ψ z, im_extension_pos ψ z.im_pos⟩ : ℍ) : ℍ) : ℂ) := by
  rw [coe_smul_eq_realMoebius, coe_smul_eq_realMoebius]
  exact extension_moebius ψ φ (det_entries_pos x) (det_entries_pos x') h z.im_pos

/-- The dilatations have equal moduli. -/
theorem norm_dilatationOf (h : Intertwines φ ψ x x') (z : ℍ) :
    ‖BarycentricExtension.dilatationOf φ ↑(x • z)‖ = ‖BarycentricExtension.dilatationOf ψ z‖ := by
  rw [coe_smul_eq_realMoebius]
  exact norm_dilatationOf_moebius ψ φ (det_entries_pos x) (det_entries_pos x') h z.im_pos

end Intertwines

/-- The values near a point seen through the inversions at it and at its image increase. -/
theorem strictMono_inversion (φ : ℝ ≃o ℝ) (q : ℝ) :
    StrictMono fun v : ℝ => (φ q - φ (q - v⁻¹))⁻¹ := by
  intro u v huv
  have hD : ∀ s : ℝ, 0 < s → 0 < φ q - φ (q - s⁻¹) := fun s hs => by
    have := inv_pos.2 hs
    exact sub_pos.2 (φ.strictMono (by linarith))
  have hD' : ∀ s : ℝ, s < 0 → φ q - φ (q - s⁻¹) < 0 := fun s hs => by
    have := inv_neg''.2 hs
    exact sub_neg.2 (φ.strictMono (by linarith))
  have hdec : v⁻¹ < u⁻¹ → φ q - φ (q - v⁻¹) < φ q - φ (q - u⁻¹) := fun hlt => by
    have := φ.strictMono (show q - u⁻¹ < q - v⁻¹ by linarith)
    linarith
  show (φ q - φ (q - u⁻¹))⁻¹ < (φ q - φ (q - v⁻¹))⁻¹
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · exact (inv_lt_inv_of_neg (hD' u hu) (hD' v hv)).2 (hdec ((inv_lt_inv_of_neg hv hu).2 huv))
    · simpa [hv] using inv_neg''.2 (hD' u hu)
    · exact (inv_neg''.2 (hD' u hu)).trans (inv_pos.2 (hD v hv))
  · subst hu
    simpa using inv_pos.2 (hD v huv)
  · exact (inv_lt_inv₀ (hD u hu) (hD v (hu.trans huv))).2
      (hdec ((inv_lt_inv₀ (hu.trans huv) hu).2 huv))

/-- **New coordinates**: for every real matrix a map intertwines it with some real matrix. -/
theorem exists_intertwines (φ : ℝ ≃o ℝ) (x : SL(2, ℝ)) :
    ∃ (ψ : ℝ ≃o ℝ) (x' : SL(2, ℝ)), Intertwines φ ψ x x' := by
  have hdet := det_eq_one x
  by_cases hc : x 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have ha : x 0 0 ≠ 0 := fun h => by simp [h] at hdet
    have hd : x 1 1 ≠ 0 := fun h => by simp [h] at hdet
    refine ⟨((OrderIso.mulLeft₀ (x 0 0 ^ 2) (pow_two_pos_of_ne_zero ha)).trans
      (OrderIso.addRight (x 0 0 * x 0 1))).trans φ, 1, Eventually.of_forall fun t => ?_⟩
    simp only [hc, zero_mul, zero_add, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
      OrderIso.addRight_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, one_mul, add_zero, div_one]
    congr 1
    rw [div_eq_iff hd]
    linear_combination (-(x 0 0 * t + x 0 1)) * hdet
  · set q := x 0 0 / x 1 0
    set f : ℝ ≃o ℝ := StrictMono.orderIsoOfRightInverse _ (strictMono_inversion φ q)
      (fun w => (q - φ.symm (φ q - w⁻¹))⁻¹) (fun w => by simp)
    let x' : SL(2, ℝ) := ⟨!![φ q, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨((OrderIso.mulLeft₀ (x 1 0 ^ 2) (pow_two_pos_of_ne_zero hc)).trans
      (OrderIso.addRight (x 1 0 * x 1 1))).trans f, x', ?_⟩
    filter_upwards [(Set.countable_singleton (-(x 1 1) / x 1 0)).ae_notMem volume] with t ht
    have hden : x 1 0 * t + x 1 1 ≠ 0 := fun h => ht (by
      rw [mem_singleton_iff, eq_div_iff hc]
      linarith)
    have hv : x 1 0 ^ 2 * t + x 1 0 * x 1 1 = x 1 0 * (x 1 0 * t + x 1 1) := by ring
    have harg : (x 0 0 * t + x 0 1) / (x 1 0 * t + x 1 1) =
        q - (x 1 0 ^ 2 * t + x 1 0 * x 1 1)⁻¹ := by
      rw [hv, div_eq_iff hden, sub_mul, _root_.mul_inv, mul_assoc, inv_mul_cancel₀ hden, mul_one,
        mul_add, ← mul_assoc, show q * x 1 0 = x 0 0 from div_mul_cancel₀ _ hc]
      simp only [q]
      field_simp
      linear_combination (-1) * hdet
    have hne : φ q - φ (q - (x 1 0 ^ 2 * t + x 1 0 * x 1 1)⁻¹) ≠ 0 := by
      refine sub_ne_zero.2 (φ.injective.ne fun h => ?_)
      have h0 : (x 1 0 ^ 2 * t + x 1 0 * x 1 1)⁻¹ = 0 := by linarith
      rw [inv_eq_zero, hv] at h0
      exact mul_ne_zero hc hden h0
    simp only [OrderIso.trans_apply, OrderIso.mulLeft₀_apply, OrderIso.addRight_apply, f,
      StrictMono.orderIsoOfRightInverse_apply, harg, x', Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one, one_mul, add_zero]
    generalize φ (q - (x 1 0 ^ 2 * t + x 1 0 * x 1 1)⁻¹) = A at hne ⊢
    rw [eq_div_iff (inv_ne_zero hne)]
    linear_combination (-1) * mul_inv_cancel₀ hne

/-- A map whose extension commutes with the unit translation up to a real Möbius map commutes
with it up to a translation. -/
theorem exists_add_one (ψ : ℝ ≃o ℝ) (x : SL(2, ℝ))
    (h : ∀ z : ℂ, 0 < z.im → extension ψ (z + 1) =
      realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) (extension ψ z)) :
    ∃ c, ∀ u, ψ (u + 1) = ψ u + c := by
  have hu : ∀ u : ℝ, (x 1 0 * ψ u + x 1 1) * ψ (u + 1) = x 0 0 * ψ u + x 0 1 := by
    intro u
    set w : ℕ → ℂ := fun n => u + (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I
    have him : ∀ n, 0 < (w n).im := fun n => by
      simp only [w, add_im, ofReal_im, mul_im, ofReal_re, Complex.I_re, Complex.I_im]
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
    have hw : Tendsto w atTop (𝓝[upper] (u : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall him⟩
      simpa [w] using (((continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const I).const_add (u : ℂ)
    have hw1 : Tendsto (fun n => w n + 1) atTop (𝓝[upper] ((u + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun n => show 0 < (w n + 1).im by simpa using him n⟩
      rw [ofReal_add, ofReal_one]
      exact (tendsto_nhdsWithin_iff.1 hw).1.add_const 1
    have h1 := (tendsto_extension_ofReal ψ u).comp hw
    have h2 := (tendsto_extension_ofReal ψ (u + 1)).comp hw1
    have h3 := tendsto_nhds_unique (((h1.const_mul (x 1 0 : ℂ)).add_const (x 1 1 : ℂ)).mul h2)
      (((h1.const_mul (x 0 0 : ℂ)).add_const (x 0 1 : ℂ)).congr fun n => by
        simp only [Function.comp_apply]
        rw [h _ (him n), realMoebius, mul_div_cancel₀ _
          (BarycentricExtension.denom_ne_zero (det_entries_pos x)
            (im_extension_pos ψ (him n)).ne')])
    exact_mod_cast h3
  have hdet := det_eq_one x
  have hc : x 1 0 = 0 := by
    by_contra hc
    obtain ⟨u, hu0⟩ := ψ.surjective (-(x 1 1) / x 1 0)
    have h0 : x 1 0 * ψ u + x 1 1 = 0 := by
      rw [hu0]
      field_simp
      ring
    have h1 := hu u
    rw [h0, zero_mul] at h1
    exact one_ne_zero (hdet.symm.trans (by linear_combination (x 0 0) * h0 + (x 1 0) * h1))
  rw [hc, mul_zero, sub_zero] at hdet
  have hα : ∀ u, ψ (u + 1) = x 0 0 ^ 2 * ψ u + x 0 0 * x 0 1 := fun u => by
    have h1 := hu u
    rw [hc, zero_mul, zero_add] at h1
    linear_combination (-(ψ (u + 1))) * hdet + x 0 0 * h1
  by_cases h1 : x 0 0 ^ 2 = 1
  · exact ⟨x 0 0 * x 0 1, fun u => by rw [hα, h1, one_mul]⟩
  · exfalso
    have hne : 1 - x 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    obtain ⟨u, hu0⟩ := ψ.surjective (x 0 0 * x 0 1 / (1 - x 0 0 ^ 2))
    have h2 : ψ (u + 1) = ψ u := by
      rw [hα, hu0]
      field_simp
      ring
    linarith [ψ.injective h2]

/-- Up a cusp the dilatation is bounded by a number less than one. -/
theorem exists_norm_dilatationOf_le_cusp (ψ : ℝ ≃o ℝ) {c : ℝ} (h : ∀ u, ψ (u + 1) = ψ u + c) :
    ∃ k < 1, ∀ z : ℂ, 2 ≤ z.im → ‖BarycentricExtension.dilatationOf ψ z‖ ≤ k := by
  set f : ℂ → ℝ := fun z => ‖BarycentricExtension.dilatationOf ψ z‖
  have hper : ∀ z : ℂ, 0 < z.im → f (z + 1) = f z := fun z hz => by
    have := norm_dilatationOf_moebius ψ ψ (a := 1) (b := 1) (c := 0) (d := 1) (a' := 1) (b' := c)
      (c' := 0) (d' := 1) (by norm_num) (by norm_num)
      (Eventually.of_forall fun u => by simp [h]) hz
    simpa [realMoebius] using this
  have hint : ∀ (n : ℤ) (z : ℂ), 0 < z.im → f (z + n) = f z := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro z hz
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hper _ (by simpa using hz), ih z hz]
    | pred i ih =>
      intro z hz
      rw [← hper _ (by simpa using hz), show z + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-i : ℤ) : ℂ) by
        push_cast; ring, ih z hz]
  have hlim := (tendsto_dilatationOf ψ h).norm
  rw [norm_zero] at hlim
  obtain ⟨Y, hY⟩ := (mem_comap.1 (hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by
    norm_num)))).imp fun T hT => hT
  obtain ⟨Y₀, hY₀⟩ := mem_atTop_sets.1 hY.1
  set K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc 2 (max Y₀ 2)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨2 * I, by simp [K, Complex.mem_reProdIm]⟩
  have hKu : K ⊆ upper := fun z hz => lt_of_lt_of_le two_pos (Complex.mem_reProdIm.1 hz).2.1
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne
    ((continuousOn_dilatationOf ψ).norm.mono hKu)
  refine ⟨max (f z₀) (1 / 2), max_lt (norm_dilatationOf_lt_one ψ (hKu hz₀)) (by norm_num),
    fun z hz => ?_⟩
  by_cases hzY : Y₀ ≤ z.im
  · exact le_max_of_le_right (le_of_lt (hY.2 (hY₀ z.im hzY)))
  · refine le_max_of_le_left ?_
    show f z ≤ f z₀
    rw [← hint (-⌊z.re⌋) z (lt_of_lt_of_le two_pos hz)]
    refine hmax ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using Int.floor_le z.re
    · simpa [← sub_eq_add_neg] using le_of_lt (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one z.re))
    · simpa using hz
    · simpa using le_max_of_le_left (le_of_lt (not_le.1 hzY))

/-- A cusp chart has the unit translation. -/
theorem exists_smul_eq_add_one {Γ : Subgroup SL(2, ℝ)} (h : HasUnitTranslation Γ) :
    ∃ t ∈ Γ, ∀ z : ℍ, ((t • z : ℍ) : ℂ) = z + 1 := by
  obtain ⟨t, ht, h10, hd, h01⟩ := h.exists_mem
  have key : ∀ s : SL(2, ℝ), s 1 0 = 0 → s 0 0 = s 1 1 → s 0 1 * s 0 0 = 1 →
      ∀ z : ℍ, ((s • z : ℍ) : ℂ) = z + 1 := fun s s10 sd s1 z => by
    obtain ⟨hr, hi⟩ := smul_of_translation s10 sd z
    apply Complex.ext <;> simp [hr, hi, s1]
  have hsq := sq_apply_zero_zero_of_translation h10 hd
  have h1 : t 0 1 * t 0 0 = 1 ∨ t 0 1 * t 0 0 = -1 := by
    rcases sq_eq_one_iff.1 hsq with e | e <;> rcases h01 with e' | e' <;> simp [e, e']
  rcases h1 with e | e
  · exact ⟨t, ht, key t h10 hd e⟩
  · exact ⟨t⁻¹, inv_mem ht, key t⁻¹ (by simp [Matrix.adjugate_fin_two, h10])
      (by simp [Matrix.adjugate_fin_two, hd])
      (by simp [Matrix.adjugate_fin_two, ← hd]; linarith)⟩

/-- **The bound.** -/
theorem exists_norm_dilatationOf_le (φ : ℝ ≃o ℝ) (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    {D : Set ℍ} (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    (hmeet : ∀ z, ∃ γ ∈ Γ, γ • z ∈ D) (hφ : ∀ γ ∈ Γ, ∃ γ', Intertwines φ φ γ γ') :
    ∃ k, 0 ≤ k ∧ k < 1 ∧ ∀ z : ℂ, 0 < z.im → ‖BarycentricExtension.dilatationOf φ z‖ ≤ k := by
  classical
  obtain ⟨C, hC⟩ := exists_dist_le_or_mem_horodisc Γ hD hfin hmeet
  obtain ⟨T, hT, hTrep⟩ := exists_finset_isCuspChart Γ hD hfin hmeet
  have hinv : ∀ γ ∈ Γ, ∀ z : ℍ, ‖BarycentricExtension.dilatationOf φ ↑(γ • z)‖ =
      ‖BarycentricExtension.dilatationOf φ z‖ := fun γ hγ z => by
    obtain ⟨γ', h⟩ := hφ γ hγ
    exact h.norm_dilatationOf z
  -- up each of the finitely many cusps
  have hcusp : ∀ g ∈ T, ∃ k < 1, ∀ w : ℍ, 2 < w.im →
      ‖BarycentricExtension.dilatationOf φ ↑(g • w)‖ ≤ k := by
    intro g hg
    obtain ⟨ψ, g', hgψ⟩ := exists_intertwines φ g
    obtain ⟨t, ht, htz⟩ := exists_smul_eq_add_one (hT g hg)
    obtain ⟨γ', hγ'⟩ := hφ _ (mem_inCoords.1 ht)
    obtain ⟨c, hc⟩ := exists_add_one ψ (g'⁻¹ * γ' * g') fun z hz => by
      set e : ℍ → ℍ := fun w => ⟨extension ψ w, im_extension_pos ψ w.im_pos⟩
      have h1 := hgψ.extension_smul (t • ⟨z, hz⟩)
      have h2 := hγ'.extension_smul (g • ⟨z, hz⟩)
      rw [← mul_smul, inv_mul_cancel_right, mul_smul] at h2
      have h3 : (⟨extension φ ↑(g • (⟨z, hz⟩ : ℍ)), im_extension_pos φ (g • (⟨z, hz⟩ : ℍ)).im_pos⟩ : ℍ) =
          g' • e ⟨z, hz⟩ := UpperHalfPlane.ext (hgψ.extension_smul _)
      rw [h3, h1] at h2
      have h4 : e (t • ⟨z, hz⟩) = (g'⁻¹ * γ' * g') • e ⟨z, hz⟩ := by
        rw [mul_smul, mul_smul, eq_inv_smul_iff]
        exact UpperHalfPlane.ext h2
      have h5 := congrArg ((↑) : ℍ → ℂ) h4
      rw [coe_smul_eq_realMoebius] at h5
      simp only [e] at h5
      rw [htz] at h5
      exact h5
    obtain ⟨k, hk1, hk⟩ := exists_norm_dilatationOf_le_cusp ψ hc
    exact ⟨k, hk1, fun w hw => (hgψ.norm_dilatationOf w).trans_le (hk _ hw.le)⟩
  choose! kg hkg1 hkg using hcusp
  -- the compact part
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall UpperHalfPlane.I (max C 0)).exists_isMaxOn
    (Metric.nonempty_closedBall.2 (le_max_right C 0))
    (f := fun z : ℍ => ‖BarycentricExtension.dilatationOf φ z‖)
    ((continuousOn_dilatationOf φ).norm.comp_continuous UpperHalfPlane.continuous_coe
      fun z => z.im_pos).continuousOn
  set S : Finset ℝ := insert ‖BarycentricExtension.dilatationOf φ w₀‖ (T.image kg)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hS, (norm_nonneg _).trans (S.le_max' _ (Finset.mem_insert_self _ _)),
    (S.max'_lt_iff hS).2 fun k hk => ?_, fun z hz => ?_⟩
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · exact norm_dilatationOf_lt_one φ w₀.im_pos
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
      exact hkg1 g hg
  · rcases hC ⟨z, hz⟩ with ⟨γ, hγ, hd⟩ | ⟨h, hh, hzh⟩
    · refine le_trans ?_ (S.le_max' _ (Finset.mem_insert_self _ _))
      have e := hinv γ hγ (γ⁻¹ • ⟨z, hz⟩)
      rw [smul_inv_smul] at e
      show ‖BarycentricExtension.dilatationOf φ ↑(⟨z, hz⟩ : ℍ)‖ ≤ _
      rw [e]
      refine hmax (Metric.mem_closedBall'.2 (le_max_of_le_left ?_))
      rwa [← dist_smul γ, smul_inv_smul]
    · obtain ⟨g, hg, γ, hγ, hgh⟩ := hTrep h hh
      refine le_trans ?_ (S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem kg hg)))
      rw [← ((hT g hg).mul_left hγ).horodisc_eq hh hgh] at hzh
      have e := hkg g hg _ hzh
      rw [_root_.mul_inv_rev, mul_smul, smul_inv_smul, hinv _ (inv_mem hγ)] at e
      exact e

end Kleinian.Gluing
