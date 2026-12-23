/-
Glued potentials at the lower end of the dual height, turned.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Near
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPaths

/-!
# Glued potentials under the turn

A potential of the dual height that stands still in the lower end, glued there to a static one of
the strip at the time `k - 2 T` and turned, is fitted at the height `k` by the windows of the upper
end from the turned potential and the half turned strip at the time `2 T`.

## Main results

* `FloerTheory.RectangleSigns.IsGluedEnds.turned`: the ends of the turned gluing.
* `FloerTheory.RectangleSigns.exists_static_near_turned`: turned potentials nearly stand still.
* `FloerTheory.RectangleSigns.exists_isPatched_turned`: the turned glued potentials are patched.
-/

open scoped ComplexConjugate
open Set Filter Topology MeasureTheory Complex
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open FloerAnalysis.StripTurn (turn turn_apply)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k R : ℝ} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ}
  {B S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The ends of the turned gluing.** -/
theorem IsGluedEnds.turned (he : IsGluedEnds (-1) φ φ' e e') :
    IsGluedEnds 1 (turnedEnds φ) (turnedEnds φ') (-e') (-e) := by
  obtain ⟨hoff, hin, hout⟩ := he
  rw [if_neg (show ¬(-1 : ℤˣ) = 1 by decide)] at hin hout
  have hi : endIndex (-1) = 0 := by simp [endIndex]
  rw [hi] at hoff hin hout
  refine ⟨fun j hj => ?_, by simp [turnedEnds, endIndex, hin],
    by simp [turnedEnds, endIndex, hout]⟩
  fin_cases j
  · exact hoff 1 (by decide)
  · exact hoff 2 (by decide)
  · exact congrArg Neg.neg (hoff 3 (by decide))
  · simp [endIndex] at hj

/-- A static potential stays static under the half turn. -/
theorem isStatic_flipField (hS : IsStatic e e' R S) :
    IsStatic (-e') (-e) R (flipField S) := fun s t =>
  ⟨fun ht => by
    rw [flipField, turn_apply, (hS _ _).2 (by linarith), diagI_neg],
  fun ht => by
    rw [flipField, turn_apply, (hS _ _).1 (by linarith), diagI_neg]⟩

/-- A multiple of a map by a number near `-1` is near the opposite map. -/
theorem norm_conj_smul_add_le (c : ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖conj c • L + L‖ ≤ ‖c + 1‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [add_apply, smul_apply, show conj c • L v + L v = conj (c + 1) • L v by
    rw [map_add, map_one, add_smul, one_smul], norm_smul, RCLike.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)

/-- **A turned potential nearly stands still late in the upper end.** -/
theorem exists_static_near_turned (hk : 0 < k) (hB : IsRectanglePotential (dualHeight k) φ B)
    (hst : ∀ x : ℝ × ℝ, dualHeight k + 3 ≤ -x.2 → B x = diagI (φ 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R Bs, IsRectanglePotential k (turnedEnds φ) Bs ∧
      (∀ x : ℝ × ℝ, R ≤ x.2 → Bs x = diagI (turnedEnds φ 3)) ∧
      ∀ x ∈ interior strip, ‖Bs x - turnedPotential k B x‖ ≤ ε := by
  have hT := isRectanglePotential_turned hk hB
  obtain ⟨L, hL⟩ := exists_turnStrip_near hk (lt_min one_pos
    (div_pos hε (show 0 < ‖diagI (φ 0)‖ + 1 by positivity)))
  set a := max (max L (k + 1)) (k + dualHeight k + 4)
  have ha₁ : L ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have ha₂ : k + 1 ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have ha₃ : k + dualHeight k + 4 ≤ a := le_max_right _ _
  have hend : diagI (turnedEnds φ 3) = -diagI (φ 0) := by
    rw [show turnedEnds φ 3 = -φ 0 from rfl, diagI_neg]
  set χ : ℝ × ℝ → ℝ := fun x => Real.smoothTransition (x.2 - a)
  have hχ : Continuous χ :=
    Real.smoothTransition.continuous.comp (continuous_snd.sub continuous_const)
  have hz : ∀ x : ℝ × ℝ, x.2 ≤ a →
      χ x • (diagI (turnedEnds φ 3) - turnedPotential k B x) = 0 := fun x hx => by
    rw [show χ x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact ContinuousLinearMap.ext fun v => by simp
  have hone : ∀ x : ℝ × ℝ, a + 1 ≤ x.2 → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨a + 1, fun x => turnedPotential k B x +
    χ x • (diagI (turnedEnds φ 3) - turnedPotential k B x),
    hT.add_field hT ⟨rfl, rfl⟩ hk.le (hχ.continuousOn.smul
      (continuousOn_const.sub hT.continuousOn_term))
      (fun x hx => hz x (by linarith [le_abs_self x.2])) (fun s hs => ?_) (fun s hs => ?_),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [sub_self]
    obtain ⟨J, hJ⟩ := hT.top
    have := (tendsto_const_nhds (x := diagI (turnedEnds φ 3))).sub (hJ.tendsto_term s hs)
    rw [show CR.diagTerm (fun k' _ => turnedEnds φ 3 k') (0, 0) = diagI (turnedEnds φ 3) from rfl,
      sub_self] at this
    refine this.congr' ?_
    filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop (a + 1))] with x hx
    rw [hone x hx.2, one_smul]
  · rw [sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot a)] with x hx
    exact (hz x hx.2).symm
  · show turnedPotential k B x + χ x • _ = _
    rw [hone x hx, one_smul, add_sub_cancel]
  · rw [add_sub_cancel_left]
    rcases le_or_gt x.2 a with ht | ht
    · rw [hz x ht, norm_zero]; exact hε.le
    have hxp := interior_strip_subset (C := ({0, k} : Finset ℝ)) hx
    obtain ⟨hy, hc⟩ := hL x hxp (by linarith)
    have hy2 : |(holoMap (turnStrip k) x).2 - (k - x.2)| ≤ 1 :=
      le_trans (norm_snd_le (holoMap (turnStrip k) x - (1 - x.1, k - x.2)))
        (hy.trans (min_le_left _ _))
    rw [abs_le] at hy2
    suffices hD : ‖diagI (turnedEnds φ 3) - turnedPotential k B x‖ ≤ ε by
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v)))
    rw [turnedPotential_apply, hst (holoMap (turnStrip k) x) (by linarith), hend, ← norm_neg,
      neg_sub, sub_neg_eq_add]
    refine (norm_conj_smul_add_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hc.trans (min_le_right _ _)) (norm_nonneg _)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (diagI (φ 0))]

/-- The turned gluing, at one point, is nearly the gluing of the turned parts. -/
theorem exists_norm_turned_glue_sub_le (hk : 0 < k) (he : IsGluedEnds (-1) φ φ' e e')
    (hS : IsPotential e e' S) (hSs : IsStatic e e' R S) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ∀ T ≥ L, ∀ x ∈ interior strip, ∀ Bs : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ‖Bs x - turnedPotential k B x‖ ≤ ε →
      ‖turnedPotential k (endGlueField (-1) B S (diagI (φ (endIndex (-1)))) (T - k / 2)) x -
        endGlueField 1 Bs (flipField S) (diagI (turnedEnds φ (endIndex 1))) T x‖ ≤ 2 * ε := by
  obtain ⟨M, hM⟩ := hS.exists_bound
  obtain ⟨b, hb, hmod⟩ := exists_modulus_of_isStatic hS hSs (half_pos hε)
  set V := diagI (φ (endIndex (-1))) with hV
  obtain ⟨L, hL⟩ := exists_turnStrip_near hk (lt_min (half_pos hb)
    (div_pos (half_pos hε) (show 0 < |M| + ‖V‖ + 1 by positivity)))
  refine ⟨|R| + |L| + k + 1, fun T hT x hx Bs hBs => ?_⟩
  have hxp := interior_strip_subset (C := ({0, k} : Finset ℝ)) hx
  set y := holoMap (turnStrip k) x
  set c := turnDeriv k (equivRealProdCLM.symm x)
  set q := moveTime (sideShift (-1) (T - k / 2)) y with hq
  set q₀ := turn (moveTime (sideShift 1 T) x)
  have hq₀ : q₀ = (1 - x.1, 2 * T - x.2) := by
    simp [q₀, turn_apply, moveTime, sideShift]
  have hqs : q = (y.1, y.2 + 2 * T - k) := by
    refine Prod.ext (by simp [q, moveTime]) ?_
    simp [q, moveTime, sideShift]
    ring
  have hend : diagI (turnedEnds φ (endIndex 1)) = -V := by
    rw [hV, ← diagI_neg]
    simp [endIndex, turnedEnds]
  have hstat : ∀ z : ℝ × ℝ, R ≤ z.2 → S z = V := fun z hz =>
    he.static_inner hSs (by simpa using hz)
  rw [turnedPotential_apply]
  simp only [endGlueField, hend, flipField]
  rw [smul_add, ← turnedPotential_apply,
    show turnedPotential k B x + conj c • (S q - V) - (Bs x + (-S q₀ - -V)) =
      -(Bs x - turnedPotential k B x) + (conj c • (S q - V) + (S q₀ - V)) by abel, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
  rcases lt_or_ge x.2 L with hxL | hxL
  · have hy := sub_one_le_turnStrip_snd hxp
    have h1 : R ≤ q.2 := by
      rw [hqs]
      rcases le_total 0 (k - x.2) with hs | hs
      · rw [min_eq_left hs] at hy
        show R ≤ y.2 + 2 * T - k
        linarith [le_abs_self R, abs_nonneg L, abs_nonneg R]
      · rw [min_eq_right hs] at hy
        show R ≤ y.2 + 2 * T - k
        linarith [le_abs_self R, le_abs_self L, abs_nonneg R, abs_nonneg L]
    have h2 : R ≤ q₀.2 := by
      rw [hq₀]
      show R ≤ 2 * T - x.2
      linarith [le_abs_self R, le_abs_self L, abs_nonneg R, abs_nonneg L]
    rw [hstat q h1, hstat q₀ h2, sub_self, smul_zero, add_zero, norm_zero]
    exact hε.le
  obtain ⟨hy, hc⟩ := hL x hxp hxL
  have hys : q ∈ strip := by
    rw [hqs]
    exact ⟨(mapsTo_turnStrip_puncturedStrip hk hxp).1.1, trivial⟩
  have hx1 := (interior_subset hx : x ∈ strip).1
  have h0s : q₀ ∈ strip := by
    rw [hq₀]
    exact ⟨⟨by linarith [hx1.2], by linarith [hx1.1]⟩, trivial⟩
  have hd : ‖q₀ - q‖ < b := by
    rw [norm_sub_rev, show q - q₀ = y - (1 - x.1, k - x.2) by
      rw [hqs, hq₀]
      exact Prod.ext rfl (by simp only [Prod.snd_sub]; ring)]
    exact (hy.trans (min_le_left _ _)).trans_lt (half_lt_self hb)
  rw [show conj c • (S q - V) + (S q₀ - V) =
    (conj c • (S q - V) + (S q - V)) + (S q₀ - S q) by abel, ← add_halves ε]
  refine (norm_add_le _ _).trans (add_le_add ((norm_conj_smul_add_le _ _).trans ?_)
    (hmod q₀ h0s q hys hd))
  refine (mul_le_mul (hc.trans (min_le_right _ _)) ((norm_sub_le _ _).trans (add_le_add
    ((hM q hys).trans (le_abs_self M)) le_rfl)) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Turned glued potentials are patched** from the turned parts, up to every error for long
windows. -/
theorem exists_isPatched_turned (hk : 1 / 5 ≤ k) (he : IsGluedEnds (-1) φ φ' e e')
    (hB : IsRectanglePotential (dualHeight k) φ B)
    (hst : ∀ x : ℝ × ℝ, dualHeight k + 3 ≤ -x.2 → B x = diagI (φ 0))
    (hS : IsPotential e e' S) (hSs : IsStatic e e' R S) :
    ∃ c : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, k} : Finset ℝ) T),
      IsRectanglePotential (dualHeight k) φ'
        (endGlueField (-1) B S (diagI (φ (endIndex (-1)))) (T - k / 2)) →
      (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).IsPatched
        (rectangleModelMap hk
          (turnedPotential k (endGlueField (-1) B S (diagI (φ (endIndex (-1)))) (T - k / 2))))
        (rectangleModelMap hk (turnedPotential k B)) (spacedStripMap (flipField S)) c ε := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨c, K, hc, hK, hp⟩ :=
    exists_isPatched_endPatching d (C := ({0, k} : Finset ℝ)) (p := 4) (isSpaced_pair hk)
      zero_le_one
  set N : ℝ := (1 + 9 * ((({0, k} : Finset ℝ).card : ℕ) : ℝ)) ^ 2
  set c' := max c N
  have hc' : 0 ≤ c' := (zero_le_one.trans hc).trans (le_max_left _ _)
  refine ⟨c', fun ε hε => ?_⟩
  set ε₁ := ε / (8 * (c' + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨R₁, Bs, hBs, hBst, hBsn⟩ := exists_static_near_turned hk0 hB hst hε₁0
  have hT := he.turned
  have hfs := isStatic_flipField hSs
  have hfp := isPotential_flip hS
  obtain ⟨M, hM⟩ := hfp.exists_bound
  obtain ⟨L, hL⟩ := exists_norm_turned_glue_sub_le (B := B) hk0 he hS hSs hε₁0
  by_cases hex : ∃ B', IsRectanglePotential (dualHeight k) φ' B'
  swap
  · exact Eventually.of_forall fun T _ _ hW => absurd ⟨_, hW⟩ hex
  obtain ⟨L', hL'⟩ := exists_isRectanglePotential_endGlueField hk0.le
    (isRectanglePotential_turned hk0 hex.choose_spec) hT hfp hfs
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop L', eventually_ge_atTop (2 * |R|),
    eventually_ge_atTop (2 * |R₁|), eventually_ge_atTop (2 * K / ε), eventually_gt_atTop (0 : ℝ)]
    with T hTL hTL' hTR hTR₁ hTK hT0 hT4 hTF hW
  have hG := hL' T hTL' Bs hBs
  have hWT := isRectanglePotential_turned hk0 hW
  have hexact := hp 1 T T le_rfl hT4 hTF _ _ _ _ Bs (flipField S) _ _ _
    (isLeadMap_rectangleModelMap (hh := hk) hG) (isLeadMap_rectangleModelMap (hh := hk) hBs)
    (isModelMap_spacedStripMap hfp.contDiffOn.continuousOn hM)
    (fun _ _ v => ⟨(norm_mulI v).trans_le (one_mul _).ge, (norm_mulI v).trans_le (one_mul _).ge,
      (norm_mulI v).trans_le (one_mul _).ge⟩)
    (fun x _ hx => ⟨rfl, (add_eq_left).2 (sub_eq_zero.2 (hT.static_inner hfs (by
      simp [moveTime, sideShift] at hx ⊢
      linarith [le_abs_self R])))⟩)
    fun x _ hx => ⟨rfl, by
      rw [endGlueField, hBst x (by simp at hx; linarith [le_abs_self R₁])]
      exact add_sub_cancel _ _⟩
  have hcut : ‖(endPatching d 4 1 (isSpaced_pair hk) le_rfl hT4 hTF).cutE‖ ≤ c' ∧
      ‖(endPatching d 4 1 (isSpaced_pair hk) le_rfl hT4 hTF).cutE'‖ ≤ c' :=
    ⟨ContinuousLinearMap.opNorm_le_bound _ hc' fun f =>
      (norm_endShift_le (isShiftCut_endCut_main (σ := 1) le_rfl hT4 hTF) le_rfl le_rfl f).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    ContinuousLinearMap.opNorm_le_bound _ hc' fun f =>
      (norm_endShift_le (isShiftCut_endCut_strip (σ := 1) le_rfl hT4 hTF) (by simp) le_rfl f).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  refine isPatched_mono_const (isPatched_of_norm_sub_le (ε := 2 * ε₁)
    (isPatched_mono_const hexact (le_max_left _ _) (show K / T ≤ ε / 2 by
      rw [div_le_iff₀ hT0]
      rw [div_le_iff₀ hε] at hTK
      linarith)) hcut.1 hcut.2
    (norm_rectangleModelMap_sub_le hWT hG (by positivity) fun x hx =>
      hL T hTL x hx Bs (hBsn x hx))
    (norm_rectangleModelMap_sub_le (isRectanglePotential_turned hk0 hB) hBs (by positivity)
      fun x hx => by rw [norm_sub_rev]; exact (hBsn x hx).trans (by linarith))
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
      rw [sub_self, zero_apply, norm_zero]
      positivity)) le_rfl ?_
  have h8 : ε₁ * (8 * (c' + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

end FloerTheory.RectangleSigns

end
