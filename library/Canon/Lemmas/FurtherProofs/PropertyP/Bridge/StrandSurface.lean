/-
The boundary of the region between two strands is a closed surface of genus two.
-/
import Canon.Lemmas.Manifold.RadialShell
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRegion
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The boundary of the region between two strands

The surface is the double of a disc with two round holes.  Radial maps change the radii of the holes
and of the disc, so it is the standard surface of genus two.

## Main results

* `FurtherProofs.PropertyP.isOfType_strandSurface`
-/

open Set Complex
open Manifold (radialAbout norm_radialAbout_sub radialAbout_radialAbout)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Radial maps -/

/-- An increasing map of the line which moves one point and is the identity outside an interval. -/
private theorem exists_orderIso_apply_eq {a b r s : ℝ} (har : a < r) (hrb : r < b) (has : a < s)
    (hsb : s < b) : ∃ g : ℝ ≃o ℝ, (∀ t ≤ a, g t = t) ∧ (∀ t, b ≤ t → g t = t) ∧ g r = s := by
  wlog h : r ≤ s generalizing r s
  · obtain ⟨g, h1, h2, h3⟩ := this has hsb har hrb (le_of_not_ge h)
    exact ⟨g.symm, fun t ht => g.symm_apply_eq.2 (h1 t ht).symm, fun t ht =>
      g.symm_apply_eq.2 (h2 t ht).symm, g.symm_apply_eq.2 h3.symm⟩
  have hα : 0 < (s - a) / (r - a) := div_pos (by linarith) (by linarith)
  have hβ : 0 < (b - s) / (b - r) := div_pos (by linarith) (by linarith)
  have hα1 : 1 ≤ (s - a) / (r - a) := (one_le_div (by linarith)).2 (by linarith)
  have hβ1 : (b - s) / (b - r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  let g (t : ℝ) : ℝ :=
    max t (min (a + (s - a) / (r - a) * (t - a)) (b + (b - s) / (b - r) * (t - b)))
  have hg : StrictMono g := fun x y h => max_lt_max h (min_lt_min (by gcongr) (by gcongr))
  have h1 : ∀ t ≤ a, g t = t := fun t ht => max_eq_left ((min_le_left _ _).trans (by nlinarith))
  have h2 : ∀ t, b ≤ t → g t = t := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by nlinarith))
  have hgs : Function.Surjective g := by
    have hc : Continuous g := by fun_prop
    refine hc.surjective ?_ ?_
    · exact Filter.tendsto_atTop_mono (fun t => le_max_left _ _) Filter.tendsto_id
    · exact Filter.tendsto_id.congr' (Filter.eventually_atBot.2 ⟨a, fun t ht => (h1 t ht).symm⟩)
  refine ⟨hg.orderIsoOfSurjective g hgs, h1, h2, ?_⟩
  show max r (min (a + (s - a) / (r - a) * (r - a)) (b + (b - s) / (b - r) * (r - b))) = s
  have h3 : (b - s) / (b - r) * (r - b) = s - b := by
    rw [← neg_sub b r, mul_neg, div_mul_cancel₀ _ (by linarith), neg_sub]
  rw [div_mul_cancel₀ _ (by linarith), h3, add_sub_cancel, add_sub_cancel, min_self, max_eq_right h]

private theorem continuous_radialAbout (w : ℂ) {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0)
    (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) : Continuous (radialAbout w g) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z w with rfl | hz
  · rw [ContinuousAt, show radialAbout z g z = z by simp [radialAbout],
      tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ ζ, ‖radialAbout z g ζ - z‖ = g ‖ζ - z‖ := fun ζ => by
      rcases eq_or_ne ζ z with rfl | h
      · simp [radialAbout, h0]
      · exact norm_radialAbout_sub h (hg0 _ (norm_nonneg _))
    simp only [h1]
    have h2 : Continuous fun ζ => g ‖ζ - z‖ := by fun_prop
    simpa [h0] using h2.tendsto z
  · have h1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
    unfold radialAbout
    fun_prop (disch := assumption)

/-- A radial homeomorphism which moves one circle to another one. -/
private theorem exists_radialHomeomorph (w : ℂ) {a b r s : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hrb : r < b) (has : a < s) (hsb : s < b) : ∃ (θ : ℂ ≃ₜ ℂ) (g : ℝ ≃o ℝ), g r = s ∧ g a = a ∧
      g b = b ∧ (∀ z, ‖θ z - w‖ = g ‖z - w‖) ∧ ∀ z, ‖z - w‖ ≤ a ∨ b ≤ ‖z - w‖ → θ z = z := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_orderIso_apply_eq har hrb has hsb
  have h0 : g 0 = 0 := hg1 0 ha
  have h0' : g.symm 0 = 0 := g.symm_apply_eq.2 h0.symm
  have hpos : ∀ {g : ℝ ≃o ℝ}, g 0 = 0 → ∀ t, 0 ≤ t → 0 ≤ g t := fun {g} h0 t ht =>
    h0 ▸ g.monotone ht
  have hinv : ∀ {g : ℝ ≃o ℝ}, g 0 = 0 → ∀ z, radialAbout w g.symm (radialAbout w g z) = z :=
    fun {g} h0 z => by
      rcases eq_or_ne z w with rfl | hz
      · simp [radialAbout]
      · exact radialAbout_radialAbout hz (h0 ▸ g.strictMono (norm_pos_iff.2 (sub_ne_zero.2 hz)))
          (g.symm_apply_apply _)
  refine ⟨{
    toFun := radialAbout w g
    invFun := radialAbout w g.symm
    left_inv := hinv h0
    right_inv := hinv (g := g.symm) h0'
    continuous_toFun := continuous_radialAbout w g.continuous h0 (hpos h0)
    continuous_invFun := continuous_radialAbout w g.symm.continuous h0' (hpos h0') }, g, hg3,
      hg1 a le_rfl, hg2 b le_rfl, fun z => ?_, fun z hz => ?_⟩
  · show ‖radialAbout w g z - w‖ = _
    rcases eq_or_ne z w with rfl | hz
    · simp [radialAbout, h0]
    · exact norm_radialAbout_sub hz (hpos h0 _ (norm_nonneg _))
  · show radialAbout w g z = z
    rcases eq_or_ne z w with rfl | hz'
    · simp [radialAbout]
    · exact Manifold.radialAbout_of_eq hz' (hz.elim (hg1 _) (hg2 _))

/-! ### Doubles of domains in the plane -/

private theorem nonneg_iff_of_sign_eq {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    0 ≤ x ↔ 0 ≤ y := by
  rw [← sign_nonneg_iff, h, sign_nonneg_iff]

private theorem eq_zero_iff_of_sign_eq {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    x = 0 ↔ y = 0 := by
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

/-- The map from the double of one domain to that of another. -/
private def doubleMap {φ ψ : ℂ → ℝ} (θ : ℂ → ℂ)
    (h : ∀ z, SignType.sign (φ z) = SignType.sign (ψ (θ z))) (p : {p : ℝ × ℂ | p.1 ^ 2 = φ p.2}) :
    {p : ℝ × ℂ | p.1 ^ 2 = ψ p.2} :=
  ⟨(if 0 ≤ p.1.1 then √(ψ (θ p.1.2)) else -√(ψ (θ p.1.2)), θ p.1.2), by
    have h1 : 0 ≤ ψ (θ p.1.2) := (nonneg_iff_of_sign_eq (h _)).1 (p.2 ▸ sq_nonneg _)
    show (if 0 ≤ p.1.1 then √(ψ (θ p.1.2)) else -√(ψ (θ p.1.2))) ^ 2 = ψ (θ p.1.2)
    split_ifs
    · exact Real.sq_sqrt h1
    · rw [neg_sq, Real.sq_sqrt h1]⟩

private theorem continuous_doubleMap {φ ψ : ℂ → ℝ} (hψ : Continuous ψ) {θ : ℂ → ℂ}
    (hθ : Continuous θ) (h : ∀ z, SignType.sign (φ z) = SignType.sign (ψ (θ z))) :
    Continuous (doubleMap θ h) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_const (by fun_prop) fun p hp => ?_) (by fun_prop)) _
  have h1 : φ p.1.2 = 0 := by
    rw [← p.2, ← hp, zero_pow two_ne_zero]
  rw [(eq_zero_iff_of_sign_eq (h _)).1 h1, Real.sqrt_zero, neg_zero]

private theorem doubleMap_doubleMap {φ ψ : ℂ → ℝ} {θ θ' : ℂ → ℂ} (hθ : ∀ z, θ' (θ z) = z)
    (h : ∀ z, SignType.sign (φ z) = SignType.sign (ψ (θ z)))
    (h' : ∀ z, SignType.sign (ψ z) = SignType.sign (φ (θ' z)))
    (p : {p : ℝ × ℂ | p.1 ^ 2 = φ p.2}) : doubleMap θ' h' (doubleMap θ h p) = p := by
  have h0 : p.1.1 ^ 2 = φ p.1.2 := p.2
  refine Subtype.ext (Prod.ext ?_ (hθ _))
  show (if 0 ≤ (if 0 ≤ p.1.1 then √(ψ (θ p.1.2)) else -√(ψ (θ p.1.2))) then √(φ (θ' (θ p.1.2)))
    else -√(φ (θ' (θ p.1.2)))) = p.1.1
  rw [hθ, ← h0, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 p.1.1 with h1 | h1
  · rw [if_pos h1, if_pos (Real.sqrt_nonneg _), abs_of_nonneg h1]
  · have h2 : 0 < ψ (θ p.1.2) := by
      rw [← sign_eq_one_iff, ← h, sign_eq_one_iff, ← h0]
      exact sq_pos_iff.2 h1.ne
    rw [if_neg h1.not_ge, if_neg (neg_neg_iff_pos.2 (Real.sqrt_pos.2 h2)).not_ge, abs_of_neg h1,
      neg_neg]

/-! ### The standard surface -/

/-- The function which defines the standard surface of genus two. -/
private def standardProfile (w : ℂ) : ℝ :=
  (1 - ‖w‖ ^ 2) * ((‖w + 1 / 2‖ ^ 2 - (1 / 6) ^ 2) * (‖w - 1 / 2‖ ^ 2 - (1 / 6) ^ 2))

private theorem continuous_standardProfile : Continuous standardProfile := by
  unfold standardProfile
  fun_prop

private theorem sign_sq_sub_sq {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    SignType.sign (x ^ 2 - r ^ 2) = SignType.sign (x - r) := by
  rw [sq_sub_sq, sign_mul, sign_pos (by linarith), one_mul]

private theorem sign_apply_sub {g : ℝ ≃o ℝ} {r s x : ℝ} (h : g r = s) :
    SignType.sign (g x - s) = SignType.sign (x - r) := by
  subst h
  rcases lt_trichotomy x r with h | rfl | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (sub_neg.2 (g.strictMono h))]
  · simp
  · rw [sign_pos (sub_pos.2 h), sign_pos (sub_pos.2 (g.strictMono h))]

/-- The radii of the disc and of its holes are changed. -/
private theorem exists_homeomorph_sign {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    ∃ θ : ℂ ≃ₜ ℂ, ∀ z, SignType.sign (strandProfile c z) =
      SignType.sign (standardProfile (θ z)) := by
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 < e ∧ e ^ 2 = c := ⟨√c, Real.sqrt_pos.2 hc, Real.sq_sqrt hc.le⟩
  have he' : e ≤ 1 / 4 := by nlinarith
  have hR : 4 ≤ e⁻¹ := (le_inv_comm₀ (by norm_num) he).2 (by linarith)
  obtain ⟨U, u, hu1, -, hu2, hu3, hU⟩ := exists_radialHomeomorph I (a := 0) (b := 1 / 2) (r := e)
    (s := 1 / 3) le_rfl he (by linarith) (by norm_num) (by norm_num)
  obtain ⟨L, l, hl1, -, hl2, hl3, hL⟩ := exists_radialHomeomorph (-I) (a := 0) (b := 1 / 2) (r := e)
    (s := 1 / 3) le_rfl he (by linarith) (by norm_num) (by norm_num)
  obtain ⟨O, o, ho1, ho2, -, ho3, hO⟩ := exists_radialHomeomorph 0 (a := 7 / 4) (b := e⁻¹ + 1)
    (r := e⁻¹) (s := 2) (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
  simp only [sub_neg_eq_add, sub_zero] at hl3 hL ho3 hO
  have hI := two_le_norm_sub_I_add_norm_add_I
  have hI1 (z : ℂ) : ‖z‖ ≤ ‖z - I‖ + 1 := by simpa using norm_le_norm_sub_add z I
  have hI2 (z : ℂ) : ‖z‖ ≤ ‖z + I‖ + 1 := by simpa using norm_sub_le (z + I) I
  have key : ∀ z, SignType.sign (‖z‖ - e⁻¹) = SignType.sign (‖O (L (U z))‖ - 2) ∧
      SignType.sign (‖z - I‖ - e) = SignType.sign (‖O (L (U z)) - I‖ - 1 / 3) ∧
      SignType.sign (‖z + I‖ - e) = SignType.sign (‖O (L (U z)) + I‖ - 1 / 3) := fun z => by
    have hp : ∀ {x y : ℝ}, 0 < x → 0 < y → SignType.sign x = SignType.sign y := fun hx hy => by
      rw [sign_pos hx, sign_pos hy]
    have hn : ∀ {x y : ℝ}, x < 0 → y < 0 → SignType.sign x = SignType.sign y := fun hx hy => by
      rw [sign_neg hx, sign_neg hy]
    rcases lt_or_ge ‖z - I‖ (1 / 2) with h1 | h1
    · have h2 : ‖U z - I‖ < 1 / 2 := by
        rw [hu3, ← hu2]
        exact u.strictMono h1
      have h3 := hI z
      have h4 := hI (U z)
      have h5 := hI1 z
      have h6 := hI1 (U z)
      rw [hL _ (.inr (by linarith)), hO _ (.inl (by linarith))]
      exact ⟨hn (by linarith) (by linarith), by rw [hu3, sign_apply_sub hu1],
        hp (by linarith) (by linarith)⟩
    rw [hU z (.inr h1)]
    rcases lt_or_ge ‖z + I‖ (1 / 2) with h2 | h2
    · have h3 : ‖L z + I‖ < 1 / 2 := by
        rw [hl3, ← hl2]
        exact l.strictMono h2
      have h4 := hI (L z)
      have h5 := hI2 z
      have h6 := hI2 (L z)
      rw [hO _ (.inl (by linarith))]
      exact ⟨hn (by linarith) (by linarith), hp (by linarith) (by linarith),
        by rw [hl3, sign_apply_sub hl1]⟩
    rw [hL z (.inr h2)]
    refine ⟨by rw [ho3, sign_apply_sub ho1], ?_⟩
    rcases le_or_gt ‖z‖ (7 / 4) with h3 | h3
    · rw [hO z (.inl h3)]
      exact ⟨hp (by linarith) (by linarith), hp (by linarith) (by linarith)⟩
    · have h4 : 7 / 4 < ‖O z‖ := by
        rw [ho3, ← ho2]
        exact o.strictMono h3
      exact ⟨hp (by linarith) (by linarith [hI1 (O z)]), hp (by linarith) (by linarith [hI2 (O z)])⟩
  have h2 : -I / 2 ≠ 0 := by simp
  refine ⟨((U.trans L).trans O).trans (Homeomorph.mulLeft₀ _ h2), fun z => ?_⟩
  obtain ⟨h3, h4, h5⟩ := key z
  show _ = SignType.sign (standardProfile (-I / 2 * O (L (U z))))
  generalize O (L (U z)) = w at *
  have h6 : ‖-I / 2‖ = 1 / 2 := by simp
  have h7 : -I / 2 * w + 1 / 2 = -I / 2 * (w + I) := by linear_combination (1 / 2 : ℂ) * I_mul_I
  have h8 : -I / 2 * w - 1 / 2 = -I / 2 * (w - I) := by linear_combination (-1 / 2 : ℂ) * I_mul_I
  have h9 : standardProfile (-I / 2 * w) = 1 / 64 * ((2 ^ 2 - ‖w‖ ^ 2) *
      ((‖w - I‖ ^ 2 - (1 / 3) ^ 2) * (‖w + I‖ ^ 2 - (1 / 3) ^ 2))) := by
    rw [standardProfile, h7, h8, norm_mul, norm_mul, norm_mul, h6]
    ring
  have h10 : ∀ {x r : ℝ}, 0 ≤ x → 0 < r → SignType.sign (r ^ 2 - x ^ 2) = -SignType.sign (x - r) :=
    fun hx hr => by rw [← neg_sub, Left.sign_neg, sign_sq_sub_sq hx hr]
  rw [h9, strandProfile, sign_mul, sign_mul, sign_mul, sign_mul, sign_mul, sign_mul,
    sign_pos (inv_pos.2 hc), sign_pos (a := (1 / 64 : ℝ)) (by norm_num), ← inv_pow,
    h10 (norm_nonneg _) (inv_pos.2 he), h10 (norm_nonneg _) two_pos,
    sign_sq_sub_sq (norm_nonneg _) he, sign_sq_sub_sq (norm_nonneg _) he,
    sign_sq_sub_sq (norm_nonneg _) (by norm_num), sign_sq_sub_sq (norm_nonneg _) (by norm_num),
    h3, h4, h5]

private theorem mem_standard_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ Surface.standard 2 ↔ q 2 ^ 2 = standardProfile ⟨q 0, q 1⟩ := by
  refine Eq.congr_right ?_
  simp only [standardProfile, Complex.sq_norm, Complex.normSq_apply, Fin.prod_univ_two]
  norm_num
  ring

/-- The standard surface is the double of a disc with two holes. -/
private def standardHomeomorph :
    Surface.standard 2 ≃ₜ {p : ℝ × ℂ | p.1 ^ 2 = standardProfile p.2} where
  toFun q := ⟨(q.1 2, ⟨q.1 0, q.1 1⟩), mem_standard_iff.1 q.2⟩
  invFun p := ⟨!₂[p.1.2.re, p.1.2.im, p.1.1], mem_standard_iff.2 p.2⟩
  left_inv q := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv p := rfl
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun q : Surface.standard 2 => (q.1 0, q.1 1)))) _
  continuous_invFun := by fun_prop

/-- **The boundary of the region** is a closed surface of genus two. -/
theorem isOfType_strandSurface {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    Surface.IsOfType {p : ℝ × ℂ | strandHeight c p = 0} 2 0 0 := by
  obtain ⟨θ, hθ⟩ := exists_homeomorph_sign hc hc'
  have hθ' : ∀ z, SignType.sign (standardProfile z) = SignType.sign (strandProfile c (θ.symm z)) :=
    fun z => by rw [hθ, θ.apply_symm_apply]
  let e : {p : ℝ × ℂ | p.1 ^ 2 = strandProfile c p.2} ≃ₜ
      {p : ℝ × ℂ | p.1 ^ 2 = standardProfile p.2} :=
    { toFun := doubleMap θ hθ
      invFun := doubleMap θ.symm hθ'
      left_inv := doubleMap_doubleMap θ.symm_apply_apply hθ hθ'
      right_inv := doubleMap_doubleMap θ.apply_symm_apply hθ' hθ
      continuous_toFun := continuous_doubleMap continuous_standardProfile θ.continuous hθ
      continuous_invFun := continuous_doubleMap (contDiff_strandProfile c).continuous
        θ.symm.continuous hθ' }
  have h1 : {p : ℝ × ℂ | strandHeight c p = 0} = {p | p.1 ^ 2 = strandProfile c p.2} :=
    Set.ext fun p => sub_eq_zero.trans eq_comm
  exact Surface.isOfType_of_homeomorph_standard
    (((Homeomorph.setCongr h1).trans e).trans standardHomeomorph.symm)

end FurtherProofs.PropertyP
