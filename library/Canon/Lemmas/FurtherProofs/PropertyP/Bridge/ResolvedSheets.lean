/-
Two sheets of holes which cross are replaced by sheets which are joined.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinHoleConj
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetLaws
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRing

/-!
# Resolving the crossing of two sheets

Two sheets of holes in a collar cross at different times.  If the sheets which are joined in the
wrong way make all numbers zero, then they can be replaced by sheets which are joined next to the
crossing.

## Main result

* `FurtherProofs.PropertyP.IsSheetPair.replaces_crossing`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The conjugate of a number is a square times this number. -/
private theorem sq_norm_div_mul {f : ℂ} (hf : f ≠ 0) : (‖f‖ / f) ^ 2 * f = conj f := by
  rw [div_pow, ← Complex.conj_mul' f]
  field_simp

variable {n : Counting} {C : HoledCylinder} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → C} {B E : C → ℂ}
  {P : ℝ × C → ℂ} {U₀ : Set (ℝ × C)}

/-- Sheets which are joined have no holes at other times. -/
theorem IsSheetPair.eq_zero_of_joinHole (h : IsSheetPair ρ g J B E) {θ s : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {y : C} (h0 : joinHole θ s (E y) (B y) = 0) : s = 0 := by
  rcases h.left_eq y with h1 | ⟨x, t, ht, rfl⟩
  · rw [h1, joinHole_neg_one] at h0
    exact ((fibreHole_eq_zero_iff (h.right.norm_eq_one y)).1
      ((mul_eq_zero.1 h0).resolve_left two_ne_zero)).1
  · have h1 := h.one_lt
    rw [h.left_apply x ⟨by linarith [ht.1], by linarith [ht.2]⟩, show B (J (x, t)) =
      Complex.exp ((B (J (x, t))).arg * Complex.I) by simpa [h.right.norm_eq_one] using
        (Complex.norm_mul_exp_arg_mul_I (B (J (x, t)))).symm] at h0
    exact (exists_deriv_joinHole hθ h0).1

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S]

/-- If the sheets which are joined in the wrong way everywhere are invisible, so are those which are
joined in the wrong way at the crossing. -/
theorem IsSheetPair.isInvisible_joinHole (hU₀ : IsOpen U₀) (hJU : sheetCore J ⊆ U₀)
    (hUC : U₀ ⊆ C.region) (h : IsSheetPair ρ g J B E) {b : S → ℂ} (hg : IsCrossing g b)
    (hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P)
    (hP0 : ∀ p, p.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) → P p ≠ 0)
    {hW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun p => P p * joinHole 1 (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) C.region}
    (hW' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun p => P p * joinHole 0 (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) C.region)
    (h0 : (C.withHole _ hW).IsInvisible n U₀) : (C.withHole _ hW').IsInvisible n U₀ := by
  have h1 : ∀ θ ∈ Icc (0 : ℝ) 1, 1 - θ ∈ Icc (0 : ℝ) 1 := fun θ hθ =>
    ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × C) =>
      (fun θ s z w => joinHole (1 - θ) s (conj z) w) q.1 (q.2.1 - 1 / 2) (E q.2.2) (B q.2.2) :=
    (contMDiff_joinHole h.left.star h.right).comp ((contMDiff_const.sub contMDiff_fst).prodMk
      contMDiff_snd)
  obtain ⟨k1, k2, k3⟩ := h.path hg (Φ := fun θ s z w => joinHole (1 - θ) s (conj z) w) h2
    (fun θ s w => by simp only [map_neg, map_one, joinHole_neg_one]) (fun θ hθ s t β h0 => by
        obtain ⟨rfl, w, w', hw, hw', him⟩ := exists_deriv_joinHole_conj (h1 θ hθ) h0
        exact ⟨by norm_num, w, w', hw, hw', him⟩) hP hP0
  have k4 : ∀ θ F (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region)
      (hθ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × C =>
        P p * joinHole (1 - θ) (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) C.region),
      (fun p : ℝ × C => P p * joinHole (1 - θ) (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) = F →
      ((C.withHole F hF).IsInvisible n U₀ ↔ (C.withHole _ hθ).IsInvisible n U₀) := by
    rintro θ _ _ _ rfl
    rfl
  have k5 : ∀ θ : ℝ, ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × C =>
      P p * joinHole (1 - θ) (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) C.region := fun θ =>
    (k1.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
  rw [k4 1 _ hW' (k5 1) (by simp only [sub_self])]
  rw [k4 0 _ hW (k5 0) (by simp only [sub_zero])] at h0
  exact HoledCylinder.IsInvisible.of_path k1.contMDiffOn (k5 0) (k5 1) h.isCompact_sheetCore hU₀ hJU
    hUC k2 (fun p _ => k3 p) h0

/-- **Two sheets which cross at different times and sheets which are joined at the crossing**
replace each other. -/
theorem IsSheetPair.replaces_crossing [CompactSpace C] [T2Space S] (hn : IsInvariant n)
    (hn' : ResolvesCrossings n) (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ)
    (hU₀ : IsOpen U₀) (hJU : sheetCore J ⊆ U₀) (hUC : U₀ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h : IsSheetPair ρ g J B E) (hb : IsCircleMap C.right)
    (hg : IsCrossing g fun s => C.right (J (s, 0)))
    (hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P)
    (hP0 : ∀ p, p.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) → P p ≠ 0) (hP1 : ∀ p, p.1 < 0 → P p ≠ 0)
    (hW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun p => P p * joinHole 1 (p.1 - 1 / 2) (conj (E p.2)) (B p.2)) C.region)
    (h0 : (C.withHole _ hW).IsInvisible n U₀) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    C.Replaces n (fun p => P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2))
      (fun p => P p * passHole η 0 (p.1 - 1 / 2) (E p.2) (B p.2)) ∧
    C.Replaces n (fun p => P p * passHole η 0 (p.1 - 1 / 2) (E p.2) (B p.2))
      fun p => P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2) := by
  have hUC' : U₀ ⊆ C.region := fun p hp => hC.symm ▸
    ⟨⟨by linarith [(hUC hp).1.1], (hUC hp).1.2⟩, mem_univ _⟩
  obtain ⟨κ, k1, k2, k4, k5, k6, k7⟩ := h.exists_ring hb hg C.isLocalFrameOn hη
  have hκ : ∀ q ∈ ring 3, (κ q).1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) := fun q hq => by
    have h1 : Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < 3 ^ 2 := hq.2
    have h2 : |q.2.re| < 3 := (Complex.abs_re_le_norm q.2).trans_lt
      (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by nlinarith [sq_nonneg (Real.log ‖q.1‖)]))
    rw [abs_lt] at h2
    rw [(k6 q hq).1]
    constructor <;> linarith
  have k3 : MapsTo κ (ring 3) C.region := fun q hq => hC.symm ▸
    ⟨⟨by linarith [(hκ q hq).1], by linarith [(hκ q hq).2]⟩, mem_univ _⟩
  have e0 : ∀ q ∈ ring 3, (κ q).1 - 1 / 2 = q.2.re / 10 := fun q hq => by
    rw [(k6 q hq).1]
    ring
  have e1 := fun q hq => sheets_eq_ring hη hq (k6 q hq).2.1 (k6 q hq).2.2
  have n1 := fun q hq => (e1 q hq).2.2.2
  -- the three functions
  have s0 : ∀ {F : ℝ × (ℝ × C) → ℂ}, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F →
      ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => P p * F (0, p)) C.region := fun hF =>
    contMDiffOn_complex_mul hP.contMDiffOn
      (hF.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
  have s1 := s0 (contMDiff_joinHole h.left h.right)
  have s2 := s0 (contMDiff_joinHole h.left.star h.right)
  have s3 := s0 (contMDiff_passHole h.left h.right η)
  -- the factors in the ring
  have c0 : ContinuousOn (fun q => (κ q).2) (ring 3) :=
    continuous_snd.comp_continuousOn k1.continuousOn
  have c1 := h.left.contMDiff.continuous.comp_continuousOn c0
  have c2 := h.right.contMDiff.continuous.comp_continuousOn c0
  have c3 := hP.continuous.comp_continuousOn k1.continuousOn
  let U : ℂ × ℂ → ℂ := fun q => P (κ q) * ((1 + E (κ q).2) * (1 + B (κ q).2) / 100)
  let U' : ℂ × ℂ → ℂ := fun q => P (κ q) * ((1 + conj (E (κ q).2)) * (1 + B (κ q).2) / 100)
  have hU : ContinuousOn U (ring 3) :=
    c3.mul (((continuousOn_const.add c1).mul (continuousOn_const.add c2)).div_const _)
  have hU' : ContinuousOn U' (ring 3) :=
    c3.mul (((continuousOn_const.add (Complex.continuous_conj.comp_continuousOn c1)).mul
      (continuousOn_const.add c2)).div_const _)
  have hU0 : ∀ q ∈ ring 3, U q ≠ 0 := fun q hq => mul_ne_zero (hP0 _ (hκ q hq))
    (div_ne_zero (mul_ne_zero (n1 q hq).1 (n1 q hq).2.2) (by norm_num))
  have hU0' : ∀ q ∈ ring 3, U' q ≠ 0 := fun q hq => mul_ne_zero (hP0 _ (hκ q hq))
    (div_ne_zero (mul_ne_zero (n1 q hq).2.1 (n1 q hq).2.2) (by norm_num))
  have r1 : (C.withHole _ s1).IsRing κ smoothHole := by
    have h1 : ∀ q ∈ ring 3, P (κ q) * joinHole 0 ((κ q).1 - 1 / 2) (E (κ q).2) (B (κ q).2) =
        U q * smoothHole q := fun q hq => by
      rw [e0 q hq, (e1 q hq).1, ← mul_assoc]
    exact HoledCylinder.isRing_withHole k1 k2 k3 k4 k5 s1 hU hU0 (V := fun _ => 1)
      continuousOn_const (fun q hq _ => by rw [h1 q hq, one_pow, one_mul]) fun q hq => by
        rw [h1 q hq, mul_eq_zero_iff_left (hU0 q hq)]
  have r3 : (C.withHole _ s3).IsRing κ crossingHole := by
    have h1 : ∀ q ∈ ring 3, P (κ q) * passHole η 0 ((κ q).1 - 1 / 2) (E (κ q).2) (B (κ q).2) =
        U q * crossingHole q := fun q hq => by
      rw [e0 q hq, (e1 q hq).2.2.1, ← mul_assoc]
    exact HoledCylinder.isRing_withHole k1 k2 k3 k4 k5 s3 hU hU0 (V := fun _ => 1)
      continuousOn_const (fun q hq _ => by rw [h1 q hq, one_pow, one_mul]) fun q hq => by
        rw [h1 q hq, mul_eq_zero_iff_left (hU0 q hq)]
  have r2 : (C.withHole _ s2).IsRing κ foldHole := by
    have h1 : ∀ q ∈ ring 3, P (κ q) * joinHole 0 ((κ q).1 - 1 / 2) (conj (E (κ q).2)) (B (κ q).2) =
        U' q * (if η = 1 then foldHole q else conj (foldHole q)) := fun q hq => by
      rw [e0 q hq, (e1 q hq).2.1, ← mul_assoc]
    refine HoledCylinder.isRing_withHole k1 k2 k3 k4 k5 s2 hU' hU0'
      (V := fun q => if η = 1 then 1 else ‖foldHole q‖ / foldHole q) ?_ (fun q hq h0 => ?_)
      fun q hq => ?_
    · split_ifs
      · exact continuousOn_const
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_foldHole.norm.mono inter_subset_left)).div
            (continuousOn_foldHole.mono inter_subset_left) fun q hq => hq.2
    · rw [h1 q hq]
      split_ifs
      · rw [one_pow, one_mul]
      · rw [sq_norm_div_mul h0]
    · rw [h1 q hq, mul_eq_zero_iff_left (hU0' q hq)]
      split_ifs
      · rfl
      · exact map_eq_zero _
  -- the functions off the ring
  have b0 : ∀ p ∉ κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2},
      pairBump (p.1 - 1 / 2) (E p.2) (B p.2) = 0 := fun p hp => by_contra fun h0 => hp (k7 p h0)
  have b1 := fun p hp => eq_mul_of_pairBump_eq_zero (η := η) (b0 p hp)
  have o1 : (C.withHole _ s3).IsEqualOff (fun p => P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2))
      (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) := by
    have h1 : ∀ p ∉ κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2},
        P p * joinHole 0 (p.1 - 1 / 2) (E p.2) (B p.2) =
          P p * passHole η 0 (p.1 - 1 / 2) (E p.2) (B p.2) := fun p hp => by
      rw [(b1 p hp).1, (b1 p hp).2.1]
    refine ⟨fun {p} _ hp => ?_, fun _ => 1, continuousOn_const, fun p hp => ?_⟩
    · exact Eq.congr_left (h1 p hp)
    · exact (h1 p hp.2).trans (by rw [one_pow, one_mul]; rfl)
  have o2 : (C.withHole _ s3).IsEqualOff
      (fun p => P p * joinHole 0 (p.1 - 1 / 2) (conj (E p.2)) (B p.2))
      (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) := by
    let f : ℝ × C → ℂ := fun p => fibreHole (p.1 - 1 / 2 : ℝ) (E p.2)
    have h1 : ∀ p ∉ κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2},
        (C.withHole _ s3).hole p = P p * (f p * fibreHole (p.1 - 1 / 2 : ℝ) (B p.2)) := fun p hp =>
      congrArg (P p * ·) (b1 p hp).1
    have hf : Continuous f := contDiff_fibreHole.continuous.comp ((Complex.continuous_ofReal.comp
      (continuous_fst.sub continuous_const)).prodMk
        (h.left.contMDiff.continuous.comp continuous_snd))
    refine ⟨fun {p} _ hp => ?_, fun p => ‖f p‖ / f p, ?_, fun p hp => ?_⟩
    · rw [h1 p hp, (b1 p hp).2.2, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, map_eq_zero]
    · refine (Complex.continuous_ofReal.comp hf.norm).continuousOn.div hf.continuousOn
        fun p hp h0 => hp.1.2 ((h1 p hp.2).trans (by rw [h0, zero_mul, mul_zero]))
    · have h2 : f p ≠ 0 := fun h0 => hp.1.2 ((h1 p hp.2).trans (by rw [h0, zero_mul, mul_zero]))
      rw [h1 p hp.2, (b1 p hp.2).2.2, ← sq_norm_div_mul h2]
      ring
  have i0 := h.isInvisible_joinHole hU₀ hJU hUC' hg hP hP0 s2 h0
  have i1 : κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 4} ⊆ U₀ := by
    rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
    have hq3 : q ∈ ring 3 := ⟨hq0, hq.trans_lt (by norm_num)⟩
    have h2 : |q.2.re| ≤ 2 := (Complex.abs_re_le_norm q.2).trans
      (le_of_sq_le_sq (by nlinarith [sq_nonneg (Real.log ‖q.1‖)]) (by norm_num))
    rw [abs_le] at h2
    rcases h.left_eq (κ q).2 with h3 | ⟨x, t, ht, h3⟩
    · exact absurd (by rw [h3]; ring) (n1 q hq3).1
    · exact hJU ⟨⟨by linarith [e0 q hq3], by linarith [e0 q hq3]⟩, (x, t),
        ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, h3⟩
  obtain ⟨i2, i3⟩ := hn' r3 r1 r2 o1 o2 i1 i0
  have i4 : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ y, (t, y) ∈ (C.region : Set (ℝ × C)) := fun t ht y =>
    hC.symm ▸ ⟨⟨ht.1, ht.2.trans one_pos⟩, mem_univ _⟩
  refine ⟨i3.replaces hn s3 hUC fun t ht y => ⟨i4 t ht y, mul_ne_zero (hP1 _ ht.2) fun h0 => ?_⟩,
    i2.replaces hn s1 hUC fun t ht y => ⟨i4 t ht y, mul_ne_zero (hP1 _ ht.2) fun h0 => ?_⟩⟩
  · have h1 := (abs_le.1 (abs_le_of_passHole_eq_zero hη (left_mem_Icc.2 zero_le_one)
      (h.left.norm_eq_one _) (h.right.norm_eq_one _) h0)).1
    linarith [ht.2]
  · linarith [ht.2, h.eq_zero_of_joinHole (left_mem_Icc.2 zero_le_one) h0]

end FurtherProofs.PropertyP
