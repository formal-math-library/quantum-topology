/-
The two legs of a core crossing in the shell of the tube.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Shear
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Shell
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Speed
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Strands
import Canon.Lemmas.Skein.Fibred.Cores

/-!
# The legs of a core crossing

Let the framed links `K₁`, `K₂` form a core crossing of a tube.  The shear of the tube carries `K₁`
to `K₂`, and `K₁` runs through the shell of the tube, a thickened torus, in two vertical strands.

## Main results

* `FurtherProofs.SkeinFloer.image_shear`: the shear carries one side of a core crossing to the
  other.
* `FurtherProofs.SkeinFloer.isStrandPair_legs`: the two strands.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {t w e a : ℝ} {S₁ S₂ : Set M}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A map which is the identity off a thin square tube and shifts the points near the core by
`-2 * a * hill (y / e)` carries one side of a core crossing to the other. -/
theorem image_shear {Φ : M → M} (he : 0 < e) (ha : 0 < a)
    (hid : ∀ x ∉ π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| < e ∧ |p 2| < e}, Φ x = x)
    (hΦ : ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ 2 * a →
      Φ (π p) = π !₂[p 0, p 1 - 2 * a * hill (p 2 / e), p 2])
    (hout : S₁ \ squareTube π (3 * e) = S₂ \ squareTube π (3 * e))
    (h₁ : S₁ ∩ squareTube π (3 * e) = π '' dentStrip t w e a)
    (h₂ : S₂ ∩ squareTube π (3 * e) = π '' dentStrip t w e (-a)) : Φ '' S₁ = S₂ := by
  have hin : π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| < e ∧ |p 2| < e} ⊆ squareTube π (3 * e) :=
    image_mono fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h3 : Φ '' (S₁ \ squareTube π (3 * e)) = S₂ \ squareTube π (3 * e) := by
    rw [← hout]
    have : EqOn Φ id (S₁ \ squareTube π (3 * e)) := fun x hx => hid x fun h => hx.2 (hin h)
    rw [this.image_eq, image_id]
  have hstrip : ∀ p ∈ dentStrip t w e a,
      Φ (π p) = π !₂[p 0, -a * hill (p 2 / e), p 2] := fun p hp => by
    rw [hΦ p]
    · congr 2
      rw [hp.2.1]
      ring_nf
    · rw [hp.2.1, abs_of_nonneg (mul_nonneg ha.le (hill_nonneg _))]
      nlinarith [hill_le_one (p 2 / e), hill_nonneg (p 2 / e)]
  have h4 : Φ '' (S₁ ∩ squareTube π (3 * e)) = S₂ ∩ squareTube π (3 * e) := by
    rw [h₁, h₂]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hstrip p hp]
      exact ⟨_, ⟨by simpa using hp.1, by simp, by simpa using hp.2.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨!₂[p 0, a * hill (p 2 / e), p 2], ⟨by simpa using hp.1, by simp,
        by simpa using hp.2.2⟩, rfl⟩, ?_⟩
      rw [hstrip _ ⟨by simpa using hp.1, by simp, by simpa using hp.2.2⟩]
      congr 1
      ext j
      fin_cases j
      · simp
      · simp [hp.2.1]
      · simp
  rw [← sdiff_union_inter S₁ (squareTube π (3 * e)), image_union, h3, h4, sdiff_union_inter]

/-- **The legs of a core crossing.**  A framed link of an open set `Y` which runs through the tube
in one strip runs through the shell of the tube in two vertical strands. -/
theorem isStrandPair_legs [IsManifold I ∞ M] {Y : Opens M}
    (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice) (he : 0 < e) (ha : |a| ≤ e)
    (hw : 0 < w) {r : ℝ → ℝ} {α β : ℝ} (hβ : β ≠ 0)
    (hr : ∀ z, r z ∈ Ioo (3 / 2 * e) (3 * e)) (hra : ∀ z ∈ Icc (-1 : ℝ) 1, r z = α + β * z)
    (hY : ∀ p, π (shellMap t r p) ∈ Y) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {i : Fin n} {τ κ : ℝ} (hκ : κ ≠ 0)
    (hwin : ∀ y ∈ Icc (-(3 * e)) (3 * e), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (τ + κ * y, s) = π !₂[t + w * s, a * hill (y / e), y])
    (hin : bandSet b ∩ squareTube π (3 * e) = π '' dentStrip t w e a)
    {b' : Fin n → ℝ × ℝ → Y} (hb' : IsBandFamily I b')
    (hbb' : ∀ j s, (b' j (s, 0) : M) = b j (s, 0)) :
    IsStrandPair I (fun p => (⟨π (shellMap t r p), hY p⟩ : Y)) {x | ∃ j s, b' j (s, 0) = x}
      (fun j s => b' j (s, 0)) i i (τ - κ * α) (-(κ * β)) (τ + κ * α) (κ * β)
      (fun _ => (0, 0)) (fun _ => (1 / 2, 1 / 2)) := by
  have hhill : ∀ z, hill (r z / e) = 0 := fun z => by
    refine hill_of_one_le (le_abs.2 (Or.inl ?_))
    rw [le_div_iff₀ he]
    linarith [(hr z).1]
  have hleg : ∀ z, ∀ y, |y| = r z → b i (τ + κ * y, 0) = π !₂[t, 0, y] := fun z y hy => by
    have h1 : y ∈ Icc (-(3 * e)) (3 * e) := abs_le.1 (by rw [hy]; exact (hr z).2.le)
    have h2 : hill (y / e) = 0 := by
      rcases abs_choice y with h | h <;> rw [h] at hy
      · rw [hy, hhill]
      · rw [← neg_neg y, hy, neg_div, hill_neg, hhill]
    rw [hwin y h1 0 (by simp), h2]
    simp
  refine ⟨Fibred.isCoreSystem_of_isBandFamily hb', neg_ne_zero.2 (mul_ne_zero hκ hβ),
    mul_ne_zero hκ hβ, fun z hz => Subtype.ext ?_, fun z hz => Subtype.ext ?_, fun z _ => ?_,
    fun j s x z hz hx => ?_, fun y _ => Iff.rfl⟩
  · have h1 : τ - κ * α + -(κ * β) * z = τ + κ * (-(r z)) := by
      rw [hra z hz]
      ring
    have h2 : |-(r z)| = r z := by
      rw [abs_neg, abs_of_pos (by linarith [(hr z).1])]
    simp only [hbb']
    rw [h1, hleg z _ h2]
    simp [shellMap, aloft]
  · have h1 : τ + κ * α + κ * β * z = τ + κ * r z := by
      rw [hra z hz]
      ring
    have h2 : |r z| = r z := abs_of_pos (by linarith [(hr z).1])
    simp only [hbb']
    rw [h1, hleg z _ h2]
    have h3 : 2 * Real.pi * 2⁻¹ = Real.pi := by ring
    simp [shellMap, aloft, h3]
  · rintro ⟨k, l, hk⟩
    have h1 := congrArg Prod.fst hk
    simp only [Prod.fst_add] at h1
    have h2 : (2 * k + 1 : ℤ) = 0 := by
      have : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
        push_cast
        linarith
      exact_mod_cast this
    omega
  · -- a point of the link in the shell lies on the strip
    have hx' : b j (s, 0) = π (shellMap t r (aloft x z)) := by
      rw [← hbb' j s]
      exact congrArg Subtype.val hx
    set q := shellMap t r (aloft x z) with hq
    have hqr : q 1 ^ 2 + q 2 ^ 2 = r z ^ 2 := by
      simp only [hq, shellMap, aloft]
      simp
      linear_combination r z ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * x.2)
    have hr0 : 0 < r z := by linarith [(hr z).1]
    have hq1 : |q 1| ≤ 3 * e := by
      refine (abs_le_of_sq_le_sq' ?_ hr0.le |> abs_le.2).trans (hr z).2.le
      nlinarith [sq_nonneg (q 2)]
    have hq2 : |q 2| ≤ 3 * e := by
      refine (abs_le_of_sq_le_sq' ?_ hr0.le |> abs_le.2).trans (hr z).2.le
      nlinarith [sq_nonneg (q 1)]
    have hmem : b j (s, 0) ∈ bandSet b ∩ squareTube π (3 * e) :=
      ⟨⟨j, s, 0, by simp, rfl⟩, hx' ▸ ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩
    rw [hin] at hmem
    obtain ⟨p, ⟨hp0, hp1, hp2⟩, hpx⟩ := hmem
    have hs : (p 0 - t) / w ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact hp0
    have hp : b i (τ + κ * p 2, (p 0 - t) / w) = π p := by
      rw [hwin _ (abs_le.1 hp2) _ hs, ← hp1]
      congr 1
      ext k
      fin_cases k
      · simp
        field_simp
        ring
      · simp
      · simp
    obtain ⟨rfl, -, k, hk⟩ := hb.2.2.2.1 i j _ _ s 0 (abs_le.2 hs) (by simp) (hp.trans hpx)
    -- the distance to the core gives the height
    have hpq : p - q ∈ tubeLattice := (hfib _ _).1 (hpx.trans hx')
    obtain ⟨-, -, h1, h2⟩ := KCF.mem_axisLattice_iff.1 hpq
    rw [PiLp.sub_apply, sub_eq_zero] at h1 h2
    rw [← h1, ← h2] at hqr
    have hpe : e ≤ |p 2| := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 : p 2 ^ 2 < e ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 hlt).1]) (abs_lt.1 hlt).2
      have h4 : p 1 ^ 2 ≤ e ^ 2 := by
        rw [hp1, mul_pow]
        have h5 : a ^ 2 ≤ e ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos he])
        have h6 : hill (p 2 / e) ^ 2 ≤ 1 := pow_le_one₀ (hill_nonneg _) (hill_le_one _)
        nlinarith [sq_nonneg a, sq_nonneg (hill (p 2 / e))]
      have h7 : (3 / 2 * e) ^ 2 < r z ^ 2 := pow_lt_pow_left₀ (hr z).1 (by positivity) two_ne_zero
      nlinarith
    have h3 : p 1 = 0 := by
      rw [hp1, hill_of_one_le, mul_zero]
      rwa [abs_div, abs_of_pos he, one_le_div he]
    rw [h3, zero_pow two_ne_zero, zero_add] at hqr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hqr with h4 | h4
    · refine Or.inr ⟨rfl, k, ?_⟩
      rw [hk, h4, hra z hz]
      ring
    · refine Or.inl ⟨rfl, k, ?_⟩
      rw [hk, h4, hra z hz]
      ring

end FurtherProofs.SkeinFloer
