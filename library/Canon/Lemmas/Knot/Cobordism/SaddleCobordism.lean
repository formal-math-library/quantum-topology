/-
The saddle: a link cobordism from an ellipse to two ovals.
-/
import Canon.Lemmas.Knot.Cobordism.Oval
import Canon.Lemmas.Knot.Cobordism.SaddleSurface

/-!
# The saddle

The saddle surface `x₂ = 0`, `x₀² = γ x₁ t` is a link cobordism from the ellipse
`16 x₀² + x₁² = 4` to the two ovals `x₀² = (|x₁| - 1 / 4) (2 - |x₁|) ν |x₁|`: up to the time
`1 / 4` its level is the ellipse, from the time `5 / 8` on its level is the pair of ovals, and
at the time `1 / 2` the two arcs of the level that cross the square `[-1, 1]²` meet at the
origin and are replaced by two arcs that do not cross it.

## Main definitions

* `Knot.saddleBottom`: the ellipse, a knot.
* `Knot.saddleTop`: the two ovals, a link with two components.
* `Knot.saddleCobordism`: the saddle, a link cobordism from `Knot.saddleBottom` to
  `Knot.saddleTop`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-! ### Bounds and symmetry of the profile -/

theorem saddleBump_neg (q : ℝ) : saddleBump (-q) = saddleBump q := by
  rw [saddleBump, saddleBump, neg_sq]

theorem saddleProfile_neg (q t : ℝ) : saddleProfile (-q) t = saddleProfile q t := by
  rw [saddleProfile, saddleProfile, saddleBump_neg, neg_sq]

theorem saddleProfileQ_neg (q t : ℝ) : saddleProfileQ (-q) t = -saddleProfileQ q t := by
  have h : (fun q' : ℝ => saddleProfile q' t) = fun q' : ℝ => saddleProfile (-q') t :=
    funext fun q' => (saddleProfile_neg q' t).symm
  have h2 : deriv (fun q' : ℝ => saddleProfile (-q') t) q =
      -deriv (fun q' : ℝ => saddleProfile q' t) (-q) :=
    deriv_comp_neg (fun q' : ℝ => saddleProfile q' t) q
  have h3 : saddleProfileQ q t = -saddleProfileQ (-q) t := by
    rw [saddleProfileQ, saddleProfileQ]
    conv_lhs => rw [h]
    exact h2
  rw [h3, neg_neg]

/-- The profile is negative outside the segment `[-2, 2]`. -/
theorem saddleProfile_neg_of_lt {q : ℝ} (hq : 4 < q ^ 2) (t : ℝ) : saddleProfile q t < 0 := by
  have h := saddleProfile_factor_pos (q := q) (by linarith) t
  rw [saddleProfile]
  exact mul_neg_of_neg_of_pos (by linarith) h

/-- The profile is at most `1 / 4` on the segment `[-2, 2]`. -/
theorem saddleProfile_le {q : ℝ} (hq : q ^ 2 ≤ 4) (t : ℝ) : saddleProfile q t ≤ 1 / 4 := by
  have hs0 := saddleTime_nonneg t
  have hb0 := saddleBump_nonneg q
  have hsb0 : 0 ≤ saddleTime t * saddleBump q := mul_nonneg hs0 hb0
  have hf : 0 ≤ 16 / 15 * saddleTime t * saddleBump q * (1 - q ^ 2) := by
    rcases le_or_gt (q ^ 2) 1 with h1 | h1
    · have : 0 ≤ saddleTime t * saddleBump q * (1 - q ^ 2) := mul_nonneg hsb0 (by linarith)
      linarith
    · rw [saddleBump_of_le_sq (by linarith)]
      simp
  rw [saddleProfile]
  nlinarith [sq_nonneg q]

/-! ### The factor of the ovals -/

/-- The factor `ν` of the two ovals: from the time `5 / 8` on the profile is
`(q - 1 / 4) (2 - q) ν q`. -/
def saddleNu (q : ℝ) : ℝ :=
  (2 + q) / 16 * (16 / 15 * (q + 1 / 4) * saddleBump q + (1 - saddleBump q) / (q - 1 / 4))

theorem contDiff_saddleNu : ContDiff ℝ ∞ saddleNu := by
  have hE : ContDiff ℝ ∞ fun q : ℝ => (1 - saddleBump q) / (q - 1 / 4) := by
    rw [contDiff_iff_contDiffAt]
    intro q₀
    by_cases h : q₀ ^ 2 < 1 / 4
    · have hev : (fun q : ℝ => (1 - saddleBump q) / (q - 1 / 4)) =ᶠ[𝓝 q₀] fun _ => (0 : ℝ) := by
        have ho : IsOpen {q : ℝ | q ^ 2 < 1 / 4} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds h] with q hq
        rw [saddleBump_of_sq_le (le_of_lt hq)]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : q₀ - 1 / 4 ≠ 0 := by
        intro h0
        apply h
        have : q₀ = 1 / 4 := by linarith
        rw [this]
        norm_num
      exact (contDiffAt_const.sub contDiff_saddleBump.contDiffAt).div
        (contDiffAt_id.sub contDiffAt_const) hne
  unfold saddleNu
  have hb := contDiff_saddleBump
  fun_prop

theorem saddleNu_pos {q : ℝ} (hq : 0 ≤ q) : 0 < saddleNu q := by
  have hb0 := saddleBump_nonneg q
  have hb1 := saddleBump_le_one q
  rw [saddleNu]
  refine mul_pos (by linarith) ?_
  rcases le_or_gt (q ^ 2) (1 / 4) with h | h
  · rw [saddleBump_of_sq_le h]
    simp only [sub_self, zero_div, add_zero, mul_one]
    linarith
  · have hq2 : 1 / 2 < q := by nlinarith
    have hB : 0 < q - 1 / 4 := by linarith
    rcases le_or_gt (saddleBump q) (1 / 2) with hk | hk
    · have h1 : 0 ≤ 16 / 15 * (q + 1 / 4) * saddleBump q :=
        mul_nonneg (by linarith) hb0
      have h2 : 0 < (1 - saddleBump q) / (q - 1 / 4) := div_pos (by linarith) hB
      linarith
    · have h1 : 0 < 16 / 15 * (q + 1 / 4) * saddleBump q :=
        mul_pos (by linarith) (by linarith)
      have h2 : 0 ≤ (1 - saddleBump q) / (q - 1 / 4) := div_nonneg (by linarith) hB.le
      linarith

/-- From the time `5 / 8` on the profile is `(q - 1 / 4) (2 - q) ν q`. -/
theorem saddleProfile_eq_mul_saddleNu (q : ℝ) {t : ℝ} (ht : 5 / 8 ≤ t) :
    saddleProfile q t = (q - 1 / 4) * (2 - q) * saddleNu q := by
  rw [saddleProfile_of_ge q ht, saddleNu]
  by_cases h : q = 1 / 4
  · subst h
    rw [saddleBump_of_sq_le (by norm_num)]
    norm_num
  · have hne : q - 1 / 4 ≠ 0 := sub_ne_zero.2 h
    have hd : (1 - saddleBump q) / (q - 1 / 4) * (q - 1 / 4) = 1 - saddleBump q :=
      div_mul_cancel₀ _ hne
    linear_combination (-(2 - q) * (2 + q) / 16) * hd

/-- Up to the time `1 / 4` the profile is `(q + 2) (2 - q) / 16`. -/
theorem saddleProfile_eq_mul_const (q : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) :
    saddleProfile q t = (q - -2) * (2 - q) * (1 / 16) := by
  rw [saddleProfile_of_le q ht]
  ring

/-! ### The two ends of the saddle -/

/-- The ellipse `16 x₀² + x₁² = 4` of the plane `x₂ = 0`. -/
def saddleBottomCurve : ℝ → EuclideanSpace ℝ (Fin 3) := ovalCurve (-2) 2 (fun _ => 1 / 16) 1

/-- The ellipse `16 x₀² + x₁² = 4` of the plane `x₂ = 0`, as a knot. -/
def saddleBottom : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => saddleBottomCurve)
    (fun _ => contDiff_ovalCurve (by norm_num) contDiff_const (fun _ _ => by norm_num) 1)
    (fun _ => periodic_ovalCurve _ _ _ _)
    (fun _ => deriv_ovalCurve_ne_zero (by norm_num) contDiff_const (fun _ _ => by norm_num)
      one_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      ovalCurve_injective (by norm_num) (fun _ _ => by norm_num) one_ne_zero h⟩)

/-- The sign of a component of the pair of ovals: `1` for the oval with `x₁ > 0` and `-1` for
the oval with `x₁ < 0`. -/
def saddleSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem saddleSign_ne_zero (i : Fin 2) : saddleSign i ≠ 0 := by
  unfold saddleSign
  split_ifs <;> norm_num

theorem saddleSign_sq (i : Fin 2) : saddleSign i ^ 2 = 1 := by
  unfold saddleSign
  split_ifs <;> norm_num

theorem saddleNu_pos_of_mem {q : ℝ} (hq : q ∈ Set.Icc (1 / 4 : ℝ) 2) : 0 < saddleNu q :=
  saddleNu_pos (by linarith [hq.1])

/-- The two ovals `x₀² = (|x₁| - 1 / 4) (2 - |x₁|) ν |x₁|` of the plane `x₂ = 0`. -/
def saddleTopCurve (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  ovalCurve (1 / 4) 2 saddleNu (saddleSign i)

theorem saddleTopCurve_injective {i j : Fin 2} {s t : ℝ}
    (h : saddleTopCurve i s = saddleTopCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hab : (1 / 4 : ℝ) < 2 := by norm_num
  have hij : i = j := by
    by_contra hne
    have h1 : saddleSign i * ovalQ (1 / 4) 2 s = saddleSign j * ovalQ (1 / 4) 2 t := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simpa [saddleTopCurve, ovalCurve] using this
    have hs := (ovalQ_mem hab s).1
    have ht := (ovalQ_mem hab t).1
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · simp only [saddleSign] at h1
      norm_num at h1
      linarith
    · simp only [saddleSign] at h1
      norm_num at h1
      linarith
    · exact hne rfl
  subst hij
  exact ⟨rfl, ovalCurve_injective hab (fun _ hq => saddleNu_pos_of_mem hq)
    (saddleSign_ne_zero i) h⟩

/-- The two ovals, as a link with two components. -/
def saddleTop : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff saddleTopCurve
    (fun i => contDiff_ovalCurve (by norm_num) contDiff_saddleNu
      (fun _ hq => saddleNu_pos_of_mem hq) (saddleSign i))
    (fun _ => periodic_ovalCurve _ _ _ _)
    (fun i => deriv_ovalCurve_ne_zero (by norm_num) contDiff_saddleNu
      (fun _ hq => saddleNu_pos_of_mem hq) (saddleSign_ne_zero i))
    (fun _ _ _ _ h => saddleTopCurve_injective h)

theorem saddleBottom_apply (i : Fin 1) (θ : ℝ) : saddleBottom i θ = saddleBottomCurve θ := rfl

theorem saddleTop_apply (i : Fin 2) (θ : ℝ) : saddleTop i θ = saddleTopCurve i θ := rfl

theorem saddleSign_eq (i : Fin 2) : saddleSign i = 1 ∨ saddleSign i = -1 := by
  unfold saddleSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The ellipse: the points of the plane `x₂ = 0` with `16 x₀² + x₁² = 4`. -/
theorem mem_carrier_saddleBottom_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ saddleBottom.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = (4 - x 1 ^ 2) / 16 := by
  have h : x ∈ saddleBottom.carrier ↔ ∃ θ, ovalCurve (-2) 2 (fun _ => 1 / 16) 1 θ = x := by
    constructor
    · intro hx
      obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 hx
      exact ⟨θ, hθ⟩
    · rintro ⟨θ, hθ⟩
      exact Set.mem_iUnion.2 ⟨0, θ, hθ⟩
  rw [h, exists_ovalCurve_eq_iff (by norm_num) (fun _ _ => by norm_num) (by norm_num)]
  simp only [one_mul]
  constructor
  · rintro ⟨h2, -, h0⟩
    exact ⟨h2, by rw [h0]; ring⟩
  · rintro ⟨h2, h0⟩
    have h4 : x 1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg (x 0)]
    exact ⟨h2, ⟨by nlinarith, by nlinarith⟩, by rw [h0]; ring⟩

/-- The two ovals: from the time `5 / 8` on, the level of the saddle. -/
theorem mem_carrier_saddleTop_iff (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 5 / 8 ≤ t) :
    x ∈ saddleTop.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t := by
  have h : x ∈ saddleTop.carrier ↔
      ∃ i θ, ovalCurve (1 / 4) 2 saddleNu (saddleSign i) θ = x := by
    constructor
    · intro hx
      obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 hx
      exact ⟨i, θ, hθ⟩
    · rintro ⟨i, θ, hθ⟩
      exact Set.mem_iUnion.2 ⟨i, θ, hθ⟩
  have hprof : ∀ i : Fin 2, saddleProfile (x 1) t =
      (saddleSign i * x 1 - 1 / 4) * (2 - saddleSign i * x 1) *
        saddleNu (saddleSign i * x 1) := by
    intro i
    rw [← saddleProfile_eq_mul_saddleNu _ ht]
    rcases saddleSign_eq i with h1 | h1
    · rw [h1, one_mul]
    · rw [h1, neg_one_mul, saddleProfile_neg]
  have hoval : ∀ i : Fin 2, (∃ θ, ovalCurve (1 / 4) 2 saddleNu (saddleSign i) θ = x) ↔
      x 2 = 0 ∧ saddleSign i * x 1 ∈ Set.Icc (1 / 4 : ℝ) 2 ∧
        x 0 ^ 2 = (saddleSign i * x 1 - 1 / 4) * (2 - saddleSign i * x 1) *
          saddleNu (saddleSign i * x 1) := fun i =>
    exists_ovalCurve_eq_iff (by norm_num) (fun _ hq => saddleNu_pos_of_mem hq) (saddleSign_sq i) x
  rw [h]
  constructor
  · rintro ⟨i, hθ⟩
    obtain ⟨h2, -, h0⟩ := (hoval i).1 hθ
    exact ⟨h2, by rw [h0, hprof i]⟩
  · rintro ⟨h2, h0⟩
    have hnn : 0 ≤ saddleProfile (x 1) t := by
      rw [← h0]
      positivity
    have h4 : x 1 ^ 2 ≤ 4 := by
      by_contra hcon
      exact absurd (saddleProfile_neg_of_lt (not_le.1 hcon) t) (not_lt.2 hnn)
    have h16 : 1 / 16 ≤ x 1 ^ 2 := by
      by_contra hcon
      have hlt : x 1 ^ 2 < 1 / 16 := not_le.1 hcon
      have hneg : saddleProfile (x 1) t < 0 := by
        rw [saddleProfile_of_ge _ ht, saddleBump_of_sq_le (by linarith)]
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    rcases le_or_gt 0 (x 1) with hpos | hneg
    · refine ⟨0, (hoval 0).2 ⟨h2, ?_, by rw [h0, hprof 0]⟩⟩
      have h1 : saddleSign 0 = 1 := if_pos rfl
      rw [h1, one_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · refine ⟨1, (hoval 1).2 ⟨h2, ?_, by rw [h0, hprof 1]⟩⟩
      have h1 : saddleSign 1 = -1 := if_neg (by decide)
      rw [h1, neg_one_mul]
      exact ⟨by nlinarith, by nlinarith⟩

/-! ### The orientation at the two ends -/

/-- The positive function by which the field tangent to the level curves of the saddle is
multiplied: at the two ends the product is the velocity of the ellipse and of the two ovals. -/
def saddleScale (x : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  if x.2 < 1 / 2 then (2 * Real.sqrt (1 / 16))⁻¹ else (2 * Real.sqrt (saddleNu |x.1 1|))⁻¹

theorem saddleScale_pos (x : EuclideanSpace ℝ (Fin 3) × ℝ) : 0 < saddleScale x := by
  unfold saddleScale
  split_ifs
  · exact inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (by norm_num)))
  · exact inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (saddleNu_pos (abs_nonneg _))))

section Ends

variable {a b : ℝ} {ν : ℝ → ℝ} (hab : a < b) (hν : ContDiff ℝ ∞ ν)
  (hpos : ∀ q ∈ Set.Icc a b, 0 < ν q)

include hab hν hpos in
/-- At a time at which the profile is `(q - a) (b - q) ν q`, the field tangent to the level
curves of the saddle is, along the oval, a positive multiple of the velocity of the oval. -/
theorem saddleField_ovalCurve {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ}
    (hg : ∀ q, saddleProfile q t = (q - a) * (b - q) * ν q) (θ : ℝ) :
    saddleField (ovalCurve a b ν ε θ, t) =
      (2 * ovalN a b ν θ) • deriv (ovalCurve a b ν ε) θ := by
  rw [(hasDerivAt_ovalCurve hab hν hpos ε θ).deriv, saddleField]
  have h1 : ovalCurve a b ν ε θ 1 = ε * ovalQ a b θ := by simp [ovalCurve]
  have h0 : ovalCurve a b ν ε θ 0 = ε * ovalP a b ν θ := by simp [ovalCurve]
  have hQ : saddleProfileQ (ε * ovalQ a b θ) t = ε * (2 * ovalN a b ν θ * ovalP' a b ν θ) := by
    rw [← deriv_eq_two_mul_ovalN_mul hab hν hpos hg θ]
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul]
      rfl
    · rw [neg_one_mul, neg_one_mul, saddleProfileQ_neg]
      rfl
  show !₂[saddleProfileQ (ovalCurve a b ν ε θ 1) t, 2 * ovalCurve a b ν ε θ 0, 0] = _
  rw [h1, h0, hQ]
  ext i
  fin_cases i
  · simp
    ring
  · simp [ovalP]
    ring
  · simp

include hab hν hpos in
/-- At a time away from `1 / 2` at which the profile is `(q - a) (b - q) ν q`, the pair of forms
of the saddle is, along the oval, the pair of the collar over the oval. -/
theorem saddleCoframe_ovalCurve {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ}
    (hg : ∀ q, saddleProfile q t = (q - a) * (b - q) * ν q) (ht : 1 / 16 ≤ |t - 1 / 2|) (θ : ℝ)
    (hN : saddleScale (ovalCurve a b ν ε θ, t) = (2 * ovalN a b ν θ)⁻¹) :
    saddleCoframe saddleScale (ovalCurve a b ν ε θ, t) =
      collarCoframe (deriv (ovalCurve a b ν ε) θ) := by
  have hnot : (ovalCurve a b ν ε θ, t) ∉ saddleNbhd := fun h => absurd h.2.2 (not_lt.2 ht)
  have hN0 : 2 * ovalN a b ν θ ≠ 0 := (mul_pos two_pos (ovalN_pos hab hpos θ)).ne'
  rw [saddleCoframe, if_neg hnot, saddleField_ovalCurve hab hν hpos hε hg θ, hN, smul_smul,
    inv_mul_cancel₀ hN0, one_smul]

end Ends

/-- Before the time `1 / 4` the pair of forms of the saddle is, along the ellipse, the pair of
the collar over the ellipse. -/
theorem saddleCoframe_saddleBottom {t : ℝ} (ht : t < 1 / 4) (i : Fin 1) (θ : ℝ) :
    saddleCoframe saddleScale (saddleBottom i θ, t) = collarCoframe (deriv (saddleBottom i) θ) := by
  have habs : 1 / 16 ≤ |t - 1 / 2| := by
    rw [abs_of_neg (by linarith)]
    linarith
  refine saddleCoframe_ovalCurve (a := -2) (b := 2) (ν := fun _ => 1 / 16) (by norm_num)
    contDiff_const (fun _ _ => by norm_num) (Or.inl rfl)
    (fun q => saddleProfile_eq_mul_const q ht.le) habs θ ?_
  rw [saddleScale, if_pos (show t < 1 / 2 by linarith)]
  rfl

/-- After the time `5 / 8` the pair of forms of the saddle is, along each of the two ovals, the
pair of the collar over the oval. -/
theorem saddleCoframe_saddleTop {t : ℝ} (ht : 5 / 8 < t) (i : Fin 2) (θ : ℝ) :
    saddleCoframe saddleScale (saddleTop i θ, t) = collarCoframe (deriv (saddleTop i) θ) := by
  have habs : 1 / 16 ≤ |t - 1 / 2| := by
    rw [abs_of_pos (by linarith)]
    linarith
  refine saddleCoframe_ovalCurve (a := 1 / 4) (b := 2) (ν := saddleNu) (by norm_num)
    contDiff_saddleNu (fun _ hq => saddleNu_pos_of_mem hq) (saddleSign_eq i)
    (fun q => saddleProfile_eq_mul_saddleNu q ht.le) habs θ ?_
  have hQ := (ovalQ_mem (a := 1 / 4) (b := 2) (by norm_num) θ).1
  have h1 : ovalCurve (1 / 4) 2 saddleNu (saddleSign i) θ 1 =
      saddleSign i * ovalQ (1 / 4) 2 θ := by simp [ovalCurve]
  have habsQ : |saddleSign i * ovalQ (1 / 4) 2 θ| = ovalQ (1 / 4) 2 θ := by
    rw [abs_mul, abs_of_pos (show 0 < ovalQ (1 / 4) 2 θ by linarith)]
    rcases saddleSign_eq i with h | h <;> rw [h] <;> norm_num
  rw [saddleScale, if_neg (show ¬ t < 1 / 2 by linarith)]
  show (2 * Real.sqrt (saddleNu |ovalCurve (1 / 4) 2 saddleNu (saddleSign i) θ 1|))⁻¹ = _
  rw [h1, habsQ]
  rfl

/-! ### The cobordism -/

theorem isClosed_saddleCarrier : IsClosed saddleCarrier := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
  have hγ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => saddleProfile (p.1 1) p.2 :=
    contDiff_saddleProfile.continuous.comp (h1.prodMk continuous_snd)
  exact (isClosed_eq h2 continuous_const).inter (isClosed_eq (h0.pow 2) hγ)

/-- On the saddle `x₁² ≤ 4` and `x₀² ≤ 1 / 4`. -/
theorem sq_le_of_mem_saddleCarrier {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ saddleCarrier) :
    x.1 1 ^ 2 ≤ 4 ∧ x.1 0 ^ 2 ≤ 1 / 4 := by
  have hnn : 0 ≤ saddleProfile (x.1 1) x.2 := by
    rw [← hx.2]
    positivity
  have h4 : x.1 1 ^ 2 ≤ 4 := by
    by_contra hcon
    exact absurd (saddleProfile_neg_of_lt (not_le.1 hcon) x.2) (not_lt.2 hnn)
  exact ⟨h4, by rw [hx.2]; exact saddleProfile_le h4 x.2⟩

/-- The part of the saddle between the times `0` and `1` is compact. -/
theorem isCompact_saddleCarrier_inter :
    IsCompact (saddleCarrier ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_saddleCarrier.inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))) ?_
  rintro p ⟨hp, h0, h1⟩
  refine ⟨?_, h0, h1⟩
  rw [mem_closedBall_zero_iff]
  have hn : ‖p.1‖ ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  obtain ⟨h4, h14⟩ := sq_le_of_mem_saddleCarrier hp
  rw [hp.1] at hn
  by_contra hcon
  nlinarith [norm_nonneg p.1, not_le.1 hcon]

/-- The saddle, a link cobordism from the ellipse to the two ovals: the surface `x₂ = 0`,
`x₀² = γ x₁ t`, whose level is the ellipse up to the time `1 / 4` and the pair of ovals from the
time `5 / 8` on. -/
def saddleCobordism : LinkCobordism saddleBottom saddleTop where
  carrier := saddleCarrier
  coframe := saddleCoframe saddleScale
  exists_chart' := fun _ hp => exists_isPositiveChart_saddleCarrier saddleScale saddleScale_pos hp
  isCompact' := isCompact_saddleCarrier_inter
  bottom' := ⟨1 / 4, by norm_num, fun t ht =>
    ⟨fun x => by
      rw [mem_carrier_saddleBottom_iff]
      show (x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t) ↔ _
      rw [saddleProfile_of_le _ ht.le], fun i s => saddleCoframe_saddleBottom ht i s⟩⟩
  top' := ⟨3 / 8, by norm_num, fun t ht =>
    ⟨fun x => by
      rw [mem_carrier_saddleTop_iff x (show 5 / 8 ≤ t by linarith)]
      rfl, fun i s => saddleCoframe_saddleTop (by linarith) i s⟩⟩

theorem mem_carrier_saddleCobordism_iff (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ saddleCobordism.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t :=
  Iff.rfl

end Knot
