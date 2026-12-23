/-
The linear problem of a star is near those of its parts.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Scales
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ReplacedPoints

/-!
# Stars and their parts

In the weighted spaces of the half plane a star of linear problems is near its centre away from the
punctures, and about each puncture it is the piece there, at its scale.  So its frame has the bounds
of theirs.

## Main definition

* `KnotContact.EndProblem.bordered`: a problem with one end in the weighted spaces.

## Main results

* `KnotContact.DiscProblem.exists_isNear_centre`, `KnotContact.DiscProblem.IsStar.isNear_piece`: the
  parts.
* `KnotContact.DiscProblem.IsStar.isReplacement`: the marked points.
* `KnotContact.DiscProblem.IsStar.isTameFrame`: the frame.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane

/-- Where some of at most `N` marked points are replaced, the scales and the weights with the
exponent `δ` change at most by this factor. -/
def weightRatio (N : ℕ) (δ : ℝ) : ℝ :=
  2 * √N * (2 * √N) ^ δ

theorem one_le_weightRatio {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ) : 1 ≤ weightRatio N δ := by
  have h₁ : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have h₂ : 1 ≤ 2 * √(N : ℝ) := by linarith
  exact one_le_mul_of_one_le_of_one_le h₂ (Real.one_le_rpow h₂ hδ)

namespace IsReplacement

open KnotContact (upperHalf)
open KnotContact.Gluing (endWeight compare_endWeight)

variable {ι : Type*} [Fintype ι] {X : Finset ℂ} {x ρ : ι → ℝ} {Y : ι → Finset ℂ} {L δ : ℝ} {N : ℕ}
  {z : ℂ}

/-- Away from the replaced points the scales and weights are comparable. -/
theorem compare_outer (h : IsReplacement X x ρ Y L) (hX : X.Nonempty) (hN : X.card ≤ N)
    (hN' : (replacedPoints X x Y).card ≤ N) (hδ : 0 ≤ δ)
    (hz : ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖) (hzX : z ∉ X ∪ replacedPoints X x Y) :
    scale X z ≤ weightRatio N δ * scale (replacedPoints X x Y) z ∧
      scale (replacedPoints X x Y) z ≤ weightRatio N δ * scale X z ∧
      endWeight (replacedPoints X x Y) δ 0 z ≤ weightRatio N δ * endWeight X δ 0 z ∧
      endWeight X δ 0 z ≤ weightRatio N δ * endWeight (replacedPoints X x Y) δ 0 z := by
  rw [Finset.mem_union, not_or] at hzX
  obtain ⟨h₁, h₂⟩ := h.scale_le_outer hX hz hzX.1 hzX.2
  have hY := replacedPoints_nonempty (x := x) hX h.nonempty
  have hN₁ : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hX.card_pos.trans_le hN)
  have hN₂ {m : ℕ} (hm : m ≤ N) : 2 * √(m : ℝ) ≤ 2 * √N :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) zero_le_two
  rw [weightRatio, ← mul_one (_ ^ δ)]
  exact compare_endWeight hX hY hzX.1 hzX.2 hδ (by linarith) le_rfl
    (h₁.trans (mul_le_mul_of_nonneg_right (hN₂ hN') (scale_pos hY hzX.2).le))
    (h₂.trans (mul_le_mul_of_nonneg_right (hN₂ hN) (scale_pos hX hzX.1).le)) (one_mul _).ge
    (one_mul _).ge

/-- Near a replaced point the scales and weights are those of the points that replace it. -/
theorem compare_inner (h : IsReplacement X x ρ Y L) (hL : 0 ≤ L) {i : ι} (hN : (Y i).card ≤ N)
    (hN' : (replacedPoints X x Y).card ≤ N) (hδ : 0 ≤ δ) (hz : ‖z - x i‖ < Real.exp L * ρ i)
    (hzX : z ∉ Y i ∪ replacedPoints X x Y) :
    scale (Y i) z ≤ weightRatio N δ * scale (replacedPoints X x Y) z ∧
      scale (replacedPoints X x Y) z ≤ weightRatio N δ * scale (Y i) z ∧
      endWeight (replacedPoints X x Y) δ 0 z ≤ weightRatio N δ * endWeight (Y i) δ 0 z ∧
      endWeight (Y i) δ 0 z ≤ weightRatio N δ * endWeight (replacedPoints X x Y) δ 0 z := by
  rw [Finset.mem_union, not_or] at hzX
  obtain ⟨h₁, h₂⟩ := h.scale_le_inner hL hz hzX.1 hzX.2
  have hY := (h.nonempty i).imp fun _ ha => mem_replacedPoints (X := X) (x := x).2 (.inr ⟨i, ha⟩)
  have hN₁ : 1 ≤ √(N : ℝ) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (h.nonempty i).card_pos.trans_le hN)
  have hN₂ {m : ℕ} (hm : m ≤ N) : √(m : ℝ) ≤ 2 * √N := by
    linarith [Real.sqrt_le_sqrt (show (m : ℝ) ≤ N by exact_mod_cast hm)]
  rw [weightRatio, ← mul_one (_ ^ δ)]
  exact compare_endWeight (h.nonempty i) hY hzX.1 hzX.2 hδ (by linarith) le_rfl
    (h₁.trans (mul_le_mul_of_nonneg_right (hN₂ hN') (scale_pos hY hzX.2).le))
    (h₂.trans (mul_le_mul_of_nonneg_right (hN₂ hN) (scale_pos (h.nonempty i) hzX.1).le))
    (one_mul _).ge (one_mul _).ge

end IsReplacement

end ScaledHalfPlane

namespace KnotContact

open Gluing (endWeight placed_endWeight)
open ScaledHalfPlane (BorderedOperator IsReplacement mapsTo_affine replacedPoints scale)

/-- A problem with one end, with other added unknowns and equations, in the weighted spaces of the
half plane with the marked points `X`. -/
def EndProblem.bordered {U Q : Type*} (Z : EndProblem) (X : Finset ℂ) (δ : ℝ) (v : U → ℂ → Vec)
    (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)) : BorderedOperator 3 U Q :=
  ⟨X, endWeight X δ 0, fun s => (Z.frame s).range, Z.potential, v, f⟩

namespace DiscProblem

variable {P : DiscProblem} {X X' Y : Finset ℂ} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
  {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ} {Λ η η' L κ δ : ℝ} {R : EndProblem}
  {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
  {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations}

/-- Away from the punctures a star is near its centre. -/
theorem exists_isNear_centre (C : ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {P : DiscProblem} {X X' : Finset ℂ}
    {n m : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem}
    {y lam ρ : Fin P.arity → ℝ} {Λ η L κ δ : ℝ} {R : EndProblem}
    {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
    {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations}
    {f : Fin m → ℂ →₀ (Vec →L[ℝ] ℝ)} {U' Q' : Type} {v : U' → ℂ → Vec}
    {g : Q' → ℂ →₀ (Vec →L[ℝ] ℝ)}, P.IsStar X Q Z y lam ρ Λ η R eU eQ → P.IsMarkedBy X → 0 ≤ η →
    2 * Real.exp L ≤ Real.exp Λ → IsTameFrame X C P.frame → ContDiff ℝ ∞ R.frame →
    (∀ z ∉ X ∪ X', (∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖) →
      scale X z ≤ κ * scale X' z ∧ scale X' z ≤ κ * scale X z ∧
        endWeight X' δ 0 z ≤ κ * endWeight X δ 0 z ∧ endWeight X δ 0 z ≤ κ * endWeight X' δ 0 z) →
    (P.bordered X (endWeight X δ 0) f).IsNear (R.bordered X' δ v g)
      {z | ∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖} κ (c * η) := by
  obtain ⟨c, hc⟩ := exists_frameField C
  refine ⟨max 1 c, le_max_left _ _, fun {P X X' n m Q Z y lam ρ Λ η L κ δ R eU eQ f U' Q' v g}
    h hX hη hΛ hF hF' hκ => ?_⟩
  have hρ := h.radius_pos
  have hΛL (i : Fin P.arity) : 2 * (Real.exp (-Λ) * ρ i) ≤ Real.exp (-L) * ρ i := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hρ i).le
    rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos Λ),
      ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos L)]
    exact hΛ
  have hsub : {z : ℂ | ∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖} ⊆
      {z | ∀ i, Real.exp (-Λ) * ρ i < ‖z - P.puncture i‖} := fun z hz i => by
    linarith [hz i, hΛL i, mul_pos (Real.exp_pos (-Λ)) (hρ i)]
  have hO : IsOpen {z : ℂ | ∀ i, Real.exp (-Λ) * ρ i < ‖z - P.puncture i‖} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have hO' : ∀ z ∈ ({z : ℂ | ∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖} ∩ upperHalf) \ X,
      z.im ≤ scale X z / 2 → (z.re : ℂ) ∈ {z : ℂ | ∀ i, Real.exp (-Λ) * ρ i < ‖z - P.puncture i‖} :=
    fun z hz hzi i => by
      have h₁ : (P.puncture i : ℂ) ∈ X := (hX.2 _).2 ⟨i, rfl⟩
      have h₂ := ScaledHalfPlane.scale_le h₁ (ne_of_mem_of_not_mem h₁ hz.2).symm
      have h₃ : ‖z - (z.re : ℂ)‖ = z.im := by
        rw [sub_eq_of_eq_add' (Complex.re_add_im z).symm, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_of_nonneg hz.1.2]
      show _ < ‖(z.re : ℂ) - _‖
      linarith [norm_sub_le_norm_sub_add_norm_sub z (z.re : ℂ) (P.puncture i), hz.1.1 i, hΛL i]
  obtain ⟨G, hG, hGF, hGη⟩ := hc hX.1.1 hO hO' hη hF hF'.contDiffOn h.isClose
  refine ⟨fun z hz => hκ z hz.2 hz.1.1, G, hG, fun s hs => ?_, fun z hz => ?_⟩
  · exact (LinearMap.range_comp _ _).symm.trans (congrArg LinearMap.range
      (LinearMap.ext fun a => hGF s ⟨hsub hs.1, hs.2⟩ a))
  · have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 c) hη
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left 1 c) hη
    exact ⟨(hGη z hz).1.trans h₁, (hGη z hz).2.trans h₁,
      (h.isClose.potential z ⟨⟨hsub hz.1.1, hz.1.2⟩, hz.2⟩).trans (by linarith)⟩

/-- About a puncture a star is its piece there. -/
theorem IsStar.isNear_piece (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hη' : 0 ≤ η') (hL : L ≤ Λ)
    (i : Fin P.arity) {U U' W W' : Type*} {v : U → ℂ → Vec} {f : W → ℂ →₀ (Vec →L[ℝ] ℝ)}
    {v' : U' → ℂ → Vec} {f' : W' → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hκ : ∀ z ∉ (Y.image fun a : ℂ => lam i * a + y i) ∪ X',
      ‖z - P.puncture i‖ < Real.exp L * ρ i →
      scale (Y.image fun a : ℂ => lam i * a + y i) z ≤ κ * scale X' z ∧
        scale X' z ≤ κ * scale (Y.image fun a : ℂ => lam i * a + y i) z ∧
        endWeight X' δ 0 z ≤ κ * endWeight (Y.image fun a : ℂ => lam i * a + y i) δ 0 z ∧
        endWeight (Y.image fun a : ℂ => lam i * a + y i) δ 0 z ≤ κ * endWeight X' δ 0 z) :
    (((Z i).bordered Y δ v f).placed (y i) (lam i) (lam i ^ δ)).IsNear (R.bordered X' δ v' f')
      {z | ‖z - P.puncture i‖ < Real.exp L * ρ i} κ η' := by
  have hw : (((Z i).bordered Y δ v f).placed (y i) (lam i) (lam i ^ δ)).weight =
      endWeight (Y.image fun a : ℂ => lam i * a + y i) δ 0 :=
    funext fun z => placed_endWeight Y δ (h.lam_pos i) (y i) z
  have hρ : Real.exp L * ρ i ≤ Real.exp Λ * ρ i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hL) (h.radius_pos i).le
  refine BorderedOperator.isNear_of_eq hη' (fun z hz => ?_) (fun s hs => ?_) fun z hz => ?_
  · rw [hw]
    exact hκ z hz.2 hz.1.1
  · have h₁ : ‖(s : ℂ) - P.puncture i‖ < Real.exp L * ρ i := hs.1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
    exact congrArg (fun F : (Fin 3 → ℝ) →L[ℝ] Vec => F.range) (h.frame_eq i s (h₁.le.trans hρ))
  · refine (h.potential_eq i z hz.1.2 (hz.1.1.le.trans hρ)).trans
      (ContinuousLinearMap.ext fun v => (Complex.coe_smul (lam i)⁻¹ _).symm.trans ?_)
    rw [Complex.ofReal_inv]
    rfl

/-- In a star the points of the pieces are much nearer to the punctures than the necks. -/
theorem IsStar.two_mul_norm_le (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) {A : ℝ}
    (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ) {i : Fin P.arity} {a : ℂ} (ha : ‖a‖ ≤ A) :
    2 * ‖(lam i * a + y i - P.puncture i : ℂ)‖ ≤ Real.exp (-L) * ρ i := by
  have h₁ : ‖(lam i * a + y i - P.puncture i : ℂ)‖ ≤ lam i * ‖a‖ + |y i - P.puncture i| := by
    rw [add_sub_assoc, ← Complex.ofReal_sub, ← Real.norm_eq_abs, ← Complex.norm_real]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_of_nonneg (h.lam_pos i).le]
  have h₂ : lam i * ‖a‖ ≤ lam i * max A 1 :=
    mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) (h.lam_pos i).le
  have h₃ : |y i - P.puncture i| ≤ |y i - P.puncture i| * max A 1 :=
    le_mul_of_one_le_right (abs_nonneg _) (le_max_right _ _)
  have h₄ : 0 < lam i + |y i - P.puncture i| :=
    add_pos_of_pos_of_nonneg (h.lam_pos i) (abs_nonneg _)
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos L)]
  calc 2 * ‖(lam i * a + y i - P.puncture i : ℂ)‖ * Real.exp L
      ≤ 2 * max A 1 * (lam i + |y i - P.puncture i|) * Real.exp L := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos L).le
        linarith
    _ = 2 * max A 1 * Real.exp L * (lam i + |y i - P.puncture i|) := by ring
    _ ≤ Real.exp Λ * (lam i + |y i - P.puncture i|) := by gcongr
    _ ≤ ρ i := h.inner i

/-- The necks of a star are small. -/
theorem IsStar.radius_le (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) {d : ℝ}
    (hΛ : 4 * Real.exp L ≤ d * Real.exp Λ) (hd : 0 ≤ d) (i : Fin P.arity) :
    4 * (Real.exp L * ρ i) ≤ d := by
  have h₁ := mul_le_mul_of_nonneg_right hΛ (h.radius_pos i).le
  have h₂ := mul_le_mul_of_nonneg_left (h.outer i) hd
  linarith

/-- Off the points of its pieces a star has large coordinates there. -/
theorem IsStar.lt_norm_div (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) {A : ℝ}
    (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ) {i : Fin P.arity} {z : ℂ}
    (hz : Real.exp (-L) * ρ i < ‖z - P.puncture i‖) : A < ‖(z - y i) / lam i‖ := by
  by_contra! h₁
  have h₂ := h.two_mul_norm_le hΛ (i := i) h₁
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h.lam_pos i).ne'), sub_add_cancel] at h₂
  linarith [norm_nonneg (z - P.puncture i)]

/-- In a star the marked points of the pieces replace the punctures. -/
theorem IsStar.isReplacement (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hX : P.IsMarkedBy X)
    (hP : Function.Injective P.puncture) {d A : ℝ} (hΛ : 2 * max A 1 * Real.exp L ≤ Real.exp Λ)
    (hΛd : 4 * Real.exp L ≤ d * Real.exp Λ) (hd₀ : 0 ≤ d)
    (hd : ∀ i, ∀ a ∈ X, a ≠ P.puncture i → d ≤ ‖a - P.puncture i‖) {Y : Fin P.arity → Finset ℂ}
    (hY : ∀ i, (Y i).Nonempty ∧ ∀ a ∈ Y i, ‖a‖ ≤ A) :
    IsReplacement X P.puncture ρ (fun i => (Y i).image fun a : ℂ => lam i * a + y i) L := by
  refine ⟨h.radius_pos, fun i => (hX.2 _).2 ⟨i, rfl⟩, hP, fun i => (hY i).1.image _,
    fun i b hb => ?_, fun i a ha hai => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact h.two_mul_norm_le hΛ ((hY i).2 a ha)
  · exact (h.radius_le hΛd hd₀ i).trans (hd i a ha hai)

private theorem outer_or_inner (hρ : ∀ i, 0 < ρ i) (hL : 0 < L) (z : ℂ) :
    (∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖) ∨
      ∃ i, ‖z - P.puncture i‖ < Real.exp L * ρ i := by
  by_contra! h
  obtain ⟨⟨i, hi⟩, h⟩ := h
  exact (hi.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith))
    (hρ i))).not_ge (h i)

/-- The frame of a star is tame. -/
theorem IsStar.isTameFrame (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hX : P.IsMarkedBy X) {A C : ℝ}
    (hF : IsTameFrame X C P.frame) (hR : ContDiff ℝ ∞ R.frame) {Y : Fin P.arity → Finset ℂ}
    (hY : ∀ i, IsTameFrame (Y i) A (Z i).frame) (hY' : ∀ i, ∀ a ∈ Y i, a.im < 0) (hL : 0 < L)
    (hΛ : L ≤ Λ) (hη : 0 ≤ η) (hη' : η ≤ 1) (hηC : 4 * C * η ≤ 1) (hκ : 1 ≤ κ)
    (hκ₀ : ∀ s : ℝ, (∀ i, Real.exp (-L) * ρ i < ‖(s : ℂ) - P.puncture i‖) →
      scale X' s ≤ κ * scale X s)
    (hκ₁ : ∀ i, ∀ s : ℝ, ‖(s : ℂ) - P.puncture i‖ < Real.exp L * ρ i →
      scale X' s ≤ κ * scale ((Y i).image fun a : ℂ => lam i * a + y i) s) :
    IsTameFrame X' (κ * (2 * |C| + |A| + 1)) R.frame := by
  have hρ := h.radius_pos
  have hB : 0 ≤ 2 * |C| + |A| + 1 := by positivity
  have key (s : ℝ) : ‖R.frame s‖ ≤ 2 * |C| + |A| + 1 ∧
      scale X' s * ‖deriv R.frame s‖ ≤ κ * (2 * |C| + |A| + 1) ∧
      ∀ a b, ‖a‖ ≤ (2 * |C| + |A| + 1) * ‖R.frame s a + Complex.I • R.frame s b‖ := by
    obtain hs | ⟨i, hs⟩ := outer_or_inner hρ hL (s : ℂ)
    · have hsX : (s : ℂ) ∉ X := fun hx => by
        obtain ⟨i, rfl⟩ := (hX.2 s).1 hx
        have h₁ := hs i
        rw [sub_self, norm_zero] at h₁
        exact h₁.not_ge (mul_pos (Real.exp_pos _) (hρ i)).le
      have hO : (s : ℂ) ∈ {z : ℂ | ∀ i, Real.exp (-Λ) * ρ i < ‖z - P.puncture i‖} \ X :=
        ⟨fun i => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hΛ))
          (hρ i).le).trans_lt (hs i), hsX⟩
      have hC : 0 ≤ C := (norm_nonneg _).trans (hF.norm_le s hsX)
      have h₁ := h.isClose.frame s hO
      have h₂ := h.isClose.deriv s hO
      have h₃ := ScaledHalfPlane.scale_pos hX.1.1 hsX
      rw [abs_of_nonneg hC]
      refine ⟨?_, ?_, fun a b => ?_⟩
      · linarith [norm_le_norm_add_norm_sub' (R.frame s) (P.frame s), hF.norm_le s hsX,
          abs_nonneg A]
      · refine (mul_le_mul_of_nonneg_right (hκ₀ s hs) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hκ)
        have h₄ := mul_le_mul_of_nonneg_left
          (norm_le_norm_add_norm_sub' (deriv R.frame s) (deriv P.frame s)) h₃.le
        rw [mul_add] at h₄
        linarith [hF.norm_deriv_le s hsX, abs_nonneg A]
      · set v := P.frame s a + Complex.I • P.frame s b with hv
        set w := R.frame s a + Complex.I • R.frame s b with hw
        have h₄ : ‖a‖ ≤ C * ‖v‖ := hF.le_norm s hsX a b
        have h₅ : ‖b‖ ≤ C * ‖v‖ := by
          have h₆ : P.frame s b + Complex.I • P.frame s (-a) = -Complex.I • v := by
            rw [hv, smul_add, smul_smul, map_neg]
            simp [add_comm]
          have h₇ := hF.le_norm s hsX b (-a)
          rwa [h₆, norm_smul, norm_neg, Complex.norm_I, one_mul] at h₇
        have h₆ : w - v = (R.frame s - P.frame s) a + Complex.I • (R.frame s - P.frame s) b := by
          rw [hv, hw, sub_apply, sub_apply, smul_sub]
          abel
        have h₇ : ‖w - v‖ ≤ η * ‖a‖ + η * ‖b‖ := by
          rw [h₆]
          refine (norm_add_le _ _).trans
            (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ h₁ a) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]
          exact ContinuousLinearMap.le_of_opNorm_le _ h₁ b
        have h₈ := norm_le_norm_add_norm_sub w v
        have h₉ : ‖v‖ ≤ 2 * ‖w‖ := by
          nlinarith [mul_le_mul_of_nonneg_left h₄ hη, mul_le_mul_of_nonneg_left h₅ hη,
            norm_nonneg v]
        have h₁₀ := mul_le_mul_of_nonneg_left h₉ hC
        nlinarith [mul_nonneg (abs_nonneg A) (norm_nonneg w), norm_nonneg w]
    · have hsY : (((s - y i) / lam i : ℝ) : ℂ) ∉ Y i := fun h => by
        simpa using hY' i _ h
      have hA : 0 ≤ A := (norm_nonneg _).trans ((hY i).norm_le _ hsY)
      have hs' : |s - P.puncture i| < Real.exp Λ * ρ i := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
        exact hs.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (hρ i).le)
      have h₁ : R.frame =ᶠ[nhds s] fun t => (Z i).frame ((t - y i) / lam i) := by
        have h₂ : Continuous fun t => |t - P.puncture i| := by fun_prop
        filter_upwards [(isOpen_lt h₂ continuous_const).mem_nhds hs'] with t ht
        exact h.frame_eq i t ht.le
      have h₂ : deriv R.frame s = (lam i)⁻¹ • deriv (Z i).frame ((s - y i) / lam i) := by
        have h₃ : DifferentiableAt ℝ (Z i).frame ((s - y i) / lam i) :=
          ((hY i).contDiffOn.contDiffAt (Filter.mem_of_superset Filter.univ_mem fun t _ ht => by
            simpa using hY' i _ ht)).differentiableAt (by simp)
        rw [h₁.deriv_eq, ← one_div]
        exact (h₃.hasDerivAt.scomp s (((hasDerivAt_id s).sub_const _).div_const _)).deriv
      have h₃ : scale ((Y i).image fun a : ℂ => lam i * a + y i) s =
          lam i * scale (Y i) ((s - y i) / lam i : ℝ) := by
        rw [ScaledHalfPlane.scale_image_eq (h.lam_pos i)]
        push_cast
        rfl
      rw [h₁.self_of_nhds, h₂, abs_of_nonneg hA, norm_smul, norm_inv, Real.norm_of_nonneg
        (h.lam_pos i).le]
      refine ⟨?_, ?_, fun a b => ?_⟩
      · linarith [(hY i).norm_le _ hsY, abs_nonneg C]
      · have h₄ : 0 ≤ (lam i)⁻¹ * ‖deriv (Z i).frame ((s - y i) / lam i)‖ :=
          mul_nonneg (inv_pos.2 (h.lam_pos i)).le (norm_nonneg _)
        refine (mul_le_mul_of_nonneg_right (hκ₁ i s hs) h₄).trans ?_
        rw [mul_assoc, h₃, mul_mul_mul_comm, mul_inv_cancel₀ (h.lam_pos i).ne', one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hκ)
        linarith [(hY i).norm_deriv_le _ hsY, abs_nonneg C]
      · refine ((hY i).le_norm _ hsY a b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        linarith [abs_nonneg C]
  exact ⟨hR.contDiffOn, fun s _ => (key s).1.trans (le_mul_of_one_le_left hB hκ),
    fun s _ => (key s).2.1, fun s _ a b => ((key s).2.2 a b).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hκ) (norm_nonneg _))⟩

end DiscProblem

end KnotContact

end
