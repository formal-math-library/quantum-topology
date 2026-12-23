/-
The q-difference equations of the state integral of an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.DeepAngles
import Canon.Lemmas.FurtherTheorems.StateIntegral.Exponent
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShapeTranslation
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftSum

/-!
# The q-difference equations of state integrals

The integrand of a state integral satisfies the q-difference equation of each integral combination
of the gluing equations up to a translation of the shapes.  The integral converges only for finitely
many of its integer parameters.  If it does for all of those in a box, then there is one contour for
all terms of the equation in its centre that may be translated, and the integrals satisfy it.

## Main definitions

* `FurtherTheorems.StateIntegral.SolvesAt`: a single one of the equations.

## Main results

* `FurtherTheorems.StateIntegral.exists_isGlued`: the contour.
* `FurtherTheorems.StateIntegral.exists_solvesAt`: the equations.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

open FigureEight (frequency)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {s : ℂ} {p : (ι → ℝ) × (ι → ℝ)}

/-- **The state integral is the integral at all angles at which this converges**, also where they
are no strict angle structure. -/
theorem HasShapeIntegral.eq (h : HasShapeIntegral D b l m s) (hp : IsGlued D p)
    (hp' : ∀ j, 0 < margin b l m p j) : ∫ x, integrand D b l m (shapes b p.1 x) = s := by
  obtain ⟨hb, hB, ⟨θ, ⟨θ'', hθ, h'⟩, hi⟩, hs⟩ := h
  rw [← hs θ ⟨⟨θ'', hθ, h'⟩, hi⟩]
  exact integral_integrand_eq hb hB hp (q := (θ, θ'')) h' hp'
    ((integrable_integrand_iff hb hB (p := (θ, θ'')) h' fun j =>
      ⟨(hθ j).1, by linarith [(hθ j).2]⟩).1 hi)

/-- The gluing equations, solved for the second angles. -/
theorem isGlued_iff (hB : D.B.det ≠ 0) : IsGlued D p ↔
    ((D.B.map (Int.cast : ℤ → ℝ))⁻¹ * D.A.map (Int.cast : ℤ → ℝ)) *ᵥ p.1 + p.2 =
      (D.B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i => π * D.ν i := by
  have hB' : IsUnit (D.B.map (Int.cast : ℤ → ℝ)).det := by
    have h : (Int.castRingHom ℝ) D.B.det = (D.B.map (Int.cast : ℤ → ℝ)).det := RingHom.map_det _ _
    rw [← h, isUnit_iff_ne_zero]
    simpa using hB
  rw [IsGlued, ← Matrix.mulVec_mulVec]
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_add, Matrix.mulVec_mulVec _ _ (D.B.map _), Matrix.nonsing_inv_mul _ hB',
      Matrix.one_mulVec]
  · have := congrArg ((D.B.map (Int.cast : ℤ → ℝ)) *ᵥ ·) h
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB',
      Matrix.mul_nonsing_inv_cancel_left _ _ hB', Matrix.one_mulVec] using this

/-- **One contour for many state integrals.**  If the state integral converges for all parameters
near `l`, then there are angles at which it converges for the parameters near `l`, with exponents
that are not too small. -/
theorem exists_isGlued (hB : D.B.det ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ {b : ℂ} {l m : ι → ℤ}, 0 < b.re →
      (∀ s : ι → ℤ, (∀ j, |s j| ≤ N) → ∃ v, HasShapeIntegral D b (l + s) m v) →
      ∃ p, IsGlued D p ∧ ∀ j, angleStep b * M < p.1 j ∧ 0 < decayRate b l m p.2 j ∧
        decayRate b l m p.2 j + M * b.re < width b * (π - p.1 j) / (2 * π) := by
  obtain ⟨N, hN⟩ := exists_mem_tetrahedronAngles
    ((D.B.map (Int.cast : ℤ → ℝ))⁻¹ * D.A.map (Int.cast : ℤ → ℝ)) hM
  refine ⟨N, fun {b l m} hb h => ?_⟩
  have hw := width_pos hb
  have hπ := Real.pi_pos
  let f (l : ι → ℤ) (j : ι) : ℝ := 2 * π * (frequency b (l j) (m j)).re / width b
  have hf (l s : ι → ℤ) : f (l + s) = f l + angleStep b • fun j => (s j : ℝ) := by
    funext j
    simp only [f, frequency, angleStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      add_mul, sub_re, add_re]
    rw [← ofReal_intCast (s j), re_ofReal_mul]
    field_simp
    ring
  have hr (l : ι → ℤ) (v : ι → ℝ) (j : ι) :
      decayRate b l m v j = width b * (v j + f l j) / (2 * π) := by
    simp only [decayRate, f]
    field_simp
  have hκ : 0 < angleStep b := by unfold angleStep; positivity
  obtain ⟨p, hp, h'⟩ := hN (c := (D.B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i => π * D.ν i) + f l) hκ
    fun s hs => by
      obtain ⟨-, -, p, hp, hp'⟩ := exists_hasShapeIntegral_iff.1 (h s hs)
      refine ⟨(p.1, p.2 + f (l + s)), fun j => ?_, ?_⟩
      · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hp' j
        have h6 : width b * f (l + s) j = 2 * π * (frequency b ((l + s) j) (m j)).re := by
          simp only [f]
          field_simp
        rw [← h6] at h4 h5
        refine ⟨h1, ?_, ?_⟩
        · refine pos_of_mul_pos_right (a := width b) ?_ hw.le
          change 0 < width b * (p.2 j + f (l + s) j)
          linarith
        · have : 0 < width b * (π - p.1 j - p.2 j - f (l + s) j) := by linarith
          have := pos_of_mul_pos_right this hw.le
          simp only [Pi.add_apply]
          linarith
      · rw [add_assoc, ← hf, ← (isGlued_iff hB).1 hp, add_assoc]
  refine ⟨(p.1, p.2 - f l), (isGlued_iff hB).2 ?_, fun j => ?_⟩
  · rw [← add_sub_assoc, hp, add_sub_cancel_right]
  · obtain ⟨h1, h2, h3⟩ := h' j
    have h4 : M * b.re = width b * (angleStep b * M) / (2 * π) := by
      rw [angleStep]
      field_simp
    have h5 : 0 ≤ angleStep b * M := by positivity
    dsimp only
    rw [hr, Pi.sub_apply, sub_add_cancel, h4, ← add_div,
      div_lt_div_iff_of_pos_right (by positivity), ← mul_add]
    exact ⟨h1, by have := h5.trans_lt h2; positivity, mul_lt_mul_of_pos_left (by linarith) hw⟩

/-- The products of the equations commute with integrals. -/
theorem shiftOperator_integral {F : (ι → ℤ) → (ι → ℝ) → ℂ} {q : ℂ} {c l : ι → ℤ}
    (h : ∀ s : ι → ℤ, (∀ j, 0 ≤ s j ∧ s j ≤ (c j).toNat) → Integrable (F (l + s)))
    {y : (ι → ℤ) → ℂ}
    (hy : ∀ s : ι → ℤ, (∀ j, 0 ≤ s j ∧ s j ≤ (c j).toNat) → ∫ x, F (l + s) x = y (l + s)) :
    ∫ x, shiftOperator (shiftFactors q c) (fun l => F l x) l =
      shiftOperator (shiftFactors q c) y l := by
  simp only [shiftOperator_shiftFactors]
  rw [integral_finsetSum _ fun T hT => (h _ (totalShift_mem hT)).const_mul _]
  exact Finset.sum_congr rfl fun T hT => (integral_const_mul _ _).trans
    (congrArg _ (hy _ (totalShift_mem hT)))

/-- The angles after a translation of the shapes. -/
theorem IsGlued.translate (h : IsGlued D p) (κ : ℝ) (u : ι → ℤ) :
    IsGlued D (fun j => p.1 j + κ * (u ᵥ* D.B) j, fun j => p.2 j - κ * (u ᵥ* D.A) j) := by
  have h1 : D.A *ᵥ (u ᵥ* D.B) = D.B *ᵥ (u ᵥ* D.A) := by
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, D.mul_transpose_eq]
  funext i
  have h2 := congrFun h i
  have h3 := congrArg (Int.cast : ℤ → ℝ) (congrFun h1 i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul,
    mul_left_comm _ κ, ← Finset.mul_sum] at h2 h3 ⊢
  linear_combination h2 + κ * h3

/-- A function **solves the q-difference equation** of an integral combination `u` of the gluing
equations at the parameters `l`. -/
def SolvesAt (D : NeumannZagierDatum ι) {K : Type*} [Field K] (q : K) (u l : ι → ℤ)
    (y : (ι → ℤ) → K) : Prop :=
  shiftOperator (shiftFactors q (u ᵥ* D.B)) y l = (-1) ^ (u ⬝ᵥ D.ν) *
    q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
      shiftOperator (shiftFactors q (-(u ᵥ* D.B))) y (l + u ᵥ* D.A)

/-- The solutions solve all these equations. -/
theorem mem_solutions_iff_solvesAt {K : Type*} [Field K] {q : K} {y : (ι → ℤ) → K} :
    y ∈ solutions D q ↔ ∀ u l, SolvesAt D q u l y :=
  mem_solutions

/-- The equations are linear. -/
theorem solvesAt_smul_iff {K : Type*} [Field K] {q c : K} (hc : c ≠ 0) {u : ι → ℤ}
    {y : (ι → ℤ) → K} : SolvesAt D q u l (c • y) ↔ SolvesAt D q u l y := by
  simp only [SolvesAt, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact mul_right_inj' hc

/-- **The state integral satisfies the q-difference equations** wherever it converges for all
parameters near those in the equation. -/
theorem exists_solvesAt (hB : D.B.det ≠ 0) (u : ι → ℤ) : ∃ N : ℕ,
    ∀ {b : ℂ} {l m : ι → ℤ} {y : (ι → ℤ) → ℂ},
      (∀ s : ι → ℤ, (∀ j, |s j| ≤ N) → HasShapeIntegral D b (l + s) m (y (l + s))) →
        SolvesAt D (exp (2 * π * I * b ^ 2)) u l y := by
  unfold SolvesAt
  set α := u ᵥ* D.A with hα
  set β := u ᵥ* D.B with hβ
  set M : ℕ := ∑ j, (α j).natAbs + ∑ j, (β j).natAbs with hM
  have hαM (j : ι) : |α j| + |β j| ≤ M := by
    have h1 := Finset.single_le_sum (f := fun j => (α j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun j => (β j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    simp only [Int.abs_eq_natAbs]
    exact_mod_cast add_le_add h1 h2
  obtain ⟨N, hN⟩ := exists_isGlued (D := D) hB (M := M) (Nat.cast_nonneg M)
  refine ⟨N + M, fun {b l m y} h => ?_⟩
  have hb : 0 < b.re := (h 0 fun j => by simp [add_nonneg]).1
  obtain ⟨p, hp, hp'⟩ := hN hb fun s hs => ⟨_, h s fun j => (hs j).trans (by simp)⟩
  have hw := width_pos hb
  have hπ := Real.pi_pos
  have hκ : 0 < angleStep b := by unfold angleStep; positivity
  have hκb : width b * angleStep b / (2 * π) = b.re := by
    rw [angleStep]
    field_simp
  have hr (l s v) (j : ι) : decayRate b (l + s) m v j = decayRate b l m v j + s j * b.re := by
    simp only [decayRate, frequency, Pi.add_apply, Int.cast_add, add_mul, sub_re, add_re]
    rw [← ofReal_intCast (s j), re_ofReal_mul]
    ring
  have hint {p} {l : ι → ℤ} (hp : IsGlued D p) (h0 : ∀ j, 0 < margin b l m p j) :
      Integrable fun x => integrand D b l m (shapes b p.1 x) :=
    (integrable_integrand_iff hb hB hp fun j => mem_Ioo_of_margin_pos hb (h0 j)).2 h0
  have hθ (j : ι) : 0 < p.1 j := (by positivity : (0 : ℝ) ≤ angleStep b * M).trans_lt (hp' j).1
  -- the first contour
  have h₁ (s : ι → ℤ) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (β j).toNat) (j : ι) :
      0 < margin b (l + s) m p j := by
    obtain ⟨h1, h2, h3⟩ := hp' j
    have h4 : (0 : ℝ) ≤ s j := mod_cast (hs j).1
    have h5 : (s j : ℝ) ≤ M := by
      exact_mod_cast (hs j).2.trans (by
        have := hαM j
        have := abs_nonneg (α j)
        have := le_abs_self (β j)
        omega)
    have h6 := mul_le_mul_of_nonneg_right h5 hb.le
    rw [margin, hr]
    exact lt_min (hθ j) (lt_min (by positivity) (by linarith))
  -- the second contour
  set p' : (ι → ℝ) × (ι → ℝ) :=
    (fun j => p.1 j + angleStep b * β j, fun j => p.2 j - angleStep b * α j) with hp₂
  have hθ' (j : ι) : 0 < p'.1 j := by
    have h1 : (-M : ℝ) ≤ β j := by
      have := hαM j
      exact_mod_cast (by have := abs_nonneg (α j); have := neg_abs_le (β j); omega : -(M : ℤ) ≤ β j)
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    change 0 < p.1 j + angleStep b * β j
    linarith [(hp' j).1]
  have h₂ (s : ι → ℤ) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ ((-β) j).toNat) (j : ι) :
      0 < margin b (l + α + s) m p' j := by
    obtain ⟨h1, h2, h3⟩ := hp' j
    have h4 : (0 : ℝ) ≤ s j := mod_cast (hs j).1
    have h5 : (β j + s j : ℝ) ≤ M := by
      have := hαM j
      exact_mod_cast (by
        have := abs_nonneg (α j)
        have := le_abs_self (β j)
        have := (hs j).2
        rw [Pi.neg_apply] at this
        omega : β j + s j ≤ M)
    have h6 := mul_le_mul_of_nonneg_right h5 hb.le
    have h7 : decayRate b (l + α) m p'.2 j = decayRate b l m p.2 j := by
      rw [hr, ← hκb]
      simp only [decayRate, hp₂]
      ring
    have h8 : width b * (π - p'.1 j) / (2 * π) = width b * (π - p.1 j) / (2 * π) - β j * b.re := by
      rw [← hκb]
      simp only [hp₂]
      ring
    rw [margin, hr, h7, h8]
    exact lt_min (hθ' j) (lt_min (by positivity) (by linarith))
  obtain ⟨r, hr'⟩ := exists_shapes_add hb p.1 β
  rw [← shiftOperator_integral (F := fun l x => integrand D b l m (shapes b p.1 x))
    (fun s hs => hint hp (h₁ s hs)) fun s hs => (h s fun j => ?_).eq hp (h₁ s hs)]
  · refine (integral_congr_ae (.of_forall fun x =>
      shiftOperator_integrand_translate hb hB u l m hθ hθ' (hr' x))).trans ?_
    rw [integral_const_mul]
    refine congrArg _ ?_
    refine (integral_add_right_eq_self (fun x => shiftOperator (shiftFactors _ (-β))
      (fun l => integrand D b l m (shapes b p'.1 x)) (l + α)) r).trans ?_
    refine shiftOperator_integral (fun s hs => hint (hp.translate _ u) (h₂ s hs)) fun s hs => ?_
    rw [add_assoc]
    refine (h (α + s) fun j => ?_).eq (hp.translate _ u) ?_
    · have h1 := hαM j
      have h2 := hs j
      have h3 := neg_abs_le (β j)
      have h4 := abs_add_le (α j) (s j)
      rw [Pi.neg_apply] at h2
      rw [Pi.add_apply]
      rw [abs_of_nonneg h2.1] at h4
      have h5 := abs_nonneg (β j)
      push_cast
      omega
    · rw [← add_assoc]
      exact h₂ s hs
  · have h1 := hαM j
    have h2 := hs j
    have h3 := le_abs_self (β j)
    have h4 := abs_nonneg (α j)
    have h5 := abs_nonneg (β j)
    rw [abs_of_nonneg h2.1]
    push_cast
    omega

end FurtherTheorems.StateIntegral
