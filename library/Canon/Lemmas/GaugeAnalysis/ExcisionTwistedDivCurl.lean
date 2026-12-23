/-
The divergence and self-dual curl of quadruples that change sign under some periods.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DivCurl

/-!
# The operator `divCurl` on antiperiodic quadruples

Let a sign character of the periods take the value `-1` somewhere.  On the quadruples of smooth
functions that change by this character under the periods, the divergence with the self-dual curl
is bijective: by the periodic case with the periods doubled it is onto up to constants with
constants as kernel, and no constant changes sign.

## Main results

* `GaugeAnalysis.Excision.TwistedTorus.existsUnique_divCurl_eq`: there is exactly one solution.
-/

open scoped ContDiff
open EllipticTorus

noncomputable section

namespace GaugeAnalysis.Excision.TwistedTorus

/-- A sign character of the periods with the value `-1` somewhere. -/
structure IsSignCharacter (χ : (Fin 4 → ℤ) → ℝ) : Prop where
  /-- It is a homomorphism. -/
  map_add : ∀ m n, χ (m + n) = χ m * χ n
  /-- Its values are signs. -/
  eq_one_or : ∀ n, χ n = 1 ∨ χ n = -1
  /-- It is not trivial. -/
  exists_neg : ∃ n, χ n = -1

/-- Quadruples of smooth functions that change by `χ` under the periods. -/
def IsTwisted (χ : (Fin 4 → ℤ) → ℝ) (F : Fin 4 → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ k, ContDiff ℝ ∞ (F k) ∧
    ∀ (x : Fin 4 → ℝ) (n : Fin 4 → ℤ), F k (x + fun i => (n i : ℝ)) = χ n * F k x

/-- The derivative of a rescaled translate. -/
theorem partialAlong_affine {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (c a : ℝ)
    (v : Fin 4 → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) :
    partialAlong i (fun y => c * f (a • y + v)) x = c * a * partialAlong i f (a • x + v) := by
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => a • y + v)
      (a • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) x :=
    ((hasFDerivAt_id x).const_smul a).add_const v
  have h2 := ((hf.differentiable (by simp) _).hasFDerivAt.comp x h1).const_mul c
  show fderiv ℝ (fun y => c * f (a • y + v)) x _ = _
  erw [h2.fderiv]
  simp [partialAlong, mul_assoc]

/-- The operator commutes with rescaled translations. -/
theorem divCurl_affine {F : Fin 4 → (Fin 4 → ℝ) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) (c a : ℝ)
    (v : Fin 4 → ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    divCurl (fun j y => c * F j (a • y + v)) k x = c * a * divCurl F k (a • x + v) := by
  fin_cases k <;> simp [divCurl, partialAlong_affine (hF _)] <;> ring

/-- The operator is additive on smooth quadruples. -/
theorem divCurl_sub_of_contDiff {F G : Fin 4 → (Fin 4 → ℝ) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hG : ∀ k, ContDiff ℝ ∞ (G k)) (k : Fin 4) (x : Fin 4 → ℝ) :
    divCurl (fun j y => F j y - G j y) k x = divCurl F k x - divCurl G k x := by
  fin_cases k <;> simp [divCurl, partialAlong_sub (hF _) (hG _)] <;> ring

/-- It does not see constants. -/
theorem divCurl_const (C : Fin 4 → ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    divCurl (fun j _ => C j) k x = 0 := by
  fin_cases k <;> simp [divCurl, partialAlong_const]

/-- A smooth quadruple with periods two and constant image is constant, and the image is zero. -/
theorem eq_const_of_period_two {F : Fin 4 → (Fin 4 → ℝ) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hp : ∀ k (x : Fin 4 → ℝ) (n : Fin 4 → ℤ), F k (x + fun i => (2 * n i : ℝ)) = F k x)
    {m : Fin 4 → ℝ} (h : ∀ k x, divCurl F k x = m k) :
    (∀ k x, F k x = F k 0) ∧ m = 0 := by
  let G : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k y => 1 * F k ((2 : ℝ) • y + 0)
  have hG : IsSmoothPeriodic G := fun k => ⟨fun x n => by
      simp only [G, one_mul, add_zero, smul_add]
      rw [show ((2 : ℝ) • fun i => (n i : ℝ)) = fun i => (2 * n i : ℝ) from rfl]
      exact hp k _ n,
    contDiff_const.mul ((hF k).comp ((contDiff_id.const_smul _).add contDiff_const))⟩
  obtain ⟨hc, hm⟩ := eq_const_of_divCurl_eq hG (m := fun k => 2 * m k) fun k x => by
    rw [divCurl_affine hF, h, one_mul]
  refine ⟨fun k x => ?_, funext fun k => by simpa using congrFun hm k⟩
  have := hc k ((2 : ℝ)⁻¹ • x)
  simpa [G] using this

/-- Every twisted right-hand side has exactly one twisted solution. -/
theorem existsUnique_divCurl_eq {χ : (Fin 4 → ℤ) → ℝ} (hχ : IsSignCharacter χ)
    {g : Fin 4 → (Fin 4 → ℝ) → ℝ} (hg : IsTwisted χ g) :
    ∃! F, IsTwisted χ F ∧ divCurl F = g := by
  have sq : ∀ n, χ n * χ n = 1 := fun n => by rcases hχ.eq_one_or n with h | h <;> rw [h] <;> norm_num
  have even : ∀ (n : Fin 4 → ℤ) (x : Fin 4 → ℝ) (F : Fin 4 → (Fin 4 → ℝ) → ℝ), IsTwisted χ F →
      ∀ k, F k (x + fun i => (2 * n i : ℝ)) = F k x := fun n x F hF k => by
    rw [show (fun i => (2 * n i : ℝ)) = fun i => ((n + n) i : ℝ) from
      funext fun i => by simp [two_mul], (hF k).2, hχ.map_add, sq, one_mul]
  obtain ⟨s, hs⟩ := hχ.exists_neg
  refine existsUnique_of_exists_of_unique ?_ fun F F' ⟨hF, eF⟩ ⟨hF', eF'⟩ => ?_
  · -- solve with doubled periods, then move the constants so that the signs change
    let ĝ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k y => 1 * g k ((2 : ℝ) • y + 0)
    have hĝ : IsSmoothPeriodic ĝ := fun k => ⟨fun x n => by
        simp only [ĝ, one_mul, add_zero, smul_add]
        rw [show ((2 : ℝ) • fun i => (n i : ℝ)) = fun i => (2 * n i : ℝ) from rfl, even n _ g hg k],
      contDiff_const.mul ((hg k).1.comp ((contDiff_id.const_smul _).add contDiff_const))⟩
    obtain ⟨m, F, hF, he⟩ := exists_divCurl_eq hĝ
    let G : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k y => 2 * F k ((2 : ℝ)⁻¹ • y + 0)
    have hG : ∀ k, ContDiff ℝ ∞ (G k) := fun k =>
      contDiff_const.mul ((hF k).2.comp ((contDiff_id.const_smul _).add contDiff_const))
    have pG : ∀ k (x : Fin 4 → ℝ) (n : Fin 4 → ℤ),
        G k (x + fun i => (2 * n i : ℝ)) = G k x := fun k x n => by
      simp only [G, add_zero, smul_add]
      rw [show ((2 : ℝ)⁻¹ • fun i => (2 * n i : ℝ)) = fun i => (n i : ℝ) from
        funext fun i => by simp, (hF k).1]
    have eG : ∀ k x, divCurl G k x = g k x - m k := fun k x => by
      rw [divCurl_affine (fun k => (hF k).2), he]
      simp [ĝ, smul_smul]
    -- for each period the two translates differ by a constant
    have diff : ∀ n : Fin 4 → ℤ, (∀ k x, χ n * G k (x + fun i => (n i : ℝ)) - G k x =
        χ n * G k (fun i => (n i : ℝ)) - G k 0) ∧ ∀ k, (1 - χ n) * m k = 0 := fun n => by
      let v : Fin 4 → ℝ := fun i => (n i : ℝ)
      let T : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k y => χ n * G k ((1 : ℝ) • y + v)
      have hT : ∀ k, ContDiff ℝ ∞ (T k) := fun k =>
        contDiff_const.mul ((hG k).comp ((contDiff_id.const_smul _).add contDiff_const))
      obtain ⟨hc, hm⟩ := eq_const_of_period_two (F := fun k y => T k y - G k y)
        (fun k => (hT k).sub (hG k))
        (fun k x n' => by
          simp only [T, one_smul, pG k x n']
          rw [add_right_comm x, pG])
        (m := fun k => (1 - χ n) * m k) fun k x => by
          rw [divCurl_sub_of_contDiff hT hG, divCurl_affine hG, eG, eG, one_smul,
            (hg k).2, mul_sub, mul_one, ← mul_assoc, sq]
          ring
      refine ⟨fun k x => ?_, fun k => congrFun hm k⟩
      simpa [T, v] using hc k x
    have hm0 : m = 0 := funext fun k => by
      have := (diff s).2 k
      rw [hs] at this
      linarith [show (0 : Fin 4 → ℝ) k = 0 from rfl]
    let C : Fin 4 → ℝ := fun k => (-G k (fun i => (s i : ℝ)) - G k 0) / 2
    refine ⟨fun k y => G k y - -C k, fun k => ⟨(hG k).sub contDiff_const, fun x n => ?_⟩,
      funext fun k => funext fun x => ?_⟩
    · have flip : ∀ y, G k (y + fun i => (s i : ℝ)) - -C k = -(G k y - -C k) := fun y => by
        have := (diff s).1 k y
        rw [hs] at this
        simp only [C]
        linarith
      have e := (diff n).1 k
      have h1 := e x
      have h2 := e (x + fun i => (s i : ℝ))
      rw [add_right_comm x (fun i => (s i : ℝ))] at h2
      have a := flip (x + fun i => (n i : ℝ))
      have b := flip x
      rcases hχ.eq_one_or n with hn | hn <;> rw [hn] at h1 h2 ⊢ <;> linarith
    · rw [divCurl_sub_of_contDiff hG (fun _ => contDiff_const), divCurl_const, eG, hm0]
      simp
  · -- two solutions differ by a constant that changes sign
    have hd : IsTwisted χ fun k y => F k y - F' k y := fun k =>
      ⟨(hF k).1.sub (hF' k).1, fun x n => by simp only [(hF k).2, (hF' k).2]; ring⟩
    obtain ⟨hc, -⟩ := eq_const_of_period_two (F := fun k y => F k y - F' k y) (fun k => (hd k).1)
      (fun k x n => even n x _ hd k) (m := 0) fun k x => by
        rw [divCurl_sub_of_contDiff (fun k => (hF k).1) fun k => (hF' k).1, eF, eF', sub_self]
        rfl
    funext k x
    have h := (hd k).2 x s
    simp only [hs, hc k (x + _)] at h
    linarith [hc k x]

end GaugeAnalysis.Excision.TwistedTorus

end
