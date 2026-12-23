/-
The charge density of a sum of forms differs from that of the first by a divergence.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi

/-!
# Transgression of the charge

The derivative of the charge density along a path of forms is the divergence of a field, by the
identity of Bianchi.  Integrated over the segment between two forms, with Simpson's rule, which is
exact for the polynomials that occur, this writes the difference of their charge densities as a
divergence.

## Main definitions

* `FurtherProofs.PropertyP.wedgeField a F`: the three-form `⟨a ∧ F⟩` as a vector.
* `FurtherProofs.PropertyP.transgression he A B`: the transgression field of two forms.

## Main results

* `FurtherProofs.PropertyP.sum_frameDeriv_wedgeField`: the variation of the charge density.
* `FurtherProofs.PropertyP.chargeDensity_sub`: the difference of two charge densities.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The three-form `⟨a ∧ F⟩` of a one-form and a two-form in dimension four as a vector: the sign
is that of the charge density. -/
def wedgeField (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) : Fin 4 → ℝ :=
  Fin.cons (-∑ i : Fin 3, inner ℝ (a i.succ) (F (i + 1).succ (i + 2).succ))
    fun i => inner ℝ (a 0) (F (i + 1).succ (i + 2).succ) -
      inner ℝ (a (i + 1).succ) (F 0 (i + 2).succ) + inner ℝ (a (i + 2).succ) (F 0 (i + 1).succ)

/-- The algebra behind the variation of the charge density. -/
theorem sum_wedgeField (A a : Fin 4 → ℍ[ℝ]) (da F : Fin 4 → Fin 4 → ℍ[ℝ])
    (dF : Fin 4 → Fin 4 → Fin 4 → ℍ[ℝ]) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA : ∀ i, (A i).re = 0)
    (hc : ∀ i j k, c j i k = -c i j k) (hF : ∀ i j, F j i = -F i j)
    (hdF : ∀ i j k, dF i k j = -dF i j k)
    (hB : ∀ i j k, dF i j k + dF j k i + dF k i j + ⁅A i, F j k⁆ + ⁅A j, F k i⁆ + ⁅A k, F i j⁆ =
      ∑ l, (c i j l • F l k + c j k l • F l i + c k i l • F l j)) :
    ∑ l, (wedgeField (da l) F l + wedgeField a (dF l) l + (∑ j, c j l j) * wedgeField a F l) =
      -∑ i : Fin 3,
        (inner ℝ (da 0 i.succ - da i.succ 0 - ∑ k, c 0 i.succ k • a k + ⁅A 0, a i.succ⁆ -
            ⁅A i.succ, a 0⁆) (F (i + 1).succ (i + 2).succ) +
          inner ℝ (F 0 i.succ) (da (i + 1).succ (i + 2).succ - da (i + 2).succ (i + 1).succ -
            ∑ k, c (i + 1).succ (i + 2).succ k • a k + ⁅A (i + 1).succ, a (i + 2).succ⁆ -
            ⁅A (i + 2).succ, a (i + 1).succ⁆)) := by
  have hF0 : ∀ i, F i i = 0 := fun i => by
    have h : (2 : ℝ) • F i i = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← hF]
    simpa using h
  have hc0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  have h0 := congrArg (inner ℝ (a 0)) (hB 1 2 3)
  have h1 := congrArg (inner ℝ (a 1)) (hB 0 2 3)
  have h2 := congrArg (inner ℝ (a 2)) (hB 0 1 3)
  have h3 := congrArg (inner ℝ (a 3)) (hB 0 1 2)
  have e0 : ∀ (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]), wedgeField a F 0 =
      -(inner ℝ (a 1) (F 2 3) + inner ℝ (a 2) (F 3 1) + inner ℝ (a 3) (F 1 2)) := fun a F => by
    simp only [wedgeField, Fin.cons_zero, Fin.sum_univ_three]
    rfl
  have e1 : ∀ (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]), wedgeField a F 1 =
      inner ℝ (a 0) (F 2 3) - inner ℝ (a 2) (F 0 3) + inner ℝ (a 3) (F 0 2) := fun a F => rfl
  have e2 : ∀ (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]), wedgeField a F 2 =
      inner ℝ (a 0) (F 3 1) - inner ℝ (a 3) (F 0 1) + inner ℝ (a 1) (F 0 3) := fun a F => rfl
  have e3 : ∀ (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]), wedgeField a F 3 =
      inner ℝ (a 0) (F 1 2) - inner ℝ (a 1) (F 0 2) + inner ℝ (a 2) (F 0 1) := fun a F => rfl
  have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (1 : Fin 3) + 2 = 0 := rfl
  have a3 : (2 : Fin 3) + 1 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  have hl : ∀ (i : Fin 4) (v w : ℍ[ℝ]), inner ℝ ⁅A i, v⁆ w = -inner ℝ v ⁅A i, w⁆ := fun i v w => by
    simp only [Ring.lie_def, Quaternion.inner_def]
    simp [hA i]
    ring
  have hn : ∀ (i : Fin 4) (v : ℍ[ℝ]), ⁅A i, -v⁆ = -⁅A i, v⁆ := fun i v => by
    simp only [Ring.lie_def, mul_neg, neg_mul]
    abel
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, e0, e1, e2, e3, s0, s1, s2, a1, a2, a3, a4,
    zero_add, hF 1 3, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 2 3, hF0, hc0, hc 0 1, hc 0 2, hc 0 3,
    hc 1 2, hc 1 3, hc 2 3, hdF _ 1 3, hdF _ 0 2, hdF _ 0 3,
    inner_add_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right, hl, hn, inner_zero_right, smul_neg, smul_zero,
    real_inner_comm _ (F _ _)] at h0 h1 h2 h3 ⊢
  linear_combination h0 - h1 + h2 - h3

/-- The field `⟨a ∧ F⟩` is additive in the one-form. -/
theorem wedgeField_add_left (a b : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) (l : Fin 4) :
    wedgeField (fun i => a i + b i) F l = wedgeField a F l + wedgeField b F l := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [wedgeField, Fin.cons_zero, inner_add_left, Finset.sum_add_distrib]
    ring
  · simp only [wedgeField, Fin.cons_succ, inner_add_left]
    ring

/-- The field `⟨a ∧ F⟩` of the form without values. -/
theorem wedgeField_zero_left (F : Fin 4 → Fin 4 → ℍ[ℝ]) (l : Fin 4) : wedgeField 0 F l = 0 := by
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [wedgeField]

/-- The field `⟨a ∧ F⟩` is linear in the two-form. -/
theorem wedgeField_add_smul (a : Fin 4 → ℍ[ℝ]) (F G : Fin 4 → Fin 4 → ℍ[ℝ]) (r s : ℝ) (l : Fin 4) :
    wedgeField a (fun i j => r • F i j + s • G i j) l =
      r * wedgeField a F l + s * wedgeField a G l := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [wedgeField, Fin.cons_zero, inner_add_right, real_inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp only [wedgeField, Fin.cons_succ, inner_add_right, real_inner_smul_right]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Leibniz

variable {a : Fin 4 → M → ℍ[ℝ]} {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}
  (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (hF : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F i j))

include ha hF

/-- The field `⟨a ∧ F⟩` of smooth forms is smooth. -/
theorem contMDiff_wedgeField (l : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ fun y => wedgeField (fun i => a i y) (fun i j => F i j y) l := by
  have h : ∀ i j m, ContMDiff I 𝓘(ℝ) ∞ fun y => inner ℝ (a i y) (F j m y) := fun i j m =>
    contDiff_inner.comp_contMDiff ((ha i).prodMk_space (hF j m))
  refine Fin.cases ?_ (fun l => ?_) l
  · exact (ContMDiff.sum fun i _ => h _ _ _).neg
  · exact ((h _ _ _).sub (h _ _ _)).add (h _ _ _)

/-- The Leibniz rule for `⟨a ∧ F⟩`. -/
theorem frameDeriv_wedgeField {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (k : ι)
    (l : Fin 4) (x : M) :
    frameDeriv e k (fun y => wedgeField (fun i => a i y) (fun i j => F i j y) l) x =
      wedgeField (fun i => frameDeriv e k (a i) x) (fun i j => F i j x) l +
        wedgeField (fun i => a i x) (fun i j => frameDeriv e k (F i j) x) l := by
  have h1 : ∀ i j m, HasMFDerivAt I 𝓘(ℝ) (fun y => inner ℝ (a i y) (F j m y)) x
      (mfderiv I 𝓘(ℝ) (fun y => inner ℝ (a i y) (F j m y)) x) := fun i j m =>
    ((contDiff_inner.comp_contMDiff ((ha i).prodMk_space (hF j m))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h2 : ∀ i j m, frameDeriv e k (fun y => inner ℝ (a i y) (F j m y)) x =
      inner ℝ (frameDeriv e k (a i) x) (F j m x) + inner ℝ (a i x) (frameDeriv e k (F j m) x) :=
    fun i j m => frameDeriv_fun_bilin e k (innerSL ℝ) ((ha i).mdifferentiableAt (by simp))
      ((hF j m).mdifferentiableAt (by simp))
  refine Fin.cases ?_ (fun l => ?_) l
  · have h := (((h1 (0 : Fin 3).succ (0 + 1 : Fin 3).succ (0 + 2 : Fin 3).succ).add
      (h1 (1 : Fin 3).succ (1 + 1 : Fin 3).succ (1 + 2 : Fin 3).succ)).add
      (h1 (2 : Fin 3).succ (2 + 1 : Fin 3).succ (2 + 2 : Fin 3).succ)).neg.mfderiv
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e k x)) h
    simp only [wedgeField, Fin.cons_zero, Fin.sum_univ_three]
    refine h'.trans ?_
    change -(frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x +
      frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x +
      frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x) = _
    rw [h2, h2, h2]
    ring
  · have h := (((h1 0 (l + 1).succ (l + 2).succ).sub (h1 (l + 1).succ 0 (l + 2).succ)).add
      (h1 (l + 2).succ 0 (l + 1).succ)).mfderiv
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e k x)) h
    simp only [wedgeField, Fin.cons_succ]
    refine h'.trans ?_
    change frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x -
      frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x +
      frameDeriv e k (fun y => inner ℝ (a _ y) (F _ _ y)) x = _
    rw [h2, h2, h2]
    ring

end Leibniz

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- **The variation of the charge density is a divergence.** -/
theorem sum_frameDeriv_wedgeField {A a : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    ∑ l, (frameDeriv e l
          (fun y => wedgeField (fun i => a i y) (fun i j => curvature he A i j y) l) x +
        frameDivergence he l x *
          wedgeField (fun i => a i x) (fun i j => curvature he A i j x) l) =
      -∑ i : Fin 3, (inner ℝ (covExtDeriv he A a 0 i.succ x)
            (curvature he A (i + 1).succ (i + 2).succ x) +
          inner ℝ (curvature he A 0 i.succ x)
            (covExtDeriv he A a (i + 1).succ (i + 2).succ x)) := by
  have h := sum_wedgeField (fun i => A i x) (fun i => a i x) (fun k i => frameDeriv e k (a i) x)
    (fun i j => curvature he A i j x) (fun k i j => frameDeriv e k (curvature he A i j) x)
    (fun i j k => structureFunction he i j k x) (fun i => hA0 i x)
    (fun i j k => structureFunction_neg he i j k x) ?_ ?_ (fun i j k => bianchi he hA i j k x)
  · refine (Finset.sum_congr rfl fun l _ => ?_).trans h
    rw [frameDeriv_wedgeField ha (contMDiff_curvature he hA)]
    rfl
  · exact fun i j => curvature_neg he A i j x
  · intro i j k
    rw [show curvature he A k j = -curvature he A j k from
      funext fun y => curvature_neg he A j k y]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x))
      (mfderiv_neg (I := I) (f := curvature he A j k) (x := x))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The curvature along a line of forms. -/
theorem curvature_add_smul {A a : Fin 4 → M → ℍ[ℝ]} {x : M}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (s : ℝ) (i j : Fin 4) :
    curvature he (A + s • a) i j x =
      curvature he A i j x + s • covExtDeriv he A a i j x + s ^ 2 • ⁅a i x, a j x⁆ := by
  have hd : ∀ k l, frameDeriv e k (s • a l) x = s • frameDeriv e k (a l) x := fun k l =>
    frameDeriv_clm_apply e k (s • ContinuousLinearMap.id ℝ ℍ[ℝ]) (ha l)
  rw [curvature_add he (a := s • a) hA fun i => (ha i).const_smul s]
  simp only [covExtDeriv, extDeriv, Pi.smul_apply, hd, Ring.lie_def, smul_sub, smul_add,
    Finset.smul_sum, smul_comm s, mul_smul_comm, smul_mul_assoc, pow_two, mul_smul]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The covariant exterior derivative along a line of forms. -/
theorem covExtDeriv_add_smul (A a : Fin 4 → M → ℍ[ℝ]) (x : M) (s : ℝ) (i j : Fin 4) :
    covExtDeriv he (A + s • a) a i j x =
      covExtDeriv he A a i j x + (2 * s) • ⁅a i x, a j x⁆ := by
  simp only [covExtDeriv, Pi.add_apply, Pi.smul_apply, Ring.lie_def, mul_smul, two_smul, add_mul,
    mul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
  abel

/-- The field whose divergence is the difference of the charge densities of `B` and `A`. -/
def transgression (A B : Fin 4 → M → ℍ[ℝ]) (l : Fin 4) (x : M) : ℝ :=
  wedgeField (fun i => B i x - A i x)
    (fun i j => (2⁻¹ : ℝ) • (curvature he A i j x + curvature he B i j x) -
      (6⁻¹ : ℝ) • ⁅B i x - A i x, B j x - A j x⁆) l

omit [BoundarylessManifold I M] in
/-- The transgression field of smooth forms is smooth. -/
theorem contMDiff_transgression {A B : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (l : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ (transgression he A B l) := by
  have ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => B i x - A i x := fun i => (hB i).sub (hA i)
  have hm : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (B i x - A i x) * (B j x - A j x) :=
    fun i j => contDiff_mul.comp_contMDiff ((ha i).prodMk_space (ha j))
  have hs : ∀ (r : ℝ) {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => r • f x := fun r _ hf =>
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  exact contMDiff_wedgeField ha (fun i j => (hs 2⁻¹ ((contMDiff_curvature he hA i j).add
    (contMDiff_curvature he hB i j))).sub (hs 6⁻¹ ((hm i j).sub (hm j i)))) l

/-- **Transgression**: the difference of the charge densities of two forms is a divergence. -/
theorem chargeDensity_sub {A B : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0) (x : M) :
    chargeDensity he B x - chargeDensity he A x =
      ∑ l, (frameDeriv e l (transgression he A B l) x +
        frameDivergence he l x * transgression he A B l x) := by
  set a : Fin 4 → M → ℍ[ℝ] := B - A with hadef
  have ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) := fun i => (hB i).sub (hA i)
  have ha0 : ∀ i x, (a i x).re = 0 := fun i x => by simp [hadef, hA0, hB0]
  have hAd : ∀ i y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) y := fun i y =>
    (hA i).mdifferentiableAt (by simp)
  have had : ∀ i y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) y := fun i y =>
    (ha i).mdifferentiableAt (by simp)
  have hS : ∀ (s : ℝ) (i : Fin 4), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((A + s • a) i) := fun s i =>
    (hA i).add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha i))
  have K := fun s : ℝ => sum_frameDeriv_wedgeField he (hS s) (fun i y => by simp [hA0, ha0]) ha x
  have hB1 : B = A + (1 : ℝ) • a := by simp [hadef]
  -- Simpson's rule on the segment from `A` to `B`
  set W : ℝ → Fin 4 → M → ℝ := fun s l y =>
    wedgeField (fun i => a i y) (fun i j => curvature he (A + s • a) i j y) l with hW
  have hWs : ∀ s l, MDifferentiableAt I 𝓘(ℝ) (W s l) x := fun s l =>
    (contMDiff_wedgeField ha (contMDiff_curvature he (hS s)) l).mdifferentiableAt (by simp)
  have hT : ∀ l, transgression he A B l = fun y =>
      (6⁻¹ : ℝ) * W 0 l y + (2 / 3 : ℝ) * W (1 / 2) l y + (6⁻¹ : ℝ) * W 1 l y := by
    intro l
    funext y
    have h0 := wedgeField_add_smul (fun i => a i y)
      (fun i j => curvature he (A + (0 : ℝ) • a) i j y)
      (fun i j => curvature he (A + (1 : ℝ) • a) i j y) 1 1 l
    have h := wedgeField_add_smul (fun i => a i y)
      (fun i j => (1 : ℝ) • curvature he (A + (0 : ℝ) • a) i j y +
        (1 : ℝ) • curvature he (A + (1 : ℝ) • a) i j y)
      (fun i j => curvature he (A + (1 / 2 : ℝ) • a) i j y) 6⁻¹ (2 / 3) l
    rw [h0] at h
    refine Eq.trans (congrArg (fun F => wedgeField (fun i => a i y) F l)
      (funext fun i => funext fun j => ?_)) (h.trans (by simp only [hW]; ring))
    have h1 : B i y - A i y = a i y := rfl
    have h2 : B j y - A j y = a j y := rfl
    rw [h1, h2, hB1]
    simp only [curvature_add_smul he (fun i => hAd i y) fun i => had i y]
    module
  have hD : ∀ l, frameDeriv e l (transgression he A B l) x =
      6⁻¹ * frameDeriv e l (W 0 l) x + 2 / 3 * frameDeriv e l (W (1 / 2) l) x +
        6⁻¹ * frameDeriv e l (W 1 l) x := by
    intro l
    have hm : ∀ (r s : ℝ), MDifferentiableAt I 𝓘(ℝ) (fun y => r * W s l y) x := fun r s =>
      (hWs s l).const_smul r
    have hf : ∀ (r s : ℝ), frameDeriv e l (fun y => r * W s l y) x = r * frameDeriv e l (W s l) x :=
      fun r s => frameDeriv_clm_apply e l (r • ContinuousLinearMap.id ℝ ℝ) (hWs s l)
    rw [hT, frameDeriv_fun_add e l (f := fun y => 6⁻¹ * W 0 l y + 2 / 3 * W (1 / 2) l y)
      ((hm _ _).add (hm _ _)) (hm _ _), frameDeriv_fun_add e l (hm _ _) (hm _ _), hf, hf, hf]
  have hsum : ∑ l, (frameDeriv e l (transgression he A B l) x +
      frameDivergence he l x * transgression he A B l x) =
      6⁻¹ * ∑ l, (frameDeriv e l (W 0 l) x + frameDivergence he l x * W 0 l x) +
        2 / 3 * ∑ l, (frameDeriv e l (W (1 / 2) l) x + frameDivergence he l x * W (1 / 2) l x) +
        6⁻¹ * ∑ l, (frameDeriv e l (W 1 l) x + frameDivergence he l x * W 1 l x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hD, hT]
    ring
  rw [hsum, K, K, K, hB1]
  simp only [chargeDensity, curvature_add_smul he (fun i => hAd i x) fun i => had i x,
    covExtDeriv_add_smul, Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

end FurtherProofs.PropertyP
