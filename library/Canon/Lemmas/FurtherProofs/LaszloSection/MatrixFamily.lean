/-
Families of matrices of Laurent series.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.FurtherProofs.LaszloLoops.Cocycle

/-!
# Families of matrices of Laurent series

A matrix of Laurent series depends smoothly on parameters when the coefficients of its entries do
and their orders are bounded below.  Such families are differentiated coefficient by coefficient.

## Main definitions

* `FurtherProofs.LaszloSection.IsMatrixFamily`: the families of class `C^n`.
* `FurtherProofs.LaszloSection.HasMatrixDerivAt`: their derivatives along a line.

## Main results

* `FurtherProofs.LaszloSection.HasMatrixDerivAt.mul` and
  `FurtherProofs.LaszloSection.HasMatrixDerivAt.inv`: products and inverses.
-/

open FarTopology.ConformalBlocks LaszloLoops Matrix

noncomputable section

namespace FurtherProofs.LaszloSection

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n : WithTop ℕ∞} {J : Set T} {N : ℕ}

/-- The ring of the families of Laurent series of class `C^n`. -/
def seriesFamilies (n : WithTop ℕ∞) (J : Set T) : Subring (T → LaurentSeries ℂ) where
  carrier := {c | IsSeriesFamily n J c}
  mul_mem' := IsSeriesFamily.mul
  one_mem' := IsSeriesFamily.const 1
  add_mem' := IsSeriesFamily.add
  zero_mem' := IsSeriesFamily.const 0
  neg_mem' {c} hc := by
    obtain ⟨b, hb⟩ := hc.2
    exact ⟨fun k => (hc.1 k).neg, b, fun t k hk => neg_eq_zero.2 (hb t k hk)⟩

/-- The entries of the matrices are families of Laurent series of class `C^n` on `J`. -/
def IsMatrixFamily (n : WithTop ℕ∞) (J : Set T)
    (P : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : Prop :=
  ∀ i j, (fun t => P t i j) ∈ seriesFamilies n J

/-- The coefficients of the matrices have along `e` at `t` the derivatives `P'`. -/
def HasMatrixDerivAt (P : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (t e : T) : Prop :=
  ∀ i j k, HasLineDerivAt ℝ (fun s => (P s i j).coeff k) ((P' i j).coeff k) t e

/-- The derivative of a product of two families of Laurent series. -/
theorem hasLineDerivAt_coeff_mul {c d : T → LaurentSeries ℂ} {c' d' : LaurentSeries ℂ} {t e : T}
    (hc : IsSeriesFamily n J c) (hd : IsSeriesFamily n J d)
    (hc' : ∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) (c'.coeff k) t e)
    (hd' : ∀ k, HasLineDerivAt ℝ (fun s => (d s).coeff k) (d'.coeff k) t e) (k : ℤ) :
    HasLineDerivAt ℝ (fun s => (c s * d s).coeff k) ((c' * d t + c t * d').coeff k) t e := by
  obtain ⟨a, ha⟩ := hc.2
  obtain ⟨b, hb⟩ := hd.2
  have h0 : ∀ {c : T → LaurentSeries ℂ} {c' : LaurentSeries ℂ} {a : ℤ},
      (∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) (c'.coeff k) t e) →
      (∀ t, ∀ k < a, (c t).coeff k = 0) → ∀ k < a, c'.coeff k = 0 := fun h h1 k hk => by
    have h2 := h k
    simp only [h1 _ k hk] at h2
    exact HasDerivAt.unique h2 (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  simp only [HahnSeries.coeff_add, IsSeriesFamily.coeff_mul_eq_sum (ha _) (hb _),
    IsSeriesFamily.coeff_mul_eq_sum (h0 hc' ha) (hb _),
    IsSeriesFamily.coeff_mul_eq_sum (ha _) (h0 hd' hb), ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := HasDerivAt.fun_mul (hc' i) (hd' (k - i))
  rwa [zero_smul, add_zero] at h

/-- Fixed matrices are families. -/
theorem isMatrixFamily_const (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    IsMatrixFamily n J fun _ => X :=
  fun i j => IsSeriesFamily.const (X i j)

/-- The derivative of a fixed matrix. -/
theorem hasMatrixDerivAt_const (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (t e : T) :
    HasMatrixDerivAt (fun _ => X) 0 t e :=
  fun i j k => hasDerivAt_const (0 : ℝ) ((X i j).coeff k)

namespace IsMatrixFamily

variable {P Q : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}

/-- A family over a smaller set, of a lower class. -/
theorem mono (hP : IsMatrixFamily n J P) {m : WithTop ℕ∞} (hm : m ≤ n) {J' : Set T} (hJ : J' ⊆ J) :
    IsMatrixFamily m J' P :=
  fun i j => ⟨fun k => (((hP i j).1 k).of_le hm).mono hJ, (hP i j).2⟩

/-- Families in other parameters. -/
theorem comp (hP : IsMatrixFamily n J P) {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {J' : Set S} {v : S → T} (hv : ContDiffOn ℝ n v J') (hJ : Set.MapsTo v J' J) :
    IsMatrixFamily n J' fun s => P (v s) :=
  fun i j => ⟨fun k => ((hP i j).1 k).comp hv hJ, (hP i j).2.imp fun _ hb s => hb (v s)⟩

/-- Products of families are families. -/
theorem mul (hP : IsMatrixFamily n J P) (hQ : IsMatrixFamily n J Q) :
    IsMatrixFamily n J fun t => P t * Q t := fun i j => by
  have h : (fun t => (P t * Q t) i j) = ∑ l, (fun t => P t i l) * fun t => Q t l j := by
    funext t
    simp [Matrix.mul_apply]
  rw [h]
  exact sum_mem fun l _ => mul_mem (hP i l) (hQ l j)

/-- The Euler derivatives of a family are a family. -/
theorem euler (hP : IsMatrixFamily n J P) : IsMatrixFamily n J fun t => eulerMatrix (P t) :=
  fun i j => IsSeriesFamily.euler (hP i j)

/-- The inverses of a family of matrices of determinant one are a family. -/
theorem inv {P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hP : IsMatrixFamily n J fun t => (P t).1) : IsMatrixFamily n J fun t => ((P t)⁻¹).1 := by
  let X : Matrix (Fin N) (Fin N) (seriesFamilies n J) := Matrix.of fun i j => ⟨_, hP i j⟩
  intro i j
  have h : (fun t => ((P t)⁻¹).1 i j) = (X.adjugate i j).1 := by
    funext t
    have h1 := congrFun (congrFun (((Pi.evalRingHom (fun _ => LaurentSeries ℂ) t).comp
      (seriesFamilies n J).subtype).map_adjugate X) i) j
    exact h1.symm
  rw [h]
  exact (X.adjugate i j).2

/-- **Families are differentiable.** -/
theorem exists_hasMatrixDerivAt (hP : IsMatrixFamily n J P) (hJ : IsOpen J) (hn : n ≠ 0) {t : T}
    (ht : t ∈ J) (e : T) : ∃ P', HasMatrixDerivAt P P' t e := by
  choose b hb using fun i j => (hP i j).2
  let P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := Matrix.of fun i j =>
    HahnSeries.ofSuppBddBelow
      (fun k => if k < b i j then 0 else fderiv ℝ (fun s => (P s i j).coeff k) t e)
      ⟨b i j, fun k hk => not_lt.1 fun hlt => hk (if_pos hlt)⟩
  refine ⟨P', fun i j k => ?_⟩
  change HasLineDerivAt ℝ _ (if k < b i j then 0 else _) t e
  split_ifs with hk
  · simpa [HasLineDerivAt, hb i j _ k hk] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · exact ((((hP i j).1 k).differentiableOn hn).differentiableAt
      (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e

end IsMatrixFamily

namespace HasMatrixDerivAt

variable {P Q : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
  {P' P'' Q' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} {t e : T}

/-- The derivative is unique. -/
theorem unique (h : HasMatrixDerivAt P P' t e) (h' : HasMatrixDerivAt P P'' t e) : P' = P'' :=
  Matrix.ext fun i j => HahnSeries.ext <| funext fun k => HasDerivAt.unique (h i j k) (h' i j k)

/-- The derivative depends only on the matrices near the point. -/
theorem congr_of_eventuallyEq (h : HasMatrixDerivAt P P' t e) (hQ : Q =ᶠ[nhds t] P) :
    HasMatrixDerivAt Q P' t e := fun i j k =>
  (h i j k).congr_of_eventuallyEq (hQ.mono fun _ hs => congrArg (fun X => (X i j).coeff k) hs)

/-- **The derivative of a product.** -/
theorem mul (hP : IsMatrixFamily n J P) (hQ : IsMatrixFamily n J Q)
    (h : HasMatrixDerivAt P P' t e) (h' : HasMatrixDerivAt Q Q' t e) :
    HasMatrixDerivAt (fun s => P s * Q s) (P' * Q t + P t * Q') t e := fun i j k => by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib, HahnSeries.coeff_sum]
  exact HasDerivAt.fun_sum fun l _ =>
    hasLineDerivAt_coeff_mul (hP i l) (hQ l j) (h i l) (h' l j) k

/-- The derivative of the Euler derivatives. -/
theorem euler (h : HasMatrixDerivAt P P' t e) :
    HasMatrixDerivAt (fun s => eulerMatrix (P s)) (eulerMatrix P') t e := fun i j k =>
  HasDerivAt.const_mul (k : ℂ) (h i j k)

/-- The derivative of a coefficient of the trace. -/
theorem hasLineDerivAt_coeff_trace (h : HasMatrixDerivAt P P' t e) (k : ℤ) :
    HasLineDerivAt ℝ (fun s => (P s).trace.coeff k) (P'.trace.coeff k) t e := by
  simp only [Matrix.trace, HahnSeries.coeff_sum]
  exact HasDerivAt.fun_sum fun i _ => h i i k

/-- **The derivative of the inverses** of matrices of determinant one. -/
theorem inv {P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} (hJ : IsOpen J) (hn : n ≠ 0)
    (ht : t ∈ J) (hP : IsMatrixFamily n J fun t => (P t).1)
    (h : HasMatrixDerivAt (fun s => (P s).1) P' t e) :
    HasMatrixDerivAt (fun s => ((P s)⁻¹).1) (-(((P t)⁻¹).1 * P' * ((P t)⁻¹).1)) t e := by
  obtain ⟨Q', hQ'⟩ := hP.inv.exists_hasMatrixDerivAt hJ hn ht e
  have h1 : ∀ s, (P s).1 * ((P s)⁻¹).1 = 1 := fun s => congrArg Subtype.val (mul_inv_cancel (P s))
  have h2 : ((P t)⁻¹).1 * (P t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P t))
  have h3 := h.mul hP hP.inv hQ'
  simp only [h1] at h3
  have h4 := congrArg (((P t)⁻¹).1 * ·) (h3.unique (hasMatrixDerivAt_const 1 t e))
  simp only [mul_add, ← mul_assoc, h2, one_mul, mul_zero] at h4
  rwa [← eq_neg_of_add_eq_zero_right h4]

end HasMatrixDerivAt

end FurtherProofs.LaszloSection
