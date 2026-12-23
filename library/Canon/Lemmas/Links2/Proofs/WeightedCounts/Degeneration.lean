/-
Exponents and counting series of the degeneration parity and the official weighted counts of disks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Links2.WeightedCounts.Sums
import Canon.Published2.MinusMatrix

/-!
# Exponents and counting series of disks

The proof of the degeneration parity sorts the holomorphic disks of index one by the multiplicities
of their classes at the basepoints, the exponents, and counts them in a power series.  The exponent
is that of the monomial which is the official weight of the class, and the series is the official
weighted count for the variables of the ring of power series.

## Main results

* `Published2.Links.WeightedCounts.isExponent_exponent`: the exponent of a class.
* `Published2.Links.WeightedCounts.discWeight_eq_prod_exponent`: the weight of a class.
* `Published2.Links.WeightedCounts.matrix_eq`: the matrix of the series is the official matrix of
  the minus differential.
* `Published2.Links.WeightedCounts.coeff_matrix`: the coefficients of the series are numbers of
  official disks of index one with given multiplicities.
* `Published2.Links.WeightedCounts.matrix_eq_discCount`: if there are finitely many disks of index
  one, then the series is their official weighted count.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration Published2.WeightedCounts
  Published2.IndexOneDisks

noncomputable section

namespace Published2.Links.WeightedCounts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {α β : Fin d → Circle → S} {w : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {x y : Gen α β}

/-- At basepoints off the circles, the exponent of a class without negative multiplicities consists
of its multiplicities. -/
theorem isClassMultiplicity_iff_eq_exponent (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β))
    {φ : Cls α β x y} (hφ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n)
    (i : Fin l) (n : ℤ) : IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n ↔
      n = (exponent α β w φ i : ℕ) := by
  choose m hm hu using fun i => existsUnique_mult φ (hw i)
  have h : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n ↔ n = m i :=
    fun i n => ⟨hu i n, fun h => h ▸ hm i⟩
  rw [h, exponent, exponentOf_eq h, Int.toNat_of_nonneg (hφ i _ (hm i))]

/-- **The exponent of a class.**  At basepoints off the circles, the exponent which the proofs give
to a class of disks without negative multiplicities is its official exponent.  Negative
multiplicities, which no class of a holomorphic disk has, are replaced by zero in the proofs. -/
theorem isExponent_exponent (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {φ : Cls α β x y}
    (hφ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n) :
    MinusMatrix.IsExponent (range ∘ α) (range ∘ β) w φ fun i => (exponent α β w φ i : ℕ) :=
  isClassMultiplicity_iff_eq_exponent hw hφ

/-- **The exponent of a class is that of its weight.** At basepoints off the circles, the official
weight of a class of disks without negative multiplicities is the product of the elements `U i`,
each to the power that is the entry of the exponent of the proofs.  A class with a negative
multiplicity has weight zero. -/
theorem discWeight_eq_prod_exponent {R : Type*} [CommSemiring R] (U : Fin l → R)
    (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {φ : Cls α β x y}
    (hφ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n) :
    discWeight (range ∘ α) (range ∘ β) w U φ = ∏ i, U i ^ exponent α β w φ i :=
  discWeight_eq (isClassMultiplicity_iff_eq_exponent hw hφ)

/-- A sum over classes, each counted with the number of its points modulo two, as a sum over the
points. -/
theorem finsum_smul_eq_sum {Φ T R : Type*} [Fintype T] [DecidableEq Φ] [CommSemiring R]
    [Algebra (ZMod 2) R] {I : Φ → Prop} {m : Φ → ℕ} {W : Φ → R} (c : T → Φ) (hc : ∀ t, I (c t))
    (hm : ∀ φ, I φ → m φ = (Finset.univ.filter fun t => c t = φ).card) :
    ∑ᶠ (φ) (_ : I φ), (m φ : ZMod 2) • W φ = ∑ t, W (c t) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image c),
    ← Finset.sum_fiberwise_of_maps_to fun t _ => Finset.mem_image_of_mem c (Finset.mem_univ t)]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [finsum_eq_if, if_pos (hc t), hm _ (hc t), Finset.sum_congr rfl fun t' ht' => by
      rw [(Finset.mem_filter.1 ht').2], Finset.sum_const, Nat.cast_smul_eq_nsmul]
  · intro φ hφ
    rw [Function.mem_support, finsum_eq_if] at hφ
    by_cases h : I φ
    · rw [if_pos h, hm φ h] at hφ
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => hφ (by
        rw [h0, Nat.cast_zero, zero_smul]))
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_univ t, (Finset.mem_filter.1 ht).2⟩)
    · exact absurd (if_neg h) hφ

section Count

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β))
  (hJ : ∀ φ : Cls α β x y, (Orbits α β J φ).Nonempty →
    ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n)

include hα hβ hαβ in
/-- For transverse circles one is the only index of a class as soon as it is one. -/
theorem isMaslovIndex_iff_eq_one (φ : Cls α β x y) :
    IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ↔
      ∀ μ, IsMaslovIndex (range ∘ α) (range ∘ β) φ μ ↔ μ = 1 :=
  ⟨fun h _ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique h' h,
    fun h' => h' ▸ h⟩, fun h => (h 1).2 rfl⟩

include hα hβ hαβ hw hJ in
/-- **The coefficients of the counting series** of the proofs are the numbers, modulo two, of the
official disks of index one with the given multiplicities at the basepoints. -/
theorem coeff_matrix (k : Fin l →₀ ℕ) :
    MvPowerSeries.coeff k (matrix α β w J x y) =
      (Nat.card (DisksOver (range ∘ α) (range ∘ β) J w (x : SymmetricProductSpace S d) y k) :
        ZMod 2) := by
  rw [Degeneration.matrix, Matrix.of_apply, coeff_series]
  refine congrArg _ (Nat.card_congr (Equiv.ofBijective
    (fun t : {t : Disc α β J x y // exponent α β w t.1.1 = k} =>
      (⟨⟨t.1.1.1, (isMaslovIndex_iff_eq_one hα hβ hαβ _).1 t.1.1.2, fun i n => ?_⟩, t.1.2⟩ :
        DisksOver (range ∘ α) (range ∘ β) J w (x : SymmetricProductSpace S d) y k)) ⟨?_, ?_⟩))
  · exact (isClassMultiplicity_iff_eq_exponent hw (hJ _ ⟨_, t.1.2.2⟩) i n).trans
      (congrArg (fun e : Fin l →₀ ℕ => n = (e i : ℕ)) t.2).to_iff
  · rintro ⟨⟨⟨φ, h⟩, O⟩, hk⟩ ⟨⟨⟨φ', h'⟩, O'⟩, hk'⟩ he
    cases he
    rfl
  · rintro ⟨⟨φ, h, hk⟩, O⟩
    refine ⟨⟨⟨⟨φ, (isMaslovIndex_iff_eq_one hα hβ hαβ _).2 h⟩, O⟩, Finsupp.ext fun i => ?_⟩, rfl⟩
    exact Nat.cast_inj.1 ((hk i _).1 ((isClassMultiplicity_iff_eq_exponent hw
      (hJ _ ⟨_, O.2⟩) i _).2 rfl))

omit x y in
include hα hβ hαβ hw in
/-- **The matrix of the minus differential.** For transverse circles, basepoints off them and discs
without negative multiplicities, the matrix of counting series of the proofs is the official matrix
of the differential of the minus complex. -/
theorem matrix_eq (hJ : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n) :
    Degeneration.matrix α β w J = MinusMatrix.matrix (range ∘ α) (range ∘ β) J w := by
  ext x y k
  exact coeff_matrix hα hβ hαβ hw (hJ x y) k

include hα hβ hαβ hw hJ in
/-- **The counting series is the weighted count.** If there are finitely many disks of index one
from `x` to `y`, then their series in the proofs is their official weighted count, where the
elements `U i` are the variables of the ring of power series. -/
theorem matrix_eq_discCount (hfin : Finite (Disc α β J x y)) :
    matrix α β w J x y = discCount (range ∘ α) (range ∘ β) w
      (MvPowerSeries.X : Fin l → MvPowerSeries (Fin l) (ZMod 2)) J (x : SymmetricProductSpace S d)
        y := by
  classical
  have := Fintype.ofFinite (Disc α β J x y)
  let c (t : Disc α β J x y) : Cls α β x y := t.1.1
  have hsum : discCount (range ∘ α) (range ∘ β) w
      (MvPowerSeries.X : Fin l → MvPowerSeries (Fin l) (ZMod 2)) J (x : SymmetricProductSpace S d)
        y = ∑ t, discWeight (range ∘ α) (range ∘ β) w MvPowerSeries.X (c t) := by
    refine finsum_smul_eq_sum (Φ := Cls α β x y) c
      (fun t => (isMaslovIndex_iff_eq_one hα hβ hαβ _).1 t.1.2) fun φ hφ => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun O =>
      ⟨⟨⟨φ, (isMaslovIndex_iff_eq_one hα hβ hαβ _).2 hφ⟩, O⟩, rfl⟩) ⟨?_, ?_⟩)
    · intro O O' h
      cases h
      rfl
    · rintro ⟨⟨⟨φ', h'⟩, O⟩, (rfl : φ' = φ)⟩
      exact ⟨O, rfl⟩
  have hW (t : Disc α β J x y) : discWeight (range ∘ α) (range ∘ β) w
      (MvPowerSeries.X : Fin l → MvPowerSeries (Fin l) (ZMod 2)) (c t) =
        MvPowerSeries.monomial (exponent α β w (c t)) 1 := by
    rw [discWeight_eq_prod_exponent _ hw (hJ _ ⟨_, t.2.2⟩), MvPowerSeries.monomial_one_eq,
      Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rw [hsum]
  ext k
  rw [Degeneration.matrix, Matrix.of_apply, coeff_series, map_sum]
  simp only [hW, MvPowerSeries.coeff_monomial, Finset.sum_boole, eq_comm (a := k)]
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

end Count

end Published2.Links.WeightedCounts
