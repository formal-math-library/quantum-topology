/-
The model connections over the families of cobordisms of a cube, carried along with the pieces.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween

/-!
# Carried model connections

Functions which move the pieces of a cobordism need not add up to one.  Translations of sum zero move
each point as a partition of unity does, in which the rest is divided among the pieces.  So the model
connection is carried along in the same way.  The solutions over a family only see the model
connections at the translations of sum zero.

## Main definition

* `FurtherProofs.SingularCube.completion`: the partition of unity.

## Main results

* `FurtherProofs.SingularCube.displacement_completion`: it moves the points in the same way.
* `SingularInstanton.TranslationFamily.isRegularModuli_congr`,
  `SingularInstanton.TranslationFamily.chainMap_congr`: the model connections at the translations of
  sum zero determine the moduli spaces.
-/

open SingularInstanton TranslationFamily
open scoped ContDiff Quaternion

noncomputable section

/-! ### Solutions and the model connections -/

namespace SingularInstanton.TranslationFamily

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ A₀' : (Fin N → ℝ) → PairPath}
  {J : (Fin N → ℝ) → Gram4} {χ : Fin N → ℍ[ℝ] → ℝ} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  (h : ∀ τ : parameterSpace I, A₀ τ = A₀' τ)
include h

private theorem isSolution_congr (τ : parameterSpace I) (β₁ β₀ : Form) (A : PairPath) :
    IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A ↔
      IsSolution I hI W G P A₀' a₁ a₀ τ β₁ β₀ A := by
  simp only [IsSolution, reference, h]

private theorem isFamilyBetween_congr :
    IsFamilyBetween I hI W G P A₀ a₁ a₀ ↔ IsFamilyBetween I hI W G P A₀' a₁ a₀ := by
  simp only [IsFamilyBetween, h]

private theorem moduliSpace_congr (β₁ β₀ : Form) :
    moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ = moduliSpace I hI W G P A₀' a₁ a₀ β₁ β₀ := by
  simp only [moduliSpace, isSolution_congr h, isFamilyBetween_congr h]

private theorem isRegular_congr (τ : parameterSpace I) (β₁ β₀ : Form) (A : PairPath) :
    IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A ↔ IsRegular I hI W G P A₀' χ a₁ a₀ τ β₁ β₀ A := by
  simp only [IsRegular, isSolution_congr h, moduliSpace_congr h]

/-- **Regularity of the moduli spaces** only depends on the model connections at the translations of
sum zero. -/
theorem isRegularModuli_congr {d : WithTop ℤ} : IsRegularModuli I hI W G P A₀ χ a₁ a₀ d ↔
    IsRegularModuli I hI W G P A₀' χ a₁ a₀ d := by
  simp only [IsRegularModuli, isSolution_congr h, moduliSpace_congr h, isFamilyBetween_congr h,
    isRegular_congr h]

private theorem baseConnection_congr (τ : parameterSpace I) :
    baseConnection I hI A₀ a₁ a₀ τ = baseConnection I hI A₀' a₁ a₀ τ :=
  funext fun t => by simp only [baseConnection, reference, h]

/-- **The numbers of solutions** only depend on the model connections at the translations of sum
zero. -/
theorem chainMap_congr (τ₁ τ₀ : Border PairPath PairPath) :
    chainMap I hI W G P A₀ J χ τ₁ τ₀ (a₁ := a₁) (a₀ := a₀) (J₁ := J₁) (J₀ := J₀) =
      chainMap I hI W G P A₀' J χ τ₁ τ₀ := by
  simp only [chainMap, HasSign, IsIsolated, complexOrientation, orientations, h,
    moduliSpace_congr h, isRegular_congr h, baseConnection_congr h]

end SingularInstanton.TranslationFamily

/-! ### Partitions of unity which move the pieces -/

namespace FurtherProofs.SingularCube

variable {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)} {χ : Fin N → ℍ[ℝ] → ℝ}

/-- **The partition of unity** which belongs to the functions `χ i`: what is left to `1` is divided
among the pieces of `I`. -/
def completion (I : Finset (Fin N)) (χ : Fin N → ℍ[ℝ] → ℝ) (i : Fin N) (x : ℍ[ℝ]) : ℝ :=
  if i ∈ I then χ i x + (1 - ∑ j ∈ I, χ j x) / I.card else 0

theorem isPartition_completion (hI : I.Nonempty) (hχ : IsPieceFunctions B χ)
    (hc : ∀ i, ContDiff ℝ ∞ (χ i)) : IsPartition B I (completion I χ) := by
  have hn : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_ne_zero
  have hs (x) : ∑ j ∈ I, χ j x ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun j => (hχ.2.1 x).1 j).trans (hχ.2.1 x).2
  refine ⟨fun i => ?_, fun i x => ?_, fun x => ?_, fun i hi x => if_neg hi, fun i hi x hx => ?_⟩
  · by_cases hi : i ∈ I
    · rw [show completion I χ i = _ from funext fun x => if_pos hi]
      exact (hc i).add ((contDiff_const.sub (ContDiff.sum fun j _ => hc j)).div_const _)
    · rw [show completion I χ i = _ from funext fun x => if_neg hi]
      exact contDiff_const
  · rw [completion]
    split_ifs
    · exact add_nonneg ((hχ.2.1 x).1 i) (div_nonneg (sub_nonneg.2 (hs x)) (Nat.cast_nonneg _))
    · exact le_rfl
  · simp only [completion, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn]
    ring
  · have h1 : χ i x ≤ ∑ j ∈ I, χ j x :=
      Finset.single_le_sum (f := fun j => χ j x) (fun j _ => (hχ.2.1 x).1 j) hi
    rw [hχ.2.2 i x hx] at h1
    rw [completion, if_pos hi, hχ.2.2 i x hx, (hs x).antisymm h1, sub_self, zero_div, add_zero]

/-- **Translations of sum zero** move the points in the same way. -/
theorem displacement_completion (τ : parameterSpace I) :
    displacement (completion I χ) τ = displacement χ τ := funext fun x => by
  have h1 (f : Fin N → ℝ) : ∑ i, τ.1 i * f i = ∑ i ∈ I, τ.1 i * f i :=
    (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [τ.2.1 i hi, zero_mul]).symm
  have h2 := h1 1
  simp only [Pi.one_apply, mul_one, τ.2.2] at h2
  rw [displacement, displacement, h1 fun i => completion I χ i x, h1 fun i => χ i x]
  have h3 : ∑ i ∈ I, τ.1 i * completion I χ i x =
      ∑ i ∈ I, (τ.1 i * χ i x + τ.1 i * ((1 - ∑ j ∈ I, χ j x) / I.card)) :=
    Finset.sum_congr rfl fun i hi => by rw [completion, if_pos hi, mul_add]
  rw [h3, Finset.sum_add_distrib, ← Finset.sum_mul, ← h2, zero_mul, add_zero]

end FurtherProofs.SingularCube
