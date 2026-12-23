/-
Products over pairs of variables as solutions of a system of difference equations.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Topology

/-!
# Products over pairs of variables

Solutions of difference equations in one variable, one for each pair `i < j` of indices, multiply
to a solution of a system of difference equations in the variables `s i`, if they are taken at
`s i - s j` and all values commute.

## Main results

* `AbelianQKZ.ae_sub_of_codiscrete`: what holds outside a discrete set of complex numbers holds for
  almost every `s` at all differences `s i - s j`.
* `AbelianQKZ.prod_pairs_add_single`: the product over all pairs solves the system.
* `AbelianQKZ.tendsto_prod_apply`: the asymptotics of products of operators.
-/

open Filter Finset Function MeasureTheory Module Topology

namespace FurtherNotions.AbelianQKZ

/-- What holds outside a discrete set of complex numbers holds for almost every `s` at the
differences `s i - s j`. -/
theorem ae_sub_of_codiscrete {ι : Type*} [Fintype ι] {P : ℂ → Prop}
    (hP : ∀ᶠ z in codiscrete ℂ, P z) {i j : ι} (hij : i ≠ j) :
    ∀ᵐ s : ι → ℂ, P (s i - s j) := by
  classical
  have h : ∀ᵐ z : ℂ, P z := by
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ hP
    rwa [Measure.restrict_univ] at this
  obtain ⟨t, ht, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let L : (ι → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj j
  have hs : Surjective L := fun z => ⟨Pi.single i z, by
    change (Pi.single i z : ι → ℂ) i - (Pi.single i z : ι → ℂ) j = z
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero]⟩
  refine ((ae_comp_linearMap_mem_iff L volume volume hs hm.compl).2
    (measure_eq_zero_iff_ae_notMem.1 h0)).mono fun s hs => ?_
  by_contra hn
  exact hs (ht hn)

section Product

variable {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]

/-- The pairs of indices in increasing order. -/
def pairs (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  univ.filter fun p => p.1 < p.2

/-- **The product over all pairs solves the system.** Let `f i j` solve the difference equation with
coefficient `r i j`.  When the variable `s k` grows by one, the product of the `f i j (s i - s j)`
over the pairs `i < j` is multiplied by the `r k j (s k - s j)`, `k < j`, and divided by the
`r j k (s j - s k - 1)`, `j < k`. -/
theorem prod_pairs_add_single (f r : ι → ι → ℂ → M) (s : ι → ℂ) (k : ι)
    (h₁ : ∀ j, k < j → f k j (s k - s j + 1) = r k j (s k - s j) * f k j (s k - s j))
    (h₂ : ∀ j, j < k → f j k (s j - s k) = r j k (s j - s k - 1) * f j k (s j - s k - 1)) :
    (∏ j with j < k, r j k (s j - s k - 1)) *
        ∏ p ∈ pairs ι, f p.1 p.2
          ((s + Pi.single k 1 : ι → ℂ) p.1 - (s + Pi.single k 1 : ι → ℂ) p.2) =
      (∏ j with k < j, r k j (s k - s j)) * ∏ p ∈ pairs ι, f p.1 p.2 (s p.1 - s p.2) := by
  have e₁ : ∏ j with j < k, r j k (s j - s k - 1) =
      ∏ p ∈ pairs ι, if p.2 = k then r p.1 k (s p.1 - s k - 1) else 1 := by
    rw [← prod_filter]
    refine prod_bij (fun j _ => (j, k)) ?_ ?_ ?_ ?_
    · simp [pairs]
    · simp
    · rintro ⟨i, j⟩ h
      simp only [pairs, mem_filter, mem_univ, true_and] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨i, by simpa using h, rfl⟩
    · simp
  have e₂ : ∏ j with k < j, r k j (s k - s j) =
      ∏ p ∈ pairs ι, if p.1 = k then r k p.2 (s k - s p.2) else 1 := by
    rw [← prod_filter]
    refine prod_bij (fun j _ => (k, j)) ?_ ?_ ?_ ?_
    · simp [pairs]
    · simp
    · rintro ⟨i, j⟩ h
      simp only [pairs, mem_filter, mem_univ, true_and] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨j, by simpa using h, rfl⟩
    · simp
  rw [e₁, e₂, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hij : i < j := by simpa [pairs] using hp
  rcases eq_or_ne i k with rfl | hi
  · have e : s i + 1 - s j = s i - s j + 1 := by ring
    simp [hij.ne', e, h₁ j hij]
  · rcases eq_or_ne j k with rfl | hj
    · have e : s i - (s j + 1) = s i - s j - 1 := by ring
      simp [hi, e, h₂ i hij]
    · simp [hi, hj]

end Product

section Asymptotics

variable {E α : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {l : Filter α}
  {W : Submodule ℂ E}

/-- On an invariant subspace the scalar asymptotics of two families of operators multiply. -/
theorem tendsto_mul_apply {T S : α → End ℂ E} {c d : α → ℂ} (hS : ∀ a, ∀ w ∈ W, S a w ∈ W)
    (hT : ∀ w ∈ W, ∀ φ : Dual ℂ E, Tendsto (fun a => c a * φ (T a w)) l (𝓝 (φ w)))
    (hS' : ∀ w ∈ W, ∀ φ : Dual ℂ E, Tendsto (fun a => d a * φ (S a w)) l (𝓝 (φ w)))
    {w : E} (hw : w ∈ W) (φ : Dual ℂ E) :
    Tendsto (fun a => c a * d a * φ ((T a * S a) w)) l (𝓝 (φ w)) := by
  have hb := finBasis ℂ W
  choose ψ hψ using fun k => LinearMap.exists_extend (hb.coord k)
  have key : ∀ y ∈ W, ∑ k, ψ k y • (hb k : E) = y := fun y hy => by
    have := congrArg Subtype.val (hb.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    rw [this]
    exact congrArg (· • (hb k : E)) (LinearMap.congr_fun (hψ k) ⟨y, hy⟩)
  have h := tendsto_finsetSum univ fun k _ =>
    (hS' w hw (ψ k)).mul (hT (hb k) (hb k).2 φ)
  have e : ∑ k, ψ k w * φ (hb k) = φ w := by
    conv_rhs => rw [← key w hw]
    simp
  rw [e] at h
  refine h.congr fun a => ?_
  conv_rhs => rw [End.mul_apply, ← key (S a w) (hS a w hw)]
  simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- On an invariant subspace the scalar asymptotics of finitely many families of commuting
operators multiply. -/
theorem tendsto_prod_apply {A κ : Type*} [CommMonoid A] (ρ : A →* End ℂ E) (t : Finset κ)
    {T : κ → α → A} {c : κ → α → ℂ} (hTW : ∀ p ∈ t, ∀ a, ∀ w ∈ W, ρ (T p a) w ∈ W)
    (hT : ∀ p ∈ t, ∀ w ∈ W, ∀ φ : Dual ℂ E,
      Tendsto (fun a => c p a * φ (ρ (T p a) w)) l (𝓝 (φ w)))
    {w : E} (hw : w ∈ W) (φ : Dual ℂ E) :
    Tendsto (fun a => (∏ p ∈ t, c p a) * φ (ρ (∏ p ∈ t, T p a) w)) l (𝓝 (φ w)) := by
  classical
  have hW : ∀ t' ⊆ t, ∀ a, ∀ w ∈ W, ρ (∏ p ∈ t', T p a) w ∈ W := by
    intro t' ht' a
    induction t' using Finset.induction_on with
    | empty => simp
    | insert p t' hp ih =>
      intro w hw
      rw [prod_insert hp, map_mul, End.mul_apply]
      exact hTW p (ht' (mem_insert_self p t')) a _ (ih ((subset_insert p t').trans ht') w hw)
  suffices h : ∀ t' ⊆ t, ∀ w ∈ W, ∀ φ : Dual ℂ E,
      Tendsto (fun a => (∏ p ∈ t', c p a) * φ (ρ (∏ p ∈ t', T p a) w)) l (𝓝 (φ w)) from
    h t subset_rfl w hw φ
  intro t' ht'
  induction t' using Finset.induction_on with
  | empty => simpa using fun w _ φ => tendsto_const_nhds
  | insert p t' hp ih =>
    have ht := (subset_insert p t').trans ht'
    intro w hw φ
    simp only [prod_insert hp, map_mul]
    exact tendsto_mul_apply (hW t' ht) (hT p (ht' (mem_insert_self p t'))) (ih ht) hw φ

end Asymptotics

end FurtherNotions.AbelianQKZ
