/-
Sums and products of forms which can be integrated over solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductIntegrand

/-!
# Sums and products of integrands

Closed forms which can be integrated over the solutions may be added and multiplied with other such
forms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand.closed_wedge`: products.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand.sum_smul`: sums.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Products with sums. -/
theorem SectionForm.wedge_sum_smul {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}
    {κ : Type*} (s : Finset κ) (Ω : SectionForm M V k) (a : κ → ℝ) (Φ : κ → SectionForm M V l) :
    Ω.wedge (∑ e ∈ s, a e • Φ e) = ∑ e ∈ s, a e • Ω.wedge (Φ e) := by
  let L : SectionForm M V l →ₗ[ℝ] SectionForm M V (k + l) :=
    { toFun := Ω.wedge
      map_add' := fun Φ Φ' => funext fun A => AlternatingMap.ext fun a => by
        simp only [Pi.add_apply, AlternatingMap.add_apply, wedge_apply, WedgeAlgebra.altSum,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Φ => funext fun A => AlternatingMap.ext fun a => by
        simp only [Pi.smul_apply, AlternatingMap.smul_apply, wedge_apply, WedgeAlgebra.altSum,
          smul_eq_mul, Finset.mul_sum, mul_left_comm, RingHom.id_apply] }
  exact (map_sum L _ s).trans (Finset.sum_congr rfl fun e _ => map_smul L _ _)

/-- Differences as combinations. -/
theorem SectionForm.sum_single_sub {M V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] [DecidableEq κ] {n : ℕ} (Φ : κ → SectionForm M V n) (k l : κ) :
    ∑ e, (Pi.single k 1 - Pi.single l 1 : κ → ℝ) e • Φ e = Φ k - Φ l := by
  have h1 (k : κ) : ∑ e, (Pi.single k 1 : κ → ℝ) e • Φ e = Φ k := by
    refine (Finset.sum_eq_single k (fun e _ he => ?_) (by simp)).trans ?_
    · rw [Pi.single_eq_of_ne he]
      exact zero_smul ℝ (Φ e)
    · rw [Pi.single_eq_same]
      exact one_smul ℝ (Φ k)
  rw [← h1 k, ← h1 l, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => sub_smul _ _ (Φ e)

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n k : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}

/-- **Products with closed forms** can be integrated. -/
theorem IsIntegrand.closed_wedge {l : ℕ} {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    {β : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) l}
    {β' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (l + 1)} (h : F.IsIntegrand S Ω 0)
    (hβ : F.IsIntegrand S β β') : F.IsIntegrand S (Ω.wedge β) ((-1 : ℝ) ^ k • Ω.wedge β') := by
  have h0 : (0 : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)).succWedge β = 0 :=
    funext fun A => AlternatingMap.ext fun a => by
      simp [SectionForm.succWedge, SectionForm.wedge_apply, WedgeAlgebra.altSum]
  simpa only [h0, zero_add] using h.wedge hβ

/-- The form zero can be integrated. -/
theorem isIntegrand_zero (S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) (k : ℕ) :
    F.IsIntegrand S (0 : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k) 0 := by
  induction k with
  | zero => simpa using (isIntegrand_one (F := F) S).const_smul 0
  | succ k ih => exact ih.closed

/-- Sums of closed forms can be integrated. -/
theorem IsIntegrand.sum_smul {κ : Type*}
    {Φ : κ → SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    (h : ∀ e, F.IsIntegrand S (Φ e) 0) (a : κ → ℝ) (s : Finset κ) :
    F.IsIntegrand S (∑ e ∈ s, a e • Φ e) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isIntegrand_zero S k
  | insert e s he ih =>
    rw [Finset.sum_insert he]
    simpa using ((h e).const_smul (a e)).add ih

/-- Primitives of closed forms can be integrated. -/
theorem IsIntegrand.of_isExtDeriv {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}
    (h : F.IsIntegrand S Ω 0) {β : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (hβ : F.forms.IsExtDeriv 𝒟 β Ω)
    (hβb : F.IsBasic 𝒟 β) (h𝒟 : ∀ A ∈ S, F.IsNeighbourhood 𝒟 A) {K : Set M} (hK : IsCompact K)
    (hβK : β.SeesOnly K) : F.IsIntegrand S β Ω := by
  obtain ⟨𝒟', -, h1, -, h2⟩ := h.exists_isExtDeriv
  obtain ⟨K', hK', h3, -⟩ := h.exists_isCompact
  exact ⟨⟨𝒟 ∩ 𝒟', hβ.mono inter_subset_left, hβb.mono inter_subset_left,
    h1.mono inter_subset_right, fun A hA => (h𝒟 A hA).inter (h2 A hA)⟩, K ∪ K', hK.union hK',
    hβK.mono subset_union_left, h3.mono subset_union_right⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
