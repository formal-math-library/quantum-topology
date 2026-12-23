/-
The framings of the linear problem of a disc in weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.WeightedSpaces

/-!
# The bridge

Equations frame the linear problem of a disc when they make its operator in the weighted spaces
bijective, and their number is the index.

## Main results

* `KnotContact.DiscProblem.HasIndex.isFramedBy_iff`: the bridge.
* `KnotContact.DiscProblem.HasIndex.eq_of_isFramedBy`: the number of equations.
* `KnotContact.DiscProblem.HasIndex.isFramedBy`: as many equations as the index, with no kernel.
* `KnotContact.DiscProblem.HasIndex.exists_isFramedBy`: regular problems are framed.
-/

open MeasureTheory Set Filter Topology
open ScaledHalfPlane (area scale openTests)

noncomputable section

namespace KnotContact.DiscProblem

open Gluing (endWeight isWeight_endWeight)

variable {P : DiscProblem} {X : Finset ℂ} {m : ℤ}

namespace HasIndex

/-- The weights for which a problem with an index can be solved. -/
theorem exists_isSolvedBy (h : P.HasIndex m) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, P.IsSolvedBy X (endWeight X δ 0) m := by
  obtain ⟨hr, himg, Φ, T, n, hΦ, hT, hm⟩ := h
  obtain ⟨δ₁, hδ₁, h₁⟩ := hΦ.exists_mem_sections hr hX hT
  obtain ⟨δ₂, hδ₂, h₂⟩ := hΦ.exists_index hX hT
  have h₃ (j : Fin P.unknowns) := exists_memLp_scale_smul hX (himg j)
  choose δ₃ hδ₃ h₃ using h₃
  obtain ⟨C, hC⟩ := hΦ.exists_norm_potential_le hX
  have h₄ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, MemLp (fun z => scale X z • P.image j z) 4
      (area X (endWeight X δ 0)) := eventually_all.2 fun j =>
    mem_of_superset (Ioo_mem_nhdsGT (hδ₃ j)) fun δ hδ => h₃ j δ hδ 0 (by simpa using hδ₃ j)
  obtain ⟨δ₀, hδ₀, h₀⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1
    (inter_mem h₄ (inter_mem (Ioo_mem_nhdsGT hδ₁) (Ioo_mem_nhdsGT hδ₂)))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨h₅, h₆, h₇⟩ := h₀ hδ
  obtain ⟨h₈, h₉⟩ := h₂ δ h₇ 0 (by rw [mul_zero, zero_sub, abs_neg, abs_of_pos h₇.1]; exact h₇.2)
    (by rw [mul_zero]; exact h₇.1.ne)
  obtain ⟨hs, hs'⟩ := h₁ δ h₆
  refine ⟨isWeight_endWeight hX.1 δ 0, h₈, ?_, hX.sdiff_eq ▸ hΦ.contDiffOn_potential.continuousOn,
    ⟨C, hC⟩, h₅, hs, hs'⟩
  rw [h₉, mul_zero, if_pos h₇.1]
  exact hm

/-- An admitted right-hand side is the image of an admitted section up to one with compact
support. -/
theorem exists_add_openTests (h : P.HasIndex m) {g : ℂ → Vec} (hg : g ∈ discTargets P.puncture) :
    ∃ v ∈ P.sections, ∃ g' ∈ openTests Vec, P.operator v + g' = g := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_memLp_scale_smul hX hg
  have h2 : min δ₀ δ₁ / 2 < min δ₀ δ₁ := half_lt_self (lt_min hδ₀ hδ₁)
  have h3 : 0 < min δ₀ δ₁ / 2 := half_pos (lt_min hδ₀ hδ₁)
  exact (h₀ _ ⟨h3, h2.trans_le (min_le_left _ _)⟩).exists_add_openTests hX hg
    (h₁ _ ⟨h3, h2.trans_le (min_le_right _ _)⟩ 0 (by simpa using hδ₁))

/-- Framings by values in terms of right-hand sides with compact support. -/
theorem isFramedBy_iff_openTests (h : P.HasIndex m) {n : ℕ}
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) :
    P.IsFramedBy (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) ↔
      (∀ g ∈ openTests Vec, ∀ y : Fin n → ℝ, ∃ v ∈ P.sections, ∃ p : Fin P.unknowns → ℝ,
        P.operator v + ∑ j, p j • P.image j = g ∧ ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) ∧
      ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = 0 →
        (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0 := by
  rw [isFramedBy_iff_forall h.2.1 hf]
  refine and_congr_left fun _ => ⟨fun ho g hg => ho g (openTests_le_discTargetSpace _ hg),
    fun ho g hg y => ?_⟩
  obtain ⟨v, hv, g', hg', hvg⟩ := h.exists_add_openTests hg
  obtain ⟨v', hv', p, hp, hy⟩ := ho g' hg' fun i => y i - (f i).sum fun z ℓ => ℓ (v z)
  refine ⟨v + v', (discSectionSpace P.puncture P.frame P.radial).add_mem hv hv', p, ?_, fun i => ?_⟩
  · rw [operator, dbarOperator_add hv.2.1 hv'.2.1, add_assoc]
    exact (congrArg _ hp).trans hvg
  · simp only [Pi.add_apply, map_add, Finsupp.sum_add]
    rw [hy, add_sub_cancel]

/-- **The bridge.**  Values at points frame a problem exactly when the operator of the weighted
spaces with these added equations is invertible. -/
theorem isFramedBy_iff (h : P.HasIndex m) {X : Finset ℂ} (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (n : ℕ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) →
        (P.IsFramedBy (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) ↔
          ∃ M, (P.bordered X (endWeight X δ 0) f).IsInvertible M) := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  refine ⟨δ₀, hδ₀, fun δ hδ n f hf => ?_⟩
  obtain ⟨T, hT, -, -, hi, hs⟩ := (h₀ δ hδ).exists_map hX h.2.1 hf
  rw [h.isFramedBy_iff_openTests hf, hT, Function.Bijective, hi, hs, and_comm]

/-- Equations that leave no kernel frame a problem if and only if there are as many of them as its
index. -/
theorem isFramedBy_iff_eq (h : P.HasIndex m) {n : ℕ} {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture)
    (hinj : ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = 0 →
      (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0) :
    P.IsFramedBy (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) ↔ (n : ℤ) = m := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  obtain ⟨T, -, hT, hind, hi, hs⟩ := (h₀ _ ⟨half_pos hδ₀, half_lt_self hδ₀⟩).exists_map hX h.2.1 hf
  have hinj' : Function.Injective T := hi.2 hinj
  rw [h.isFramedBy_iff_openTests hf, ← hs, and_iff_left hinj]
  rw [LinearMap.index_of_injective (f := T.toLinearMap) hinj'] at hind
  have := hT.finite_coker
  have h1 : Function.Surjective T ↔ T.toLinearMap.range = ⊤ := LinearMap.range_eq_top.symm
  rw [h1, ← Submodule.Quotient.subsingleton_iff, ← Module.finrank_zero_iff (R := ℝ)]
  lia

/-- As many equations as the index frame a problem if they leave no kernel. -/
theorem isFramedBy {n : ℕ} (h : P.HasIndex n) {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture)
    (hinj : ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = 0 →
      (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0) :
    P.IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) :=
  (h.isFramedBy_iff_eq hf hinj).2 rfl

/-- The number of equations that frame a problem. -/
theorem eq_of_isFramedBy (h : P.HasIndex m) {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : P.IsFramedBy Q) : (n : ℤ) = m := by
  have h1 (i : Fin n) : ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ puncturedHalf P.puncture) ∧
      Q i = fun ξ => f.sum fun z ℓ => ℓ (ξ z) := exists_finsupp_eq (hQ.2.1 i)
  choose f hf hfQ using h1
  obtain rfl : Q = fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := funext hfQ
  exact (h.isFramedBy_iff_eq hf ((isFramedBy_iff_forall h.2.1 hf).1 hQ).2).1 hQ

/-- Regular problems are framed by values at the points of any set where no solution vanishes. -/
theorem exists_isFramedBy (h : P.HasIndex m) (hreg : P.IsRegular) {S : Set ℂ}
    (hS : S ⊆ puncturedHalf P.puncture)
    (hsep : ∀ ξ ∈ P.sections, ∀ v : Fin P.unknowns → ℝ, P.operator ξ + ∑ j, v j • P.image j = 0 →
      (∀ z ∈ S, ξ z = 0) → ξ = 0 ∧ v = 0) :
    ∃ (n : ℕ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), (∀ i, ∀ z ∈ (f i).support, z ∈ S) ∧
      P.IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.isFramedBy_iff hX
  have h2 : min δ₀ δ₁ / 2 < min δ₀ δ₁ := half_lt_self (lt_min hδ₀ hδ₁)
  have h3 : 0 < min δ₀ δ₁ / 2 := half_pos (lt_min hδ₀ hδ₁)
  obtain ⟨n, f, M, hf, hM⟩ :=
    (h₀ _ ⟨h3, h2.trans_le (min_le_left _ _)⟩).exists_isInvertible hX h.2.1 hreg hS hsep
  exact ⟨n, f, hf, (h₁ _ ⟨h3, h2.trans_le (min_le_right _ _)⟩ n f fun i z hz => hS (hf i z hz)).2
    ⟨M, hM⟩⟩

end HasIndex

end KnotContact.DiscProblem

end
