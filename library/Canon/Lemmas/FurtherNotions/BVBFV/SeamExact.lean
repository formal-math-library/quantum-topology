/-
Values of the differential of the seam of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.FurtherNotions.BVBFV.CompatibleIff

/-!
# Values of the differential of the seam

The quadratic form of the seam of a gluing gives a differential on the residual fields of the two
pieces.  Its values are the vectors without `a₁` and `b₂` whose `a₂` and `b₁`, extended by zero to
the glued manifold, are zero there.

## Main results

* `FurtherNotions.BVBFV.mem_range_seamDifferential`: in terms of the pairings with restrictions.
* `FurtherNotions.BVBFV.mem_range_seamDifferential_of_extension`: in terms of extension by zero.
-/

open Set Function
open scoped Manifold ContDiff
open Manifold BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  {rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
  {rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
  (hrA : ∀ (p : ℕ) (α : P.closedA p) (α₁ : P₁.closedA p),
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
    rA p (P.classA p α) = P₁.classA p α₁)
  (hrB : ∀ (q : ℕ) (β : P.closedB q) (β₂ : P₂.closedB q),
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
    rB q (P.classB q β) = P₂.classB q β₂)

include hrA hrB in
/-- A vector without `a₁` and `b₂` whose `a₂` and `b₁` are orthogonal to the restrictions is
orthogonal to the image of a compatible identification. -/
theorem pairForm_eq_zero_of_orthogonal (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {g : ℤ} {v : PairResidual P₁ P₂ g}
    (hv₁ : v.1.1 = 0) (hv₂ : v.2.2 = 0)
    (hA : ∀ p q y, classPairing P₂ p q (rB q y) (compA P₂ g p v.2) = 0)
    (hB : ∀ p q x, classPairing P₁ p q (compB P₁ g q v.1) (rA p x) = 0) (h : ℤ)
    (x : ResidualFields P h) : pairForm b₁ b₂ g h v (Φ h x) = 0 := by
  obtain ⟨τ, σ, -, hΦA, hΦB⟩ := exists_maps_of_compatible G hrA hrB hb₁ hb₂ hb hΦ
  have key := residual_ext P (X := fun _ => ℝ) (f := fun h => (pairForm b₁ b₂ g h v).comp (Φ h))
    (f' := fun _ => 0) (fun p x => ?_) fun q y => ?_
  · exact LinearMap.congr_fun (congrFun key h) x
  · rw [LinearMap.comp_apply, hΦA, pairForm_apply, hb₁.eq_residualPairing, hb₂.eq_residualPairing]
    by_cases hp : p ≤ n + 1
    · rw [residualPairing_residualA P₁ _ hp, residualPairing_residualA P₂ _ hp, hB,
        compB_eq_zero _ hv₂]
      simp
    · rw [P.cohomologyA_eq_zero (by omega) x]
      simp
  · rw [LinearMap.comp_apply, hΦB, pairForm_apply, hb₁.eq_residualPairing, hb₂.eq_residualPairing]
    by_cases hq : q ≤ n + 1
    · rw [residualPairing_residualB P₁ _ hq, residualPairing_residualB P₂ _ hq, hA,
        compA_eq_zero _ hv₁]
      simp
    · rw [P.cohomologyB_eq_zero (by omega) y]
      simp

include hrA hrB in
/-- **The values of the differential of the seam**: a vector without `a₁` and `b₂` whose `a₂` and
`b₁` are orthogonal to the restrictions of classes of the glued manifold. -/
theorem mem_range_seamDifferential (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) {g : ℤ}
    {v : PairResidual P₁ P₂ g} (hv₁ : v.1.1 = 0) (hv₂ : v.2.2 = 0)
    (hA : ∀ p q y, classPairing P₂ p q (rB q y) (compA P₂ g p v.2) = 0)
    (hB : ∀ p q x, classPairing P₁ p q (compB P₁ g q v.1) (rA p x) = 0) :
    v ∈ LinearMap.range (D (g + 1) g) := by
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hDQ := G.differential_apply G₁ G₂ hD
  have hb := isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification hb₁ hb₂ hb
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).1 fun φ hφ => ?_
  obtain ⟨w, hw⟩ := hS.exists_pairing_eq (g := g) (h := -1 - g) (by ring) φ
  have hwD : D (-1 - g) (-1 - g - 1) w = 0 := by
    refine hS.eq_zero_of_forall fun h u => ?_
    by_cases hh : h = g + 1
    · subst hh
      refine differential_symm G hDQ (g + 1) (-1 - g) u w ?_
      have e : ∀ k, k = g → pairForm b₁ b₂ k (-1 - g) (D (g + 1) k u) w = 0 := by
        rintro k rfl
        rw [hw]
        exact (Submodule.mem_dualAnnihilator _).1 hφ _ (LinearMap.mem_range_self _ _)
      exact e _ (by ring)
    · rw [hS.2.2.1 _ _ (by omega)]
      rfl
  obtain ⟨x, hx⟩ := G.exists_seamPart_eq hDQ hΦ w hwD
  have h₁ := pairForm_eq_zero hb₁ hb₂ (v := v) (Prod.ext hv₁ hv₂) hx
  rw [map_sub, hw] at h₁
  exact (sub_eq_zero.1 h₁).trans
    (pairForm_eq_zero_of_orthogonal G hrA hrB hb₁ hb₂ hb hΦ hv₁ hv₂ hA hB _ x)

include hrB in
/-- A class extended by zero pairs as the class does with the restrictions. -/
theorem classPairing_extensionA {p : ℕ} {α : P.closedA p} {α₂ : P₂.closedA p}
    (hα : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0)
    (hα₂ : α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) (q : ℕ)
    (y : P.cohomologyB q) :
    classPairing P₂ p q (rB q y) (P₂.classA p α₂) = classPairing P p q y (P.classA p α) := by
  by_cases hpq : q + p = n + 1
  · obtain ⟨κ, hκθ, hκ⟩ := exists_extensionA G (hrB q) hpq
    rw [← hκθ α α₂ hα hα₂, hκ]
  · rw [classPairing_eq_zero P₂ (by omega), classPairing_eq_zero P (by omega)]
    rfl

include hrA in
/-- A class extended by zero pairs as the class does with the restrictions. -/
theorem classPairing_extensionB {q : ℕ} {β : P.closedB q} {β₁ : P₁.closedB q}
    (hβ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0)
    (hβ₁ : β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) (p : ℕ)
    (x : P.cohomologyA p) :
    classPairing P₁ p q (P₁.classB q β₁) (rA p x) = classPairing P p q (P.classB q β) x := by
  by_cases hpq : q + p = n + 1
  · obtain ⟨κ, hκθ, hκ⟩ := exists_extensionB G (hrA p) hpq
    rw [← hκθ β β₁ hβ hβ₁, hκ]
  · rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P (by omega)]
    rfl

/-- **The values of the differential of the seam**: a vector without `a₁` and `b₂` whose `a₂` and
`b₁`, extended by zero to the glued manifold, are exact there. -/
theorem mem_range_seamDifferential_of_extension (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) {g : ℤ}
    {v : PairResidual P₁ P₂ g} (hv₁ : v.1.1 = 0) (hv₂ : v.2.2 = 0)
    (hA : ∀ (p : ℕ) (α : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
      compA P₂ g p v.2 = P₂.classA p α₂ → P.classA p α = 0)
    (hB : ∀ (q : ℕ) (β : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
      compB P₁ g q v.1 = P₁.classB q β₁ → P.classB q β = 0) :
    v ∈ LinearMap.range (D (g + 1) g) := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  have hrA' : ∀ (p : ℕ) (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      rA p (P.classA p α) = P₁.classA p α₁ := fun p α α₁ hα => by
    rw [hrA, Subtype.ext (Subtype.ext (hα.trans (hresA p α).symm))]
  have hrB' : ∀ (q : ℕ) (β : P.closedB q) (β₂ : P₂.closedB q),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      rB q (P.classB q β) = P₂.classB q β₂ := fun q β β₂ hβ => by
    rw [hrB, Subtype.ext (Subtype.ext (hβ.trans (hresB q β).symm))]
  refine mem_range_seamDifferential G G₁ G₂ hrA' hrB' hb₁ hb₂ hD hv₁ hv₂ (fun p q y => ?_)
    fun p q x => ?_
  · obtain ⟨y₂, hy₂⟩ := classA_surjective P₂ p (compA P₂ g p v.2)
    obtain ⟨θ, y', hθ, hy', hy⟩ := exists_extension_by_zeroA G y₂
    rw [← hy₂, ← hy, classPairing_extensionA G hrB' hθ hy',
      hA p θ y' hθ hy' (hy₂.symm.trans hy.symm), map_zero]
  · obtain ⟨y₁, hy₁⟩ := classB_surjective P₁ q (compB P₁ g q v.1)
    obtain ⟨θ, y', hθ, hy', hy⟩ := exists_extension_by_zeroB G y₁
    rw [← hy₁, ← hy, classPairing_extensionB G hrA' hθ hy',
      hB q θ y' hθ hy' (hy₁.symm.trans hy.symm), map_zero, LinearMap.zero_apply]

end FurtherNotions.BVBFV
