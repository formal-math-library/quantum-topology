/-
Minuscule weights and short roots of a simple Lie algebra.
-/
import Canon.Lemmas.RootSystem.WallCaseSplit
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.Walls.Maps

/-!
# Minuscule weights and short roots

Let `C` be the Cartan datum of a simple Lie algebra with highest short root `φ`.  A fundamental
weight `ω` is minuscule when `⟨ω, φ^∨⟩ = 1`.

* `QuantumGroup.CartanDatum.IsSimple.corootPairing_le_highestShortRoot`: a dominant weight has its
  greatest pairing with a coroot at `φ^∨`; so the pairings of the conjugates of a minuscule weight
  with the coroots are `-1`, `0` or `1`.
* `QuantumGroup.CartanDatum.IsSimple.neg_one_le_corootPairing_toWeight`: the pairing of a short
  root `β` with the coroot of a root `α` is at least `-1`, except for `β = -α`.
* `QuantumGroup.CartanDatum.IsSimple.exists_isDominant_sub_toWeight`: from a dominant weight `x`
  with `2 ≤ ⟨x, φ^∨⟩` a positive short root can be subtracted such that the difference is dominant.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The pairing of a dominant weight with the coroot of a root is at most that with the coroot of
the highest short root. -/
theorem IsSimple.corootPairing_le_highestShortRoot (hC : C.IsSimple) {x : I → ℤ}
    (hx : C.IsDominant x) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.corootPairing β x ≤ C.corootPairing C.highestShortRoot x := by
  classical
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have hφ2 := hC.rootNorm_highestShortRoot
  have h1 := C.corootPairing_mul_rootNorm hφ.1.1 x
  have h0 := C.form_nonneg (fun i => (hC.1.highestShortRoot_pos C hC.2.1 i).le) hx
  have hshort {γ : I → ℤ} (hγ : γ ∈ C.roots) (h2 : C.rootNorm γ = 2) :
      C.form γ x ≤ C.form C.highestShortRoot x :=
    C.form_le_form_of_le (hφ.2 ⟨hγ, fun δ hδ => h2.trans_le (hφ2 ▸ hφ.1.2 δ hδ)⟩) hx
  have h2 := C.corootPairing_mul_rootNorm hβ x
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  have hd := C.d_pos i
  rw [hφ2] at h1
  by_cases hdi : C.d i = 1
  · have h3 := hshort hβ (by rw [hi, hdi]; rfl)
    rw [hi, hdi] at h2
    push_cast at h2
    linarith
  · obtain ⟨α, hα, γ, hγ, hα2, hγ2, rfl⟩ := hC.exists_add_eq_of_rootNorm hβ (by omega)
    have h3 := hshort hα hα2
    have h4 := hshort hγ hγ2
    rw [form_add_left, hi] at h2
    have h5 : (2 : ℤ) ≤ C.d i := by omega
    refine le_of_mul_le_mul_right (a := (C.d i : ℤ)) ?_ (by omega)
    nlinarith

/-- The pairings of the conjugates of a dominant weight `x` with the coroots of the roots are at
most the pairing of `x` with the coroot of the highest short root. -/
theorem IsSimple.corootPairing_apply_le_highestShortRoot [DecidableEq I] (hC : C.IsSimple)
    {x : I → ℤ} (hx : C.IsDominant x) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.corootPairing β (w x) ≤ C.corootPairing C.highestShortRoot x := by
  obtain ⟨γ, hγ, hn, h⟩ := exists_mem_roots_form_apply (inv_mem hw) hβ
  have h1 : C.corootPairing β (w x) = C.corootPairing γ x := by
    rw [corootPairing, corootPairing, hn, ← h, show w⁻¹ (w x) = x from w.symm_apply_apply x]
  exact h1.trans_le (hC.corootPairing_le_highestShortRoot hx hγ)

/-- The opposite of a root is short when the root is. -/
theorem neg_mem_shortRoots {β : I → ℤ} : -β ∈ C.shortRoots ↔ β ∈ C.shortRoots := by
  have h {β : I → ℤ} (hβ : β ∈ C.shortRoots) : -β ∈ C.shortRoots :=
    ⟨neg_mem_roots hβ.1, fun γ hγ => (C.rootNorm_neg β).trans_le (hβ.2 γ hγ)⟩
  exact ⟨fun hβ => neg_neg β ▸ h hβ, h⟩

/-- The pairing of a short root `β` with the coroot of a root `α` is at least `-1`, except for
`β = -α`. -/
theorem neg_one_le_corootPairing_toWeight (hC : C.IsFiniteType) {β α : I → ℤ}
    (hβ : β ∈ C.shortRoots) (hα : α ∈ C.roots) (hne : β ≠ -α) :
    -1 ≤ C.corootPairing α (C.toWeight β) := by
  have h1 := hC (β + α) fun h => hne (eq_neg_of_add_eq_zero_left h)
  rw [rootNorm_add, form_toWeight_comm] at h1
  have h2 := C.corootPairing_mul_rootNorm hα (C.toWeight β)
  have h3 := hβ.2 α hα
  have h4 := C.rootNorm_pos_of_mem_roots hα
  by_contra! h
  nlinarith

/-- From a dominant weight `x` with `2 ≤ ⟨x, φ^∨⟩`, for the highest short root `φ`, a positive
short root can be subtracted such that the difference is dominant. -/
theorem IsSimple.exists_isDominant_sub_toWeight (hC : C.IsSimple) {x : I → ℤ}
    (hx : C.IsDominant x) (h2 : 2 ≤ C.corootPairing C.highestShortRoot x) :
    ∃ β ∈ C.shortRoots, 0 ≤ β ∧ C.IsDominant (x - C.toWeight β) := by
  classical
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have hφ0 := hC.1.highestShortRoot_pos C hC.2.1
  -- a short root of least height among those with the coefficients of `φ` outside the zeros of `x`
  obtain ⟨β, ⟨hβ, hβφ⟩, hmin⟩ := Set.exists_min_image
    {β | β ∈ C.shortRoots ∧ ∀ i, x i ≠ 0 → β i = C.highestShortRoot i} (fun β => ∑ i, β i)
    (hC.1.finite_roots.subset fun β hβ => hβ.1.1) ⟨_, hφ.1, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    rw [C.corootPairing_eq_sum_of_mem_roots hφ.1.1,
      Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]] at h2
    omega
  refine ⟨β, hβ, (hC.1.nonneg_or_nonpos_of_mem_roots hβ.1).resolve_right fun h => ?_, fun j => ?_⟩
  · exact absurd (hβφ i hi ▸ h i) (hφ0 i).not_ge
  rw [Pi.sub_apply]
  by_cases hj : x j = 0
  · have h1 := hmin (C.rootReflection j β) ⟨C.rootReflection_mem_shortRoots j hβ, fun l hl => by
      rw [rootReflection, Pi.sub_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (by rintro rfl; exact hl hj), smul_zero, sub_zero, hβφ l hl]⟩
    simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true] at h1
    omega
  have hxj := hx j
  by_cases hβj : β = Pi.single j 1
  · subst hβj
    have hx0 (l : I) (hl : l ≠ j) : x l = 0 := by
      by_contra h
      have := hβφ l h
      rw [Pi.single_eq_of_ne hl] at this
      exact (hφ0 l).ne this
    have h3 : C.corootPairing C.highestShortRoot (Pi.single j 1) = 1 := by
      have h4 := C.corootPairing_mul_rootNorm hφ.1.1 (Pi.single j 1)
      have h5 : C.form C.highestShortRoot (Pi.single j 1) = C.d j := by
        simp [form, Pi.single_apply, ← hβφ j hj]
      rw [h5, ← C.rootNorm_single, ← le_antisymm (hβ.2 _ hφ.1.1) (hφ.1.2 _ hβ.1)] at h4
      exact (mul_eq_right₀ (C.rootNorm_pos_of_mem_roots hβ.1).ne').1 h4
    rw [C.corootPairing_eq_sum_of_mem_roots hφ.1.1, Finset.sum_eq_single j
      (fun l _ hl => by rw [hx0 l hl, zero_mul]) (by simp), h3, mul_one] at h2
    rw [toWeight_single, simpleRoot, C.cartan_diag]
    omega
  · have h1 := neg_one_le_corootPairing_toWeight hC.1 hβ (neg_mem_roots (C.single_mem_roots j))
      (by rwa [neg_neg])
    rw [C.corootPairing_neg_of_mem_roots (C.single_mem_roots j), corootPairing_single_left] at h1
    omega

end QuantumGroup.CartanDatum
