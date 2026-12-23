import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Halves
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRhamTrace

/-!
# The top de Rham cohomology of a curve on two affine opens

Let `S₁` and `S₂` be disjoint non-empty finite sets of places of a curve field.  The sum of the
residues at `S₁` identifies the forms regular off `S₁ ∪ S₂`, modulo those regular off `S₁`, those
regular off `S₂` and the differentials of functions regular off `S₁ ∪ S₂`, with the constants.
This is the second de Rham cohomology of the curve computed on the complements of the two sets,
by which derived rigidified local systems of rank one are classified.

## Main results

* `CurveField.exists_sub_D_mem_regularForms`: principal parts without residue are exact.
* `CurveField.exists_pole_eq`: a function with poles exactly at a given place.
* `CurveField.sum_placeResidue_eq_zero_iff`: the kernel of the sum of residues at `S₁`.
* `CurveField.exists_sum_placeResidue_eq`: the sum of residues at `S₁` is surjective.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The forms regular off a set of places. -/
def formsOff (S : Finset (Place k K)) : Submodule k Ω[K⁄k] :=
  ⨅ (x : Place k K) (_ : x ∉ S), regularForms x

/-- Membership in the forms regular off a set of places. -/
theorem mem_formsOff {S : Finset (Place k K)} {ω : Ω[K⁄k]} :
    ω ∈ formsOff S ↔ ∀ x ∉ S, ω ∈ regularForms x := by
  simp [formsOff, Submodule.mem_iInf]

/-- The forms regular off a smaller set of places are regular off a larger one. -/
theorem formsOff_mono {S T : Finset (Place k K)} (h : S ⊆ T) : formsOff S ≤ formsOff T :=
  fun _ hω => mem_formsOff.2 fun x hx => mem_formsOff.1 hω x fun hS => hx (h hS)

variable [CharZero k]

/-- The residues of a form add up to zero over any set off which it is regular. -/
theorem sum_placeResidue_eq_zero_of_mem_formsOff {S : Finset (Place k K)} {ω : Ω[K⁄k]}
    (hω : ω ∈ formsOff S) : ∑ x ∈ S, placeResidue x ω = 0 := by
  rw [← finsum_placeResidue_eq_zero ω, finsum_eq_sum_of_support_subset]
  intro x hx
  by_contra h
  exact hx (placeResidue_eq_zero (mem_formsOff.1 hω x h))

/-- **A principal part without residue is exact.** -/
theorem exists_sub_D_mem_regularForms (x : Place k K) {ω : Ω[K⁄k]}
    (h : placeResidue x ω = 0) : ∃ g : K, ω - D k K g ∈ regularForms x := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  suffices key : ∀ (n : ℕ) (f : K), f ∈ ordGE x (-(n : ℤ)) →
      placeResidue x (f • D k K π) = 0 → ∃ g : K, f • D k K π - D k K g ∈ regularForms x by
    obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x hπ) ω
    exact key (ord x f).natAbs f (mem_ordGE.2 (Or.inr (by omega))) h
  intro n
  induction n with
  | zero =>
    intro f hf _
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, smul_D_mem_regularForms_iff x hπ, ← mem_regular,
      ← ordGE_zero]
    exact hf
  | succ n ih =>
    intro f hf hres
    let u : K := f * π ^ ((n : ℤ) + 1)
    have hu : u ∈ x.ring := by
      rcases eq_or_ne f 0 with rfl | hf0
      · simp [u]
      refine mem_ring_of_ord_nonneg x ?_
      rw [ord_mul x hf0 (zpow_ne_zero _ hπ0), ord_zpow, hπ]
      have := (mem_ordGE.1 hf).resolve_left hf0
      omega
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos x hu
    let r : K := f - algebraMap k K c * π ^ (-((n : ℤ) + 1))
    have hr : r ∈ ordGE x (-(n : ℤ)) := by
      refine mem_ordGE.2 ?_
      have e : r = (u - algebraMap k K c) * π ^ (-((n : ℤ) + 1)) := by
        simp only [r, u, sub_mul, mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, mul_one]
      rcases eq_or_ne (u - algebraMap k K c) 0 with h0 | h0
      · left
        rw [e, h0, zero_mul]
      refine Or.inr ?_
      rw [e, ord_mul x h0 (zpow_ne_zero _ hπ0), ord_zpow, hπ]
      have := hc.resolve_left (sub_ne_zero.1 h0)
      omega
    have hsplit : f • D k K π = r • D k K π + c • (π ^ (-((n : ℤ) + 1)) • D k K π) := by
      rw [← algebraMap_smul K c, smul_smul, ← add_smul]
      congr 1
      exact (sub_add_cancel _ _).symm
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : r • D k K π ∈ regularForms x := by
        rw [smul_D_mem_regularForms_iff x hπ, ← mem_regular, ← ordGE_zero]
        simpa using hr
      rw [hsplit, map_add, placeResidue_eq_zero h0, zero_add, map_smul] at hres
      have : c = 0 := by
        simpa [zpow_neg_one, placeResidue_inv_smul_D x hπ] using hres
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, hsplit, this, zero_smul, add_zero]
      exact h0
    have hexact : π ^ (-((n : ℤ) + 1)) • D k K π =
        D k K ((-(n : k))⁻¹ • π ^ (-(n : ℤ))) := by
      have hn' : (-(n : k)) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 hn)
      rw [Derivation.map_smul, Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul k, smul_smul,
        show ((-(n : ℤ) : ℤ) : k) = -(n : k) by push_cast; rfl, inv_mul_cancel₀ hn', one_smul,
        show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring]
    have hres' : placeResidue x (r • D k K π) = 0 := by
      rw [hsplit, map_add, LinearMap.map_smul, hexact, placeResidue_D, smul_zero, add_zero] at hres
      exact hres
    obtain ⟨g, hg⟩ := ih r hr hres'
    refine ⟨g + c • ((-(n : k))⁻¹ • π ^ (-(n : ℤ))), ?_⟩
    rw [map_add, Derivation.map_smul, ← hexact, hsplit]
    simpa using hg

omit [CharZero k] in
/-- **A function with poles exactly at one place.** -/
theorem exists_pole_eq (y : Place k K) :
    ∃ t : K, Transcendental k t ∧ t ∉ y.ring ∧ ∀ x ≠ y, t ∈ x.ring := by
  let D : Place k K →₀ ℤ := Finsupp.single y ((genus k K : ℤ) + 1)
  have h : 2 ≤ finrank k (H0 (divisorLattice D)) := by
    have hchi := chi_divisorLattice D
    have hdeg : degree D = (genus k K : ℤ) + 1 := Finsupp.sum_single_index rfl
    rw [chi, hdeg] at hchi
    omega
  have hlt : ¬ H0 (divisorLattice D) ≤ (k ∙ (1 : K)) := fun hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at this
    omega
  obtain ⟨t, ht, htk⟩ := Set.not_subset.1 hlt
  have hreg : ∀ x ≠ y, t ∈ x.ring := fun x hx => by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact zero_mem _
    have := ((Descent.mem_H0_divisorLattice.1 ht).resolve_left ht0 x)
    refine mem_ring_of_ord_nonneg x ?_
    rw [Finsupp.single_eq_of_ne hx] at this
    omega
  have hy : t ∉ y.ring := fun hy => htk (by
    obtain ⟨a, rfl⟩ := exists_eq_algebraMap_of_forall_mem (k := k) fun x => by
      rcases eq_or_ne x y with rfl | hx
      · exact hy
      · exact hreg x hx
    exact Submodule.mem_span_singleton.2 ⟨a, (Algebra.algebraMap_eq_smul_one a).symm⟩)
  exact ⟨t, exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne fun a h =>
    hy (h ▸ y.algebraMap_mem a), hy, hreg⟩

/-- **The kernel of the sum of residues at `S₁`** on the forms regular off two sets of places. -/
theorem sum_placeResidue_eq_zero_iff [DecidableEq (Place k K)] {S₁ S₂ : Finset (Place k K)}
    (hd : Disjoint S₁ S₂) (h₂ : S₂.Nonempty) {ω : Ω[K⁄k]} (hω : ω ∈ formsOff (S₁ ∪ S₂)) :
    (∑ x ∈ S₁, placeResidue x ω = 0) ↔ ∃ a ∈ formsOff S₁, ∃ b ∈ formsOff S₂, ∃ g : K,
      (∀ x ∉ S₁ ∪ S₂, g ∈ x.ring) ∧ ω = a + b + D k K g := by
  constructor
  swap
  · rintro ⟨a, ha, b, hb, g, -, rfl⟩
    simp only [map_add, placeResidue_D, add_zero, Finset.sum_add_distrib,
      sum_placeResidue_eq_zero_of_mem_formsOff ha, zero_add]
    exact Finset.sum_eq_zero fun x hx =>
      placeResidue_eq_zero (mem_formsOff.1 hb x (Finset.disjoint_left.1 hd hx))
  intro hsum
  choose π _ hπ using fun x : Place k K => exists_ord_eq_one x
  let r : Place k K →₀ k := Finsupp.onFinset S₁ (fun x => if x ∈ S₁ then placeResidue x ω else 0)
    fun x hx => by_contra fun h => hx (if_neg h)
  have hr : (r.sum fun _ c => c) = 0 := by
    rw [Finsupp.onFinset_sum _ (fun _ => rfl), Finset.sum_congr rfl fun x hx => if_pos hx, hsum]
  obtain ⟨a₀, ha₀⟩ := exists_form_residues r hr π hπ
  have ha : a₀ ∈ formsOff S₁ := mem_formsOff.2 fun x hx => by
    have := ha₀ x
    rw [show r x = 0 from if_neg hx, zero_smul, zero_sub, Submodule.neg_mem_iff] at this
    exact this
  have hres₀ : ∀ x ∈ S₁, placeResidue x (ω - a₀) = 0 := fun x hx => by
    have := placeResidue_eq_zero (ha₀ x)
    rw [show r x = placeResidue x ω from if_pos hx, map_sub, map_smul,
      placeResidue_inv_smul_D x (hπ x), smul_eq_mul, mul_one] at this
    rw [map_sub, this]
  choose g hg using fun x (hx : x ∈ S₁) => exists_sub_D_mem_regularForms x (hres₀ x hx)
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨t, ht, -, htx⟩ := exists_pole_eq (k := k) y
  obtain ⟨G, hG₁, hG⟩ := exists_strong_approximation ht S₁
    (fun x hx => htx x fun h => Finset.disjoint_left.1 hd hx (h ▸ hy))
    (fun x => if hx : x ∈ S₁ then g x hx else 0)
  refine ⟨a₀, ha, ω - a₀ - D k K G, mem_formsOff.2 fun x hx => ?_, G, fun x hx => ?_, by abel⟩
  · by_cases hx₁ : x ∈ S₁
    · have h₁ := hG₁ x hx₁
      rw [dif_pos hx₁] at h₁
      rw [show ω - a₀ - D k K G = (ω - a₀ - D k K (g x hx₁)) - D k K (G - g x hx₁) by
        rw [map_sub]; abel]
      exact sub_mem (hg x hx₁) (D_mem_regularForms h₁)
    · have hx' : x ∉ S₁ ∪ S₂ := by simp [hx, hx₁]
      refine sub_mem (sub_mem (mem_formsOff.1 hω x hx') (mem_formsOff.1 ha x hx₁))
        (D_mem_regularForms (hG x (htx x fun h => hx (h ▸ hy)) hx₁))
  · simp only [Finset.mem_union, not_or] at hx
    exact hG x (htx x fun h => hx.2 (h ▸ hy)) hx.1

/-- **The sum of residues at `S₁` is surjective** on the forms regular off `S₁ ∪ S₂`. -/
theorem exists_sum_placeResidue_eq [DecidableEq (Place k K)] {S₁ S₂ : Finset (Place k K)}
    (hd : Disjoint S₁ S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (c : k) :
    ∃ ω ∈ formsOff (S₁ ∪ S₂), ∑ x ∈ S₁, placeResidue x ω = c := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  have hne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.1 hd hx₁ (h ▸ hx₂)
  choose π _ hπ using fun x : Place k K => exists_ord_eq_one x
  let r : Place k K →₀ k := Finsupp.single x₁ c - Finsupp.single x₂ c
  obtain ⟨ω, hω⟩ := exists_form_residues r (by simp [r, Finsupp.sum_sub_index]) π hπ
  refine ⟨ω, mem_formsOff.2 fun x hx => ?_, ?_⟩
  · have := hω x
    have h0 : r x = 0 := by
      simp only [Finset.mem_union, not_or] at hx
      simp [r, show x₁ ≠ x from fun h => hx.1 (h ▸ hx₁),
        show x₂ ≠ x from fun h => hx.2 (h ▸ hx₂)]
    rwa [h0, zero_smul, zero_sub, Submodule.neg_mem_iff] at this
  · have hres : ∀ x, placeResidue x ω = r x := fun x => by
      have := placeResidue_eq_zero (hω x)
      rw [map_sub, map_smul, placeResidue_inv_smul_D x (hπ x), smul_eq_mul, mul_one] at this
      exact (sub_eq_zero.1 this).symm
    rw [Finset.sum_congr rfl fun x _ => hres x, Finset.sum_eq_single x₁]
    · simp [r, hne]
    · intro x hx hx'
      simp [r, Ne.symm hx',
        show x₂ ≠ x from fun h => Finset.disjoint_left.1 hd hx (h ▸ hx₂)]
    · exact fun h => absurd hx₁ h

end CurveField
