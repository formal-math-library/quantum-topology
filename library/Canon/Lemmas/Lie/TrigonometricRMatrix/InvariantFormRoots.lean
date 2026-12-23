import Canon.Lie.RootLength
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.StandardParabolic
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# An invariant form on the root spaces

A nondegenerate invariant symmetric form identifies a splitting Cartan subalgebra with its dual.
The bracket of opposite root vectors is their product times the element of the root, and the
coroot of a root `β` is the element of `2 β / (β, β)`.

## Main results

* `LieAlgebra.BelavinDrinfeld.bijective_restrict_cartan`: the identification with the dual.
* `LieAlgebra.BelavinDrinfeld.lie_rootVectors`: the bracket of opposite root vectors.
* `LieAlgebra.BelavinDrinfeld.apply_coroot_mul_dualForm`: the coroot through the form.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
  (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)

include hB hB_inv in
theorem bijective_restrict_cartan :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) := by
  set f := B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) with hf
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun h hh ↦ Subtype.ext (hB.1 _ fun y ↦ ?_)
    have hy : y ∈ ⨆ χ : Weight K H g, (genWeightSpace g (χ : H → K) : Submodule K g) := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']
      trivial
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | mem χ z hz =>
      by_cases hχ : χ.IsZero
      · have hzH : z ∈ H := by
          have hz' : z ∈ rootSpace H 0 := by rwa [← hχ.eq]
          rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at hz'
        exact LinearMap.congr_fun hh ⟨z, hzH⟩
      · obtain ⟨t, ht⟩ := Function.ne_iff.mp hχ
        have hbr : ⁅(t : g), z⁆ = χ t • z := lie_eq_smul_of_mem_rootSpace hz t
        have hzero : ⁅(t : g), (h : g)⁆ = 0 := by
          rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
        have h1 : B ⁅(t : g), (h : g)⁆ z = -B (h : g) ⁅(t : g), z⁆ := hB_inv _ _ _
        rw [hzero, hbr, map_smul, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero,
          smul_eq_zero] at h1
        exact h1.resolve_left ht
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

include hB hB_inv in
/-- The element of a linear form on the Cartan subalgebra. -/
theorem exists_formDual (χ : Dual K H) : ∃ t : H, ∀ z : H, B (t : g) (z : g) = χ z :=
  ⟨_, fun z ↦ LinearMap.congr_fun
    ((bijective_restrict_cartan hB hB_inv).2 χ).choose_spec z⟩

include hB hB_inv in
theorem dualForm_eq_apply_formDual (χ : Dual K H) {ψ : Dual K H} {t : H}
    (ht : ∀ z : H, B (t : g) (z : g) = ψ z) : H.dualForm B χ ψ = χ t := by
  obtain ⟨s, hs⟩ := exists_formDual hB hB_inv χ
  rw [H.dualForm_eq_apply_of_forall_apply_eq (bijective_restrict_cartan hB hB_inv) hs ht, hs]

include hB hB_inv hB_symm in
/-- The bracket of opposite root vectors. -/
theorem lie_rootVectors {β : H.root} {z w : g} (hz : z ∈ rootSpace H β.1)
    (hw : w ∈ rootSpace H (-(β.1 : H → K))) {t : H}
    (ht : ∀ x : H, B (t : g) (x : g) = (rootSystem H).root β x) :
    ⁅z, w⁆ = B z w • (t : g) := by
  have hmem : ⁅z, w⁆ ∈ H := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hz hw
    rw [add_neg_cancel] at h
    have h' : ⁅z, w⁆ ∈ rootSpace H (0 : H → K) := h
    rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at h'
  suffices (⟨_, hmem⟩ : H) = B z w • t from congrArg Subtype.val this
  refine (bijective_restrict_cartan hB hB_inv).1 (LinearMap.ext fun x ↦ ?_)
  change B ⁅z, w⁆ (x : g) = B ((B z w • t : H) : g) (x : g)
  rw [SetLike.val_smul, map_smul, LinearMap.smul_apply, ht, hB_inv z w x, ← lie_skew,
    show ⁅(x : g), z⁆ = _ from lie_eq_smul_of_mem_rootSpace hz x, map_neg, neg_neg, map_smul,
    hB_symm.eq w z, smul_eq_mul,
    smul_eq_mul, mul_comm]
  rfl

include hB hB_inv hB_symm in
/-- The coroot of a root is a multiple of its element. -/
theorem exists_coroot_eq_smul (β : H.root) {t : H}
    (ht : ∀ x : H, B (t : g) (x : g) = (rootSystem H).root β x) :
    ∃ μ : K, coroot β.1 = μ • t ∧ μ * (rootSystem H).root β t = 2 := by
  have hnz := H.isNonZero_coe_root β
  obtain ⟨h, e, f, htr, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hnz
  obtain rfl := htr.h_eq_coroot hnz he hf
  have h1 : coroot β.1 = B e f • t := Subtype.ext
    (htr.lie_e_f.symm.trans (lie_rootVectors hB hB_symm hB_inv he hf ht))
  refine ⟨_, h1, ?_⟩
  rw [← smul_eq_mul, ← map_smul, ← h1]
  exact root_apply_coroot hnz

include hB hB_inv hB_symm in
theorem dualForm_root_ne_zero (β : H.root) :
    H.dualForm B ((rootSystem H).root β) ((rootSystem H).root β) ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_formDual hB hB_inv ((rootSystem H).root β)
  obtain ⟨μ, -, hμ⟩ := exists_coroot_eq_smul hB hB_symm hB_inv β ht
  rw [dualForm_eq_apply_formDual hB hB_inv _ ht]
  intro h
  rw [h, mul_zero] at hμ
  exact two_ne_zero hμ.symm

include hB hB_inv hB_symm in
/-- The value of a linear form at a coroot. -/
theorem apply_coroot_mul_dualForm (χ : Dual K H) (β : H.root) :
    χ (coroot β.1) * H.dualForm B ((rootSystem H).root β) ((rootSystem H).root β) =
      2 * H.dualForm B χ ((rootSystem H).root β) := by
  obtain ⟨t, ht⟩ := exists_formDual hB hB_inv ((rootSystem H).root β)
  obtain ⟨μ, hc, hμ⟩ := exists_coroot_eq_smul hB hB_symm hB_inv β ht
  rw [dualForm_eq_apply_formDual hB hB_inv _ ht,
    dualForm_eq_apply_formDual hB hB_inv _ ht, hc, map_smul, smul_eq_mul]
  linear_combination χ t * hμ

include hB hB_inv hB_symm in
/-- Root vectors of product one give a triple with the coroot. -/
theorem isSl2Triple_rootVectors {β : H.root} {z w : g} (hz : z ∈ rootSpace H β.1)
    (hw : w ∈ rootSpace H (-(β.1 : H → K))) (hzw : B z w = 1) :
    IsSl2Triple (coroot β.1 : g) z
      ((2 / H.dualForm B ((rootSystem H).root β) ((rootSystem H).root β)) • w) := by
  obtain ⟨t, ht⟩ := exists_formDual hB hB_inv ((rootSystem H).root β)
  obtain ⟨μ, hc, hμ⟩ := exists_coroot_eq_smul hB hB_symm hB_inv β ht
  have hnz := H.isNonZero_coe_root β
  have h0 := dualForm_root_ne_zero hB hB_symm hB_inv β
  rw [dualForm_eq_apply_formDual hB hB_inv _ ht] at h0 ⊢
  have hμ' : 2 / (rootSystem H).root β t = μ := by rw [← hμ]; field_simp
  have h2 : (β.1 : H → K) (coroot β.1) = 2 := root_apply_coroot hnz
  refine ⟨fun h ↦ ?_, ?_, ?_, ?_⟩
  · rw [show coroot β.1 = 0 from Subtype.ext h] at h2
    exact two_ne_zero (h2.symm.trans (map_zero ((rootSystem H).root β)))
  · rw [hμ', lie_smul, lie_rootVectors hB hB_symm hB_inv hz hw ht, hzw, one_smul, hc]
    rfl
  · rw [show ⁅(coroot β.1 : g), z⁆ = _ from lie_eq_smul_of_mem_rootSpace hz (coroot β.1), h2,
      ← Nat.cast_smul_eq_nsmul K]
    norm_num
  · rw [lie_smul, show ⁅(coroot β.1 : g), w⁆ = _ from
      lie_eq_smul_of_mem_rootSpace hw (coroot β.1), Pi.neg_apply, h2,
      ← Nat.cast_smul_eq_nsmul K, smul_comm, ← neg_smul]
    norm_num

end LieAlgebra.BelavinDrinfeld

end
