/-
Root spaces and coroots in the coordinates of the torus.
-/
import Canon.Lemmas.Lie.CompactStrata.Weights
import Canon.Lemmas.Lie.Split.Top
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Root spaces and coroots

In a frame of a simply connected compact form the space of a root is a line, twice a root is not a
root, and the coroot of a root with non-negative coefficients in the simple roots has
non-negative coordinates.

## Main results

* `LieStrata.exists_eq_smul_of_mem_weightSpace`: root spaces are lines.
* `LieStrata.weightSpace_add_self_eq_bot`: twice a root is not a root.
* `LieStrata.IsCompactFrame.coroot_nonneg`: coroots of positive roots are non-negative.
-/

open Module LieAlgebra LieModule
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H}

/-- The linear form on the Cartan subalgebra with the values of a weight. -/
private def weightDual (b : LieAlgebra.Basis ι H) (β : ι → ℤ) : Dual ℂ H :=
  ∑ i, β i • b.baseSupp i

private theorem weightDual_apply_h' (β : ι → ℤ) (j : ι) :
    weightDual b β (b.h' j) = ((∑ i, β i * b.A i j : ℤ) : ℂ) := by
  rw [weightDual, LinearMap.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LieAlgebra.Basis.baseSupp_apply_h', Int.cast_mul, zsmul_eq_mul]

private theorem lie_eq_weightDual_smul {β : ι → ℤ} {x : L} (hx : x ∈ b.weightSpace β) (y : H) :
    ⁅y, x⁆ = weightDual b β y • x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (show (y : L) ∈ Submodule.span ℂ (Set.range b.h) by
      rw [← b.coe_cartan_eq_span]
      exact y.2)
  obtain rfl : y = ∑ j, c j • b.h' j := Subtype.ext (by rw [← hc]; simp [LieAlgebra.Basis.h'])
  rw [sum_lie, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, map_smul, smul_assoc, weightDual_apply_h',
    show ⁅b.h' j, x⁆ = ⁅b.h j, x⁆ from rfl, b.mem_weightSpace_iff.1 hx j,
    ← Int.cast_smul_eq_zsmul ℂ]

private theorem le_rootSpace [LieRing.IsNilpotent H] {β : ι → ℤ} {z : L}
    (hz : z ∈ b.weightSpace β) :
    z ∈ genWeightSpace L (weightDual b β : H → ℂ) := by
  rw [mem_genWeightSpace]
  exact fun y => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, toEnd_apply_apply, lie_eq_weightDual_smul hz y, sub_self]⟩

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
private theorem exists_weight [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L] {β : ι → ℤ}
    (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    ∃ α : Weight ℂ H L, α.IsNonZero ∧ (α : H → ℂ) = weightDual b β := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  refine ⟨⟨weightDual b β, fun h => hx0 ?_⟩, fun h0 => hβ (b.eq_of_forall_sum_mul_eq fun j => ?_),
    rfl⟩
  · have h1 := le_rootSpace hx
    rw [h] at h1
    exact (LieSubmodule.mem_bot x).1 h1
  · have h1 : weightDual b β (b.h' j) = 0 := congrFun h0 (b.h' j)
    rw [weightDual_apply_h'] at h1
    simpa using (Int.cast_eq_zero.1 h1)

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- The Cartan subalgebra of Chevalley generators acts diagonalisably. -/
theorem isTriangularizable_cartan (b : LieAlgebra.Basis ι H) [LieRing.IsNilpotent H] :
    IsTriangularizable ℂ H L := by
  refine ⟨fun y => ?_⟩
  rw [eq_top_iff, ← b.iSup_weightSpace]
  refine iSup_le fun β => le_iSup_of_le (weightDual b β y) fun x hx => ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    toEnd_apply_apply, lie_eq_weightDual_smul hx y, sub_self]⟩

/-- **The space of a root is a line.** -/
theorem exists_eq_smul_of_mem_weightSpace {β : ι → ℤ} (hβ : β ≠ 0) {x y : L}
    (hx : x ∈ b.weightSpace β) (hx0 : x ≠ 0) (hy : y ∈ b.weightSpace β) :
    ∃ c : ℂ, y = c • x := by
  let := b.isCartanSubalgebra
  have := isTriangularizable_cartan b
  obtain ⟨α, hα, hαβ⟩ := exists_weight hβ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)
  have hdim := LieAlgebra.IsKilling.finrank_rootSpace_eq_one α hα
  have hx' : x ∈ LieAlgebra.rootSpace H α := by
    rw [hαβ]
    exact le_rootSpace hx
  have hy' : y ∈ LieAlgebra.rootSpace H α := by
    rw [hαβ]
    exact le_rootSpace hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hx'⟩ : LieAlgebra.rootSpace H α)
    (fun h => hx0 (congrArg Subtype.val h))).1 hdim ⟨y, hy'⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Twice a root is not a root.** -/
theorem weightSpace_add_self_eq_bot {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    b.weightSpace (β + β) = ⊥ := by
  by_contra h2
  let := b.isCartanSubalgebra
  have := isTriangularizable_cartan b
  have hβ2 : β + β ≠ 0 := fun h => hβ (funext fun i => by
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega)
  obtain ⟨α, hα, hαβ⟩ := exists_weight hβ hne
  obtain ⟨α', -, hα'β⟩ := exists_weight hβ2 h2
  have h : (α' : H → ℂ) = (2 : ℂ) • (α : H → ℂ) := by
    rw [hαβ, hα'β]
    funext y
    simp [weightDual, add_smul, Finset.sum_add_distrib, two_mul]
  rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul α α' hα _ h with
    h' | h' | h'
  all_goals norm_num at h'

namespace IsCompactFrame

variable [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ)
include hF

omit [DecidableEq ι] in
/-- The triple of the coroot of a root. -/
theorem exists_triple_coroot {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    ∃ e f : L, e ∈ b.weightSpace β ∧ f ∈ b.weightSpace (-β) ∧
      rootForm b β (corootOf b τ (rootForm b β)) = 2 ∧
      IsSl2Triple (cartanVec b (corootOf b τ (rootForm b β))) e f := by
  obtain ⟨β', e, hβ', he, h2, ht⟩ :=
    hF.isCorootOf_corootOf (mem_rootForms.2 ⟨β, hβ, hne, rfl⟩)
  obtain rfl := rootForm_injective hβ'
  exact ⟨e, -τ e, he, neg_mem (b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he), h2, ht⟩

/-- The root as a combination of the simple roots. -/
theorem rootForm_eq_sum_simple (β : ι → ℤ) :
    rootForm b β = ∑ i, (β i : ℝ) • hF.alcoveSystem.simple i := by
  refine LinearMap.ext fun x => ?_
  show rootForm b β x = (∑ i, (β i : ℝ) • rootForm b (Pi.single i 1)) x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, rootForm_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.single_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The coroot of a positive root has non-negative coordinates.** -/
theorem coroot_nonneg {β : ι → ℤ} (hβ : rootForm b β ∈ hF.alcoveSystem.roots) (hpos : 0 ≤ β) :
    0 ≤ hF.alcoveSystem.coroot (rootForm b β) := by
  set S := hF.alcoveSystem
  set γ := S.coroot (rootForm b β)
  have hγ : 0 < S.form γ γ := S.form_coroot_pos hβ
  set s : ι → ℝ := fun i => S.form (Pi.single i 1) (Pi.single i 1)
  have hs : ∀ i, 0 < s i := fun i => S.form_pos _ (by simp)
  have hsimple : ∀ i x, S.form x (Pi.single i 1) = s i / 2 * S.simple i x := fun i x => by
    have h := S.form_coroot _ (S.simple_mem i) x
    rwa [S.coroot_simple] at h
  have key : γ = fun i => S.form γ γ * β i / s i := by
    refine sub_eq_zero.1 (by_contra fun hne => ?_)
    refine (S.form_pos _ hne).ne' ?_
    set x := γ - fun i => S.form γ γ * β i / s i
    have h1 : S.form x γ = S.form γ γ / 2 * ∑ i, (β i : ℝ) * S.simple i x := by
      rw [S.form_coroot _ hβ x]
      congr 1
      rw [hF.rootForm_eq_sum_simple]
      simp [S]
    have h2 : (fun i => S.form γ γ * β i / s i) =
        ∑ i, (S.form γ γ * β i / s i) • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Pi.single_apply]
    have h3 : S.form x (fun i => S.form γ γ * β i / s i) =
        S.form γ γ / 2 * ∑ i, (β i : ℝ) * S.simple i x := by
      rw [h2, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hsimple]
      field_simp [(hs i).ne']
    calc S.form x x = S.form x γ - S.form x (fun i => S.form γ γ * β i / s i) := by
          simp only [x, map_sub]
      _ = 0 := by rw [h1, h3, sub_self]
  intro i
  rw [key]
  exact div_nonneg (mul_nonneg hγ.le (Int.cast_nonneg (R := ℝ) (hpos i))) (hs i).le

end IsCompactFrame

end LieStrata
