/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/CartanExists.lean
  Copyright (c) 2024 Johan Commelin. Authors: Johan Commelin
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Regular semisimple elements

In a semisimple Lie algebra the centraliser of an element whose generalised centraliser has the
dimension of the rank is a Cartan subalgebra.  For a principal `sl₂`-triple `(e, h, f)` the elements
`h` and `e + f` are of this kind.

## Main results

* `FurtherTheory.GinzburgKazhdan.isRegular_add_of_isSl2Triple`: the element `e + f` is regular.
* `FurtherTheory.GinzburgKazhdan.exists_forall_lie_eq_smul_of_isRegular`: its eigenvectors separate.
-/

open Module LieAlgebra LieSubalgebra

namespace FurtherTheory.GinzburgKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Automorphisms preserve regular elements. -/
theorem isRegular_lieEquiv (φ : L ≃ₗ⁅K⁆ L) {x : L} (hx : IsRegular K x) : IsRegular K (φ x) := by
  rw [isRegular_iff_natTrailingDegree_charpoly_eq_rank] at hx ⊢
  rw [← hx, ← LinearEquiv.charpoly_conj φ.toLinearEquiv (ad K L x)]
  congr 2
  ext y
  have h : φ.toLieHom (φ.toLinearEquiv.symm y) = y := φ.toLinearEquiv.apply_symm_apply y
  change ⁅φ x, y⁆ = φ.toLieHom ⁅x, φ.toLinearEquiv.symm y⁆
  rw [LieHom.map_lie, h]
  rfl

variable [CharZero K]

/-- Exponentials of nilpotent elements preserve regular elements. -/
theorem isRegular_exp {n x y : L} (hn : IsNilpotent (ad K L n)) (hx : IsRegular K x)
    (h3 : ⁅n, ⁅n, ⁅n, x⁆⁆⁆ = 0) (hy : y = x + ⁅n, x⁆ + (2 : K)⁻¹ • ⁅n, ⁅n, x⁆⁆) :
    IsRegular K y := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  let _ : LieAlgebra ℚ L := { lie_smul := fun t a b ↦ lie_smul (algebraMap ℚ K t) a b }
  have hD : IsNilpotent (LieDerivation.ad K L n).toLinearMap := by
    rwa [LieDerivation.coe_ad_apply_eq_ad_apply]
  convert isRegular_lieEquiv (LieDerivation.exp _ hD) hx
  rw [LieDerivation.exp_map_apply, hy]
  have h := IsNilpotent.exp_smul_eq_sum (A := Module.End K L) (a := ad K L n) (m := x) (k := 3)
    (by simpa [pow_succ] using h3) hn
  rw [LieDerivation.coe_ad_apply_eq_ad_apply]
  refine Eq.trans ?_ h.symm
  have h2 : ((2 : ℕ).factorial : ℚ)⁻¹ • ⁅n, ⁅n, x⁆⁆ = (2 : K)⁻¹ • ⁅n, ⁅n, x⁆⁆ := by
    change algebraMap ℚ K ((2 : ℕ).factorial : ℚ)⁻¹ • ⁅n, ⁅n, x⁆⁆ = _
    simp
  rw [← h2]
  simp [Finset.sum_range_succ, pow_succ]

/-- The neutral element of a principal triple is regular. -/
theorem isRegular_of_isSl2Triple [IsAlgClosed K] {e h f : L} (t : IsSl2Triple h e f)
    (he : finrank K (LinearMap.ker (ad K L e)) = rank K L) : IsRegular K h := by
  have hef : ⁅e, f⁆ = h := t.lie_e_f
  have hss : (ad K L h).IsSemisimple := by
    rw [← hef]
    exact LanglandsSpectral.isSemisimple_ad_lie (by rw [hef, t.lie_h_e_smul K])
      (by rw [hef, t.lie_lie_smul_f K]) (isNilpotent_ad_of_isSl2Triple t)
  rw [isRegular_iff_finrank_engel_eq_rank]
  refine le_antisymm ?_ (rank_le_finrank_engel K h)
  have h1 : (engel K h).toSubmodule = (ad K L h).eigenspace 0 :=
    hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0
  have h2 := HopfAlgebra.finrank_eigenspace_zero_add_one_le (K := K) (M := L) t
  calc finrank K (engel K h) = finrank K ((ad K L h).eigenspace 0) := by rw [← h1]; rfl
    _ ≤ _ := (Nat.le_add_right _ _).trans h2
    _ = _ := he

/-- The sum of the nilpotent elements of a principal triple is regular. -/
theorem isRegular_add_of_isSl2Triple [IsAlgClosed K] {e h f : L} (t : IsSl2Triple h e f)
    (he : finrank K (LinearMap.ker (ad K L e)) = rank K L) : IsRegular K (e + f) := by
  have hef : ⁅f, e⁆ = -h := by rw [← lie_skew, t.lie_e_f]
  have heh : ⁅e, h⁆ = -((2 : K) • e) := by rw [← lie_skew, t.lie_h_e_smul K]
  have hfh : ⁅f, h⁆ = (2 : K) • f := by rw [← lie_skew, t.lie_lie_smul_f K, neg_neg]
  have h1 : IsRegular K (h + e) := by
    refine isRegular_exp (n := -((2 : K)⁻¹ • e)) ?_ (isRegular_of_isSl2Triple t he) ?_ ?_
    · rw [map_neg, map_smul]
      exact ((isNilpotent_ad_of_isSl2Triple t).smul _).neg
    · simp [heh]
    · simp [heh]
  refine isRegular_exp (isNilpotent_ad_of_isSl2Triple t.symm) h1 ?_ ?_
  · simp [hfh, hef]
  · simp [hfh, hef]
    module

/-- The generalised centraliser of a regular element is a Cartan subalgebra. -/
theorem isCartanSubalgebra_engel_of_isRegular {x : L} (hx : IsRegular K x) :
    IsCartanSubalgebra (engel K x) := by
  have : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine ⟨isNilpotent_of_forall_le_engel _ fun y hy ↦ ?_, normalizer_engel _ _⟩
  set Ex : {engel K z | z ∈ engel K x} := ⟨engel K x, x, self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨engel K y, y, hy, rfl⟩
  refine engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp
    inferInstance)) (engel K x) Ex le_rfl ?_
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices finrank K (engel K x) ≤ finrank K (engel K y) by
    suffices engel K y = engel K x from this.ge
    exact toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hyx this)
  rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  exact rank_le_finrank_engel K y

variable [IsKilling K L]

/-- The centraliser of a regular element is its generalised centraliser. -/
theorem mem_engel_iff_lie_eq_zero {x : L} (hx : IsRegular K x) {y : L} :
    y ∈ engel K x ↔ ⁅x, y⁆ = 0 := by
  have := isCartanSubalgebra_engel_of_isRegular hx
  refine ⟨fun hy ↦ ?_, fun hy ↦ (mem_engel_iff K x y).2 ⟨1, by simpa using hy⟩⟩
  have h := trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel K x⟩ ⟨y, hy⟩
  exact congrArg Subtype.val h

/-- An element that commutes with a regular element and is not zero has a non-zero eigenvalue at
a common eigenvector of the centraliser of the regular element. -/
theorem exists_forall_lie_eq_smul_of_isRegular [IsAlgClosed K] {x : L} (hx : IsRegular K x) {y : L}
    (hy : ⁅x, y⁆ = 0) (hy0 : y ≠ 0) :
    ∃ (v : L) (ν : L → K), v ≠ 0 ∧ (∀ z, ⁅x, z⁆ = 0 → ⁅z, v⁆ = ν z • v) ∧ ν y ≠ 0 := by
  classical
  have := isCartanSubalgebra_engel_of_isRegular hx
  let H := engel K x
  have hyH : y ∈ H := (mem_engel_iff_lie_eq_zero hx).2 hy
  obtain ⟨α, hα⟩ : ∃ α : LieModule.Weight K H L, α ⟨y, hyH⟩ ≠ 0 := by
    by_contra! h
    have : (⟨y, hyH⟩ : H) ∈ ⨅ α : LieModule.Weight K H L, α.ker :=
      (Submodule.mem_iInf _).2 fun α ↦ h α
    rw [IsKilling.iInf_ker_weight_eq_bot, Submodule.mem_bot] at this
    exact hy0 (congrArg Subtype.val this)
  obtain ⟨v, hv0, hv⟩ := LieModule.exists_forall_lie_eq_smul K H L α
  refine ⟨v, fun z ↦ if hz : z ∈ H then α ⟨z, hz⟩ else 0, hv0, fun z hz ↦ ?_, ?_⟩
  · have hzH : z ∈ H := (mem_engel_iff_lie_eq_zero hx).2 hz
    simpa [hzH] using hv ⟨z, hzH⟩
  · simpa [hyH] using hα

end FurtherTheory.GinzburgKazhdan
