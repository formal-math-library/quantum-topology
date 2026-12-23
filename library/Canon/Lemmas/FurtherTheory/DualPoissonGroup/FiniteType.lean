/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Basis/Basic.lean
  Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash
-/
/-
The invariant form of a standard r-matrix and the linear part of the standard bracket.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.BracketValue
import Canon.Lemmas.QuantumGroup.DualPoissonGroupUnique
import Mathlib.Tactic.Module

/-!
# The standard r-matrix and the linear part of the standard bracket

Let `C` be of finite type and `r₂₁` a standard r-matrix.  The invariant element `r + r₂₁` inverts an
invariant form `B`.  For this form the map `R z = (B z ⊗ 1) r₂₁` is `0` on `𝔫₊`, a half on `𝔥` and
`1` on `𝔫₋`, so it solves the modified Yang–Baxter equation, and the linear part at the unit of the
standard bracket of `r` is the bracket of the Lie algebra.

* `FurtherTheory.DualPoissonFiniteType.standard_iff`: the standard brackets by the flip `r₂₁`.
* `FurtherTheory.DualPoissonFiniteType.exists_inverse_form`: the invariant form.
* `FurtherTheory.DualPoissonFiniteType.linear_part`: the linear part.
-/

noncomputable section

open TensorProduct CartanMatrix CartanMatrix.DualPoissonUnique QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.DualPoissonFiniteType

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

section Iff

omit [Fintype I] in
/-- A tensor that gives the values of a Poisson bracket on the coefficients of one factor may be
replaced there by minus its flip. -/
theorem lift_neg_comm {A : Matrix I I ℤ} (P : PoissonAlgebra ℂ (dualGroupFunctions A)) (s : Fin 2)
    {z : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A}
    (h : ∀ φ x ψ y p, (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
        ⟨_, dualGroupCoefficient_mem A s ψ y⟩ : dualGroup A → ℂ) p =
      TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A p s)
        (dualGroupComponent A p s) φ ψ x y) z)
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (x : Matrix.ToLieAlgebra ℂ A)
    (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (y : Matrix.ToLieAlgebra ℂ A)
    (p : dualGroup A) :
    TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A p s)
        (dualGroupComponent A p s) φ ψ x y) (-TensorProduct.comm ℂ _ _ z) =
      TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A p s)
        (dualGroupComponent A p s) φ ψ x y) z := by
  have hanti : ∀ u v, P.bracket u v = -P.bracket v u := fun u v => by
    have h := P.bracket_self (u + v)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have e := congrArg (fun f : dualGroupFunctions A => (f : dualGroup A → ℂ) p)
    (hanti ⟨_, dualGroupCoefficient_mem A s φ x⟩ ⟨_, dualGroupCoefficient_mem A s ψ y⟩)
  rw [h, NegMemClass.coe_neg, Pi.neg_apply, h] at e
  rw [e]
  generalize z = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [invariantFieldPairing, mul_comm]
  | add u v hu hv => simp only [map_add, neg_add] at hu hv ⊢; rw [hu, hv]

omit [Fintype I] in
/-- A nonzero multiple of a standard r-matrix is a standard r-matrix. -/
theorem standard_smul {A : Matrix I I ℤ}
    {r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A} (hr : IsStandardRMatrix A r)
    {t : ℂ} (ht : t ≠ 0) : IsStandardRMatrix A (t • r) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hr
  refine ⟨?_, Submodule.smul_mem _ t h4⟩
  rw [map_smul, ← smul_add]
  refine ⟨by rw [map_smul, h1], fun x => by rw [lie_smul, h2 x, smul_zero], ?_⟩
  have e : (fun ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) =>
      TensorProduct.lid ℂ _ (ξ.rTensor _ (t • (r + TensorProduct.comm ℂ _ _ r)))) =
      (fun z => t • z) ∘ fun ξ =>
        TensorProduct.lid ℂ _ (ξ.rTensor _ (r + TensorProduct.comm ℂ _ _ r)) :=
    funext fun ξ => by simp
  rw [e]
  exact (LinearEquiv.smulOfUnit (R := ℂ) (M := Matrix.ToLieAlgebra ℂ A)
    (Units.mk0 t ht)).bijective.comp h3

omit [Fintype I] in
/-- Minus a standard r-matrix is a standard r-matrix. -/
theorem standard_neg {A : Matrix I I ℤ}
    {r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A} (hr : IsStandardRMatrix A r) :
    IsStandardRMatrix A (-r) := by
  rw [← neg_one_smul ℂ]
  exact standard_smul hr (neg_ne_zero.2 one_ne_zero)

omit [Fintype I] in
/-- The values of a Poisson bracket on the coefficients by the tensor `-r₂₁`: they are those of `r`,
with `-r₂₁` in its place for the second factor against the first. -/
theorem value_iff {A : Matrix I I ℤ} (P : PoissonAlgebra ℂ (dualGroupFunctions A))
    (r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) :
    (∀ s φ x s' ψ y, (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
        ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ : dualGroup A → ℂ) =
      standardBracketValue A (-TensorProduct.comm ℂ _ _ r) s φ x s' ψ y) ↔
      ∀ s φ x s' ψ y p, (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
          ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ : dualGroup A → ℂ) p =
        TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A p s)
            (dualGroupComponent A p s') φ ψ x y)
          (if s = 1 ∧ s' = 0 then -TensorProduct.comm ℂ _ _ r else r) := by
  refine ⟨fun h s φ x s' ψ y p => ?_, fun h s φ x s' ψ y => funext fun p => ?_⟩
  · rw [h, standardBracketValue]
    fin_cases s <;> fin_cases s'
    · simpa using (lift_neg_comm P 0 (fun φ x ψ y p => congrFun (h 0 φ x 0 ψ y) p) φ x ψ y p).symm
    · simp
    · simp
    · simpa using (lift_neg_comm P 1 (fun φ x ψ y p => congrFun (h 1 φ x 1 ψ y) p) φ x ψ y p).symm
  · rw [h, standardBracketValue]
    fin_cases s <;> fin_cases s'
    · simpa using (lift_neg_comm P 0 (fun φ x ψ y p => h 0 φ x 0 ψ y p) φ x ψ y p).symm
    · simp
    · simp
    · simpa using (lift_neg_comm P 1 (fun φ x ψ y p => h 1 φ x 1 ψ y p) φ x ψ y p).symm

omit [Fintype I] in
/-- The standard structures by the tensors `r` in `𝔫₊ ⊗ 𝔫₋`, with `-r₂₁` for the second factor
against the first. -/
theorem standard_iff (P : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)) :
    HasStandardValues C.cartan P ↔
      ∃ r, IsStandardRMatrix C.cartan r ∧ ∀ s φ x s' ψ y p,
        (P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
            ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ : dualGroup C.cartan → ℂ) p =
          TensorProduct.lift (invariantFieldPairing C.cartan (dualGroupComponent C.cartan p s)
              (dualGroupComponent C.cartan p s') φ ψ x y)
            (if s = 1 ∧ s' = 0 then -TensorProduct.comm ℂ _ _ r else r) := by
  have hσ : Function.Surjective fun r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan => -TensorProduct.comm ℂ _ _ r :=
    fun r => ⟨-TensorProduct.comm ℂ _ _ r, by simp⟩
  refine hσ.exists.trans (exists_congr fun r => and_congr ?_ (value_iff P r))
  rw [map_neg, TensorProduct.comm_comm]
  exact ⟨fun h => neg_neg r ▸ standard_neg h, standard_neg⟩

end Iff

omit [Fintype I] in
/-- A nondegenerate invariant symmetric element is the inverse of an invariant symmetric form. -/
theorem exists_form_of_pairing
    {K : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hK : LieAlgebra.IsInvariantPairing ℂ K) :
    ∃ B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧ Function.Surjective B ∧
        ∀ z, contract (B z) K = z := by
  let f : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) →ₗ[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan :=
    { toFun := fun ξ => contract ξ K
      map_add' := fun ξ η => by simp [contract, LinearMap.rTensor_add]
      map_smul' := fun c ξ => by simp [contract, LinearMap.rTensor_smul] }
  let e := LinearEquiv.ofBijective f hK.2.2
  have hf : ∀ x, contract (e.symm x) K = x := fun x => e.apply_symm_apply x
  have hswap : ∀ ξ η : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      η (contract ξ K) = ξ (contract η K) := fun ξ η => by
    have key : ∀ t, η (contract ξ t) = ξ (contract η (TensorProduct.comm ℂ _ _ t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [contract_tmul, mul_comm]
      | add p q hp hq => simp only [map_add, hp, hq]
    rw [key, hK.1]
  have hsymm : ∀ x y, e.symm x y = e.symm y x := fun x y => by
    conv_lhs => rw [← hf y]
    rw [hswap, hf]
  refine ⟨e.symm.toLinearMap, hsymm, fun x y z => ?_, e.symm.surjective, hf⟩
  have h : e.symm ⁅y, x⁆ = -(e.symm x ∘ₗ LieAlgebra.ad ℂ _ y) := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = f _
    rw [map_neg]
    change _ = -contract _ K
    rw [contract_comp_ad hK.2.1, neg_neg, hf]
  change e.symm ⁅x, y⁆ z = e.symm x ⁅y, z⁆
  rw [← lie_skew, map_neg, h]
  simp

omit [Fintype I] in
/-- The invariant element `r + r₂₁` of a standard r-matrix is the inverse of an invariant symmetric
form. -/
theorem exists_inverse_form
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r)) :
    ∃ B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧ Function.Surjective B ∧
        ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z := by
  have h := hr.1
  rw [comm_comm, add_comm] at h
  exact exists_form_of_pairing h

variable (hC : C.IsFiniteType)
  {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
  {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}

include hC in
/-- The form pairs two sums of heights to zero when no two of the heights are opposite. -/
theorem form_eq_zero_sums
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) {S T : Set ℤ}
    (h : ∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ heightSum C S) (hy : y ∈ heightSum C T) : B x y = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem a u hu =>
    refine form_eq_zero_heightSum hC (fun x y z => ?_) hu hy (h _ a.2)
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hi]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]

omit [Fintype I] in
/-- Brackets with the Cartan span keep each nilradical. -/
theorem lie_cartan_mem {h x : Matrix.ToLieAlgebra ℂ C.cartan} (hh : h ∈ cartanSpan C.cartan) :
    (x ∈ posNilradical C.cartan → ⁅h, x⁆ ∈ posNilradical C.cartan) ∧
      (x ∈ negNilradical C.cartan → ⁅h, x⁆ ∈ negNilradical C.cartan) := by
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    constructor <;> intro hx <;> induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      simp only [serre_lie_H_E, serre_lie_H_F]
      first
        | exact zsmul_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self i)) _
        | exact neg_mem (zsmul_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self i)) _)
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact SMulMemClass.smul_mem c hu
    | lie u v hu' hv' hu hv =>
      rw [leibniz_lie]
      exact add_mem (LieSubalgebra.lie_mem _ hu hv') (LieSubalgebra.lie_mem _ hu' hv)
  | zero => simp
  | add u v _ _ hu hv =>
    exact ⟨fun hx => by rw [add_lie]; exact add_mem (hu.1 hx) (hv.1 hx),
      fun hx => by rw [add_lie]; exact add_mem (hu.2 hx) (hv.2 hx)⟩
  | smul c u _ hu =>
    exact ⟨fun hx => by rw [smul_lie]; exact SMulMemClass.smul_mem c (hu.1 hx),
      fun hx => by rw [smul_lie]; exact SMulMemClass.smul_mem c (hu.2 hx)⟩

omit [Fintype I] in
/-- The Cartan span is abelian. -/
theorem lie_cartan_cartan {h h' : Matrix.ToLieAlgebra ℂ C.cartan} (hh : h ∈ cartanSpan C.cartan)
    (hh' : h' ∈ cartanSpan C.cartan) : ⁅h, h'⁆ = 0 := by
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    induction hh' using Submodule.span_induction with
    | mem b hb => obtain ⟨j, rfl⟩ := hb; exact serre_lie_H_H _ i j
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul c u _ hu => rw [lie_smul, hu, smul_zero]
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
  | smul c u _ hu => rw [smul_lie, hu, smul_zero]

omit [Fintype I] in
/-- A bracket of a simple root vector with the opposite nilradical lies in it plus `𝔥`. -/
theorem lie_simple_mem (i : I) {x : Matrix.ToLieAlgebra ℂ C.cartan} :
    (x ∈ negNilradical C.cartan →
        ⁅serreE C.cartan i, x⁆ ∈ cartanSpan C.cartan ⊔ (negNilradical C.cartan).toSubmodule) ∧
      (x ∈ posNilradical C.cartan →
        ⁅serreF C.cartan i, x⁆ ∈ cartanSpan C.cartan ⊔ (posNilradical C.cartan).toSubmodule) := by
  constructor <;> intro hx <;> induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine Submodule.mem_sup_left ?_
    first
      | rw [serre_lie_E_F]
      | rw [← lie_skew, serre_lie_E_F]
    split_ifs
    · first
        | exact Submodule.subset_span (Set.mem_range_self _)
        | exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self _))
    · simp
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul c u _ hu => rw [lie_smul]; exact SMulMemClass.smul_mem c hu
  | lie u v hu' hv' hu hv =>
    rw [leibniz_lie]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.1 hv
    rw [← hab, ← hab', add_lie, lie_add]
    refine Submodule.mem_sup_right ?_
    refine add_mem (add_mem ?_ (LieSubalgebra.lie_mem _ hb hv'))
      (add_mem ?_ (LieSubalgebra.lie_mem _ hu' hb'))
    · first
        | exact (lie_cartan_mem ha).1 hv'
        | exact (lie_cartan_mem ha).2 hv'
    · rw [← lie_skew]
      refine neg_mem ?_
      first
        | exact (lie_cartan_mem ha').1 hu'
        | exact (lie_cartan_mem ha').2 hu'

omit [Fintype I] in
/-- The two nilradicals and the Cartan span make up the Lie algebra. -/
theorem exists_decomposition (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ p ∈ posNilradical C.cartan, ∃ h ∈ cartanSpan C.cartan, ∃ m ∈ negNilradical C.cartan,
      p + h + m = x := by
  set W := (posNilradical C.cartan).toSubmodule ⊔ cartanSpan C.cartan ⊔
    (negNilradical C.cartan).toSubmodule with hW
  have hp : ∀ {z}, z ∈ posNilradical C.cartan → z ∈ W := fun h =>
    Submodule.mem_sup_left (Submodule.mem_sup_left h)
  have hh : ∀ {z}, z ∈ cartanSpan C.cartan → z ∈ W := fun h =>
    Submodule.mem_sup_left (Submodule.mem_sup_right h)
  have hm : ∀ {z}, z ∈ negNilradical C.cartan → z ∈ W := fun h => Submodule.mem_sup_right h
  have hE : ∀ i, serreE C.cartan i ∈ posNilradical C.cartan := fun i =>
    LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  have hF : ∀ i, serreF C.cartan i ∈ negNilradical C.cartan := fun i =>
    LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  have hH : ∀ i, serreH C.cartan i ∈ cartanSpan C.cartan := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  have hsplit : ∀ (g : Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ p ∈ posNilradical C.cartan, ⁅g, p⁆ ∈ W) → (∀ h ∈ cartanSpan C.cartan, ⁅g, h⁆ ∈ W) →
        (∀ m ∈ negNilradical C.cartan, ⁅g, m⁆ ∈ W) → ∀ w ∈ W, ⁅g, w⁆ ∈ W := by
    intro g g1 g2 g3 w hw
    obtain ⟨a, ha, m, hm', rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨p, hp', h, hh', rfl⟩ := Submodule.mem_sup.1 ha
    rw [lie_add, lie_add]
    exact add_mem (add_mem (g1 p hp') (g2 h hh')) (g3 m hm')
  have hsup : ∀ {z}, z ∈ cartanSpan C.cartan ⊔ (negNilradical C.cartan).toSubmodule → z ∈ W :=
    fun h => (sup_le_sup_right le_sup_right _ : _ ≤ W) h
  have hsup' : ∀ {z}, z ∈ cartanSpan C.cartan ⊔ (posNilradical C.cartan).toSubmodule → z ∈ W :=
    fun h => (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_left) : _ ≤ W) h
  have htop : W = ⊤ := serre_eq_top_of_lie_mem C.cartan W (fun i => hh (hH i))
    (fun i => hp (hE i)) (fun i => hm (hF i))
    (fun i => hsplit _ (fun p h => hp ((lie_cartan_mem (hH i)).1 h))
      (fun h' h => by rw [lie_cartan_cartan (hH i) h]; exact zero_mem _)
      fun m h => hm ((lie_cartan_mem (hH i)).2 h))
    (fun i => hsplit _ (fun p h => hp (LieSubalgebra.lie_mem _ (hE i) h))
      (fun h' h => by rw [← lie_skew]; exact neg_mem (hp ((lie_cartan_mem h).1 (hE i))))
      fun m h => hsup ((lie_simple_mem i).1 h))
    (fun i => hsplit _ (fun p h => hsup' ((lie_simple_mem i).2 h))
      (fun h' h => by rw [← lie_skew]; exact neg_mem (hm ((lie_cartan_mem h).2 (hF i))))
      fun m h => hm (LieSubalgebra.lie_mem _ (hF i) h))
  have hx : x ∈ W := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, m, hm', rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨p, hp', h, hh', rfl⟩ := Submodule.mem_sup.1 ha
  exact ⟨p, hp', h, hh', m, hm', rfl⟩

include hC in
/-- An invariant form pairs `E i` with `F j` to zero for `i ≠ j`. -/
theorem form_serreE_serreF (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) {i j : I} (hij : i ≠ j) :
    B (serreE C.cartan i) (serreF C.cartan j) = 0 := by
  have hk : ∀ k, ((C.cartan k i : ℂ) - C.cartan k j) *
      B (serreE C.cartan i) (serreF C.cartan j) = 0 := by
    intro k
    have h := hi (serreE C.cartan i) (serreH C.cartan k) (serreF C.cartan j)
    rw [← lie_skew, serre_lie_H_E, serre_lie_H_F, ← Int.cast_smul_eq_zsmul ℂ,
      ← Int.cast_smul_eq_zsmul ℂ] at h
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination -h
  by_contra hne
  refine C.index_ne_zero hC (Matrix.det_zero_of_column_eq hij fun k => ?_)
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 (hk k)).resolve_right hne)

/-- The map `R` of a tensor and a form, `z ↦ (B z ⊗ 1) r₂₁`. -/
def halfMap (r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
    (B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :
    Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) where
  toFun z := contract (B z) (TensorProduct.comm ℂ _ _ r)
  map_add' _ _ := by simp [contract, LinearMap.rTensor_add]
  map_smul' _ _ := by simp [contract, LinearMap.rTensor_smul]

include hC in
/-- The map `R` is `0` on `𝔫₊`, a half on `𝔥` and `1` on `𝔫₋`. -/
theorem halfMap_values (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z)
    (z : Matrix.ToLieAlgebra ℂ C.cartan) :
    (z ∈ posNilradical C.cartan → halfMap r B z = 0) ∧
      (z ∈ cartanSpan C.cartan → halfMap r B z = (2 : ℂ)⁻¹ • z) ∧
      (z ∈ negNilradical C.cartan → halfMap r B z = z) := by
  change (z ∈ posNilradical C.cartan → contract (B z) (TensorProduct.comm ℂ _ _ r) = 0) ∧ _
  have hW := hr.2
  generalize hWdef : TensorProduct.comm ℂ _ _ r = W at hW
  have hz := hc z
  rw [hWdef, map_add] at hz
  have hr' : r = TensorProduct.comm ℂ _ _ W := by rw [← hWdef, comm_comm]
  have hzero : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) →
      ∀ {x y}, x ∈ heightSum C S → y ∈ heightSum C T → B x y = 0 := fun {S T} h {x y} hx hy =>
    form_eq_zero_sums hC hi h hx hy
  have h0 : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
  have key : ∀ (L : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x ∈ posNilradical C.cartan, ∀ y ∈ negNilradical C.cartan, L (x ⊗ₜ y) = 0) →
      (∀ x ∈ cartanSpan C.cartan, ∀ y ∈ cartanSpan C.cartan, L (x ⊗ₜ y + y ⊗ₜ x) = 0) →
      L W = 0 := by
    intro L h1 h2
    refine LinearMap.mem_ker.1 ((sup_le ?_ ?_ : _ ≤ LinearMap.ker L) hW) <;>
      rw [Submodule.span_le]
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h1 x hx y hy
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h2 x hx y hy
  refine ⟨fun hp => ?_, fun hh => ?_, fun hm => ?_⟩
  · have hp' := pos_mem C hp
    refine key (contract (B z)) (fun x hx y _ => ?_) fun x hx y hy => ?_
    · rw [contract_tmul, hzero (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => by omega) hp'
        (pos_mem C hx), zero_smul]
    · have e : ∀ {u}, u ∈ cartanSpan C.cartan → B z u = 0 := fun hu =>
        hzero (fun a (ha : 1 ≤ a) b (hb : b = 0) => by omega) hp' (h0 hu)
      simp [contract_tmul, e hx, e hy]
  · have e := key (contract (B z) ∘ₗ (LinearMap.id - (TensorProduct.comm ℂ
        (Matrix.ToLieAlgebra ℂ C.cartan) (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap))
      (fun x hx y hy => by
        simp [contract_tmul,
          hzero (fun a (ha : a = 0) b (hb : 1 ≤ b) => by omega) (h0 hh) (pos_mem C hx),
          hzero (fun a (ha : a = 0) b (hb : b ≤ -1) => by omega) (h0 hh) (neg_mem_heightSum C hy)])
      fun x _ y _ => by simp [add_comm]
    change contract (B z) (TensorProduct.comm ℂ _ _ r) = _
    rw [hWdef]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      LinearEquiv.coe_toLinearMap, map_sub, ← hr', sub_eq_zero] at e
    rw [← e, ← two_smul ℂ] at hz
    exact (inv_smul_smul₀ (two_ne_zero' ℂ) _).symm.trans (congrArg _ hz)
  · have hm' := neg_mem_heightSum C hm
    have e := key (contract (B z) ∘ₗ (TensorProduct.comm ℂ
        (Matrix.ToLieAlgebra ℂ C.cartan) (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap)
      (fun x hx y hy => by
        simp [contract_tmul, hzero (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => by omega) hm'
          (neg_mem_heightSum C hy)])
      fun x hx y hy => by
        have e : ∀ {u}, u ∈ cartanSpan C.cartan → B z u = 0 := fun hu =>
          hzero (fun a (ha : a ≤ -1) b (hb : b = 0) => by omega) hm' (h0 hu)
        simp [contract_tmul, e hx, e hy]
    change contract (B z) (TensorProduct.comm ℂ _ _ r) = _
    rw [hWdef]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hr'] at e
    rwa [e, zero_add] at hz

include hC in
/-- The modified Yang–Baxter equation `R [R x, y] + R [x, R y] = R [x, y] + [R x, R y]`. -/
theorem halfMap_lie (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z)
    (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    halfMap r B ⁅halfMap r B x, y⁆ + halfMap r B ⁅x, halfMap r B y⁆ =
      halfMap r B ⁅x, y⁆ + ⁅halfMap r B x, halfMap r B y⁆ := by
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition x
  obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := exists_decomposition y
  have V := halfMap_values hC hr hi hc
  have e1 := (V _).1 (LieSubalgebra.lie_mem _ hp hp')
  have e2 := (V _).1 ((lie_cartan_mem hh).1 hp')
  have e3 : halfMap r B ⁅p, h'⁆ = 0 := by
    rw [← lie_skew, map_neg, (V _).1 ((lie_cartan_mem hh').1 hp), neg_zero]
  have e4 := (V _).2.2 (LieSubalgebra.lie_mem _ hm hm')
  have e5 := (V _).2.2 ((lie_cartan_mem hh).2 hm')
  have e6 : halfMap r B ⁅m, h'⁆ = ⁅m, h'⁆ := by
    rw [← lie_skew, map_neg, (V _).2.2 ((lie_cartan_mem hh').2 hm)]
  have e7 := lie_cartan_cartan hh hh'
  simp only [map_add, add_lie, lie_add, smul_lie, lie_smul, map_smul, (V p).1 hp, (V p').1 hp',
    (V h).2.1 hh, (V h').2.1 hh', (V m).2.2 hm, (V m').2.2 hm', e1, e2, e3, e4, e5, e6, e7,
    zero_lie, lie_zero, map_zero]
  module

include hC in
/-- The linear part of the standard bracket at the unit is the Lie bracket: a tangent vector
`(x₊ + η, x₋ - η)` is the functional `z ↦ B (x₊ - x₋ + 2η) z`. -/
theorem linear_part (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (hs : ∀ x y, B x y = B y x)
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hB : Function.Surjective B)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z)
    (s : Fin 2) (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (x : Matrix.ToLieAlgebra ℂ C.cartan) (s' : Fin 2)
    (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (y : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ z z' : Matrix.ToLieAlgebra ℂ C.cartan, ∀ p ∈ posNilradical C.cartan,
      ∀ η ∈ cartanSpan C.cartan, ∀ m ∈ negNilradical C.cartan,
        let ξ : Fin 2 → Matrix.ToLieAlgebra ℂ C.cartan := ![p + η, m - η]
        let t := if s = 0 ∧ s' = 1 then -TensorProduct.comm ℂ _ _ r else r
        φ ⁅ξ s, x⁆ = B (p - m + (2 : ℂ) • η) z ∧
          ψ ⁅ξ s', y⁆ = B (p - m + (2 : ℂ) • η) z' ∧
          TensorProduct.lift (invariantFieldPairing C.cartan
              (1 + LieAlgebra.ad ℂ _ (ξ s)) 1 φ ψ x y) t +
            TensorProduct.lift (invariantFieldPairing C.cartan
              1 (1 + LieAlgebra.ad ℂ _ (ξ s')) φ ψ x y) t =
            B (p - m + (2 : ℂ) • η) ⁅z, z'⁆ := by
  set R := halfMap r B with hR
  have grad : ∀ (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) x,
      ∃ w, ∀ a, B a w = φ ⁅a, x⁆ := fun φ x => by
    obtain ⟨w, hw⟩ := hB
      (φ ∘ₗ (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap.flip x)
    exact ⟨w, fun a => by rw [hs, hw]; rfl⟩
  obtain ⟨w, hw⟩ := grad φ x
  obtain ⟨w', hw'⟩ := grad ψ y
  let T : Fin 2 → Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := ![R, R - 1]
  refine ⟨T s w, T s' w', fun p hp η hη m hm => ?_⟩
  set d := p - m + (2 : ℂ) • η with hd
  -- the adjoint of `R`
  have hswap : ∀ a b t, B b (contract (B a) t) =
      B a (contract (B b) (TensorProduct.comm ℂ _ _ t)) := fun a b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [contract_tmul, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hadj : ∀ a b, B (R a) b = B a b - B a (R b) := fun a b => by
    have h := congrArg (B b) (hc a)
    rw [map_add, map_add, hswap a b r] at h
    rw [hs (R a), hs a b]
    exact eq_sub_of_add_eq' h
  have V := halfMap_values hC hr hi hc
  have hRd : R d = -m + η := by
    simp only [hd, hR, map_add, map_sub, map_smul, (V p).1 hp, (V m).2.2 hm, (V η).2.1 hη]
    module
  have hξ : ∀ (i : Fin 2) u, B ((![p + η, m - η] : Fin 2 → _) i) u = B d (T i u) := fun i u => by
    have h := hadj d u
    rw [hRd] at h
    fin_cases i
    · have e : p + η = d - (-m + η) := by rw [hd]; module
      simp only [T, Fin.zero_eta, Matrix.cons_val_zero]
      rw [e, map_sub, LinearMap.sub_apply, h]
      ring
    · have e : m - η = -(-m + η) := by module
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e, map_neg, LinearMap.neg_apply, h]
      simp only [T, Matrix.cons_val_one, Matrix.cons_val_zero, LinearMap.sub_apply,
        Module.End.one_apply, map_sub]
      ring
  refine ⟨by rw [← hw]; exact hξ s w, by rw [← hw']; exact hξ s' w', ?_⟩
  have e : ∀ a η u : Matrix.ToLieAlgebra ℂ C.cartan, B ⁅η, u⁆ a = B ⁅a, η⁆ u :=
    fun a η u => by rw [hs, hi]
  have first : ∀ (ξ ξ' : Matrix.ToLieAlgebra ℂ C.cartan)
      (t : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan),
      TensorProduct.lift (invariantFieldPairing C.cartan (1 + LieAlgebra.ad ℂ _ ξ) 1 φ ψ x y) t +
          TensorProduct.lift
            (invariantFieldPairing C.cartan 1 (1 + LieAlgebra.ad ℂ _ ξ') φ ψ x y) t =
        B w' (contract (B ⁅ξ, w⁆) t) + B ⁅ξ', w'⁆ (contract (B w) t) := fun ξ ξ' t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [contract_tmul, map_smul, smul_eq_mul]
      rw [e a ξ w, e b ξ' w', hs w a, hs w' b, hw, hw, hw', hw']
      simp [invariantFieldPairing, lie_lie]
      ring
    | add u v hu hv => simp only [map_add]; linear_combination hu + hv
  have hcyc : ∀ ξ u v : Matrix.ToLieAlgebra ℂ C.cartan, B u ⁅ξ, v⁆ = B ξ ⁅v, u⁆ := fun ξ u v => by
    rw [hs, hi]
  have hyb := halfMap_lie hC hr hi hc w w'
  rw [← hR] at hyb
  rw [first]
  have hcase : ∀ q : Matrix.ToLieAlgebra ℂ C.cartan, contract (B q) (-TensorProduct.comm ℂ _ _ r) =
      -R q := fun q => by rw [map_neg]; rfl
  rcases em (s = 0 ∧ s' = 1) with hh | hh
  · obtain ⟨rfl, rfl⟩ := hh
    rw [if_pos ⟨rfl, rfl⟩, hcase, hcase, map_neg (B w'), map_neg (B ⁅_, w'⁆), hs w' (R _), hadj,
      hi, hi, hi, hξ, hξ, hξ, ← map_sub (B d), ← map_neg (B d), ← map_neg (B d), ← map_add (B d)]
    refine congrArg (B d) ?_
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply,
      Module.End.one_apply, lie_sub]
    rw [← lie_skew w' (R w)]
    simp only [map_neg]
    linear_combination (norm := module) hyb
  · rw [if_neg hh, hswap _ w' r, hswap w _ r]
    change B _ (R w') + B w (R _) = _
    rw [hi, hs w (R _), hadj, hi, hi, hξ, hξ, hξ, ← map_sub (B d), ← map_add (B d)]
    refine congrArg (B d) ?_
    rw [← lie_skew w' w, ← lie_skew w' (R w), map_neg, map_neg]
    fin_cases s <;> fin_cases s' <;>
      first
      | exact absurd ⟨rfl, rfl⟩ hh
      | simp only [T, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          LinearMap.sub_apply, Module.End.one_apply, lie_sub, sub_lie]
        linear_combination (norm := module) hyb

end FurtherTheory.DualPoissonFiniteType

end
