import Canon.Lemmas.LinearAlgebra.TensorContraction
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.PrimitiveElements
import Canon.Lemmas.Lie.TensorCabling
import Canon.Lemmas.Lie.TensorSplit
import Canon.Lie.InvariantTensor
import Mathlib.Algebra.Lie.Killing
import Mathlib.RingTheory.Flat.Basic

/-!
# Invariant tensors of `U(L) ⊗ U(L)` that are primitive in a factor

Let `L` be a Lie algebra over a field of characteristic zero that embeds in its enveloping
algebra `U(L)`.  An element `ρ` of `U(L) ⊗ U(L)` that is invariant, symmetric and primitive in
the second factor, `(id ⊗ Δ)(ρ) = ρ₁₂ + ρ₁₃`, is `s₁₂` for a symmetric invariant tensor `s` of
`L ⊗ L`.

Every contraction of `ρ` with a linear form in the first factor is a primitive element of
`U(L)`, hence an element of `L` (`UniversalEnvelopingAlgebra.mem_range_ι_of_comul_eq`); by
symmetry the same holds for the contractions in the second factor, so `ρ` lies in the image of
`L ⊗ L` (`TensorProduct.mem_range_map_of_forall_dual`), on which `s ↦ s₁₂` is injective.

## Main definitions

* `UniversalEnvelopingAlgebra.ofPair`, `UniversalEnvelopingAlgebra.toPair`: the mutually inverse
  identifications of `U(g) ⊗ U(g)` with the tensor power of `U(g)` indexed by `Fin 2`.

## Main statements

* `UniversalEnvelopingAlgebra.legPair_injective`: `s ↦ s₁₂` is injective on `L ⊗ L`.
* `UniversalEnvelopingAlgebra.exists_isSymmInvariantTensor_legPair_eq`: the statement above.
* `UniversalEnvelopingAlgebra.ι_injective_of_isKilling`: a finite-dimensional Lie algebra with
  nondegenerate Killing form embeds in its enveloping algebra (its adjoint representation is
  faithful), and `UniversalEnvelopingAlgebra.exists_isSymmInvariantTensor_legPair_eq_of_isKilling`:
  the statement above for such a Lie algebra.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

section Pair

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The linear map from `U(g) ⊗ U(g)` to the tensor power of `U(g)` indexed by `Fin 2` that
sends `a ⊗ b` to the product of `a` in the factor `0` and `b` in the factor `1`. -/
noncomputable def ofPair :
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g →ₗ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂
    (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toLinearMap
    (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toLinearMap)

/-- The value of `ofPair` on a pure tensor. -/
theorem ofPair_tmul (a b : UniversalEnvelopingAlgebra k g) :
    ofPair k g (a ⊗ₜ[k] b) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 b := by
  simp [ofPair]

/-- The linear map from the tensor power of `U(g)` indexed by `Fin 2` to `U(g) ⊗ U(g)` that
sends the pure tensor of `a` and `b` to `a ⊗ b`. -/
noncomputable def toPair :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 2
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).compLinearMap
      ![(Algebra.TensorProduct.includeLeft : UniversalEnvelopingAlgebra k g →ₐ[k]
          UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g).toLinearMap,
        (Algebra.TensorProduct.includeRight : UniversalEnvelopingAlgebra k g →ₐ[k]
          UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g).toLinearMap])

/-- The value of `toPair` on a pure tensor. -/
theorem toPair_tprod (t : Fin 2 → UniversalEnvelopingAlgebra k g) :
    toPair k g (PiTensorProduct.tprod k t) = t 0 ⊗ₜ[k] t 1 := by
  simp [toPair, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

/-- `toPair` is a left inverse of `ofPair`. -/
theorem toPair_ofPair
    (τ : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    toPair k g (ofPair k g τ) = τ := by
  induction τ using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b =>
    have h := tprod_eq_single_mul_single k g ![a, b]
    rw [ofPair_tmul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← h, toPair_tprod]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `toPair` is a right inverse of `ofPair`. -/
theorem ofPair_toPair (ρ : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    ofPair k g (toPair k g ρ) = ρ := by
  induction ρ using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [map_smul, map_smul, toPair_tprod, ofPair_tmul, ← tprod_eq_single_mul_single]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The exchange of the two factors, in terms of `U(g) ⊗ U(g)`. -/
theorem pull_swap_ofPair
    (τ : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (ofPair k g τ) =
      ofPair k g (TensorProduct.comm k _ _ τ) := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h0 : (Finset.univ.filter fun i : Fin 2 =>
        (![some 1, some 0] : Fin 2 → Option (Fin 2)) i = some 0) = {1} := by decide
    have h1 : (Finset.univ.filter fun i : Fin 2 =>
        (![some 1, some 0] : Fin 2 → Option (Fin 2)) i = some 1) = {0} := by decide
    rw [ofPair_tmul, map_mul, pull_single, pull_single, h0, h1, lift_legSumOn_singleton,
      lift_legSumOn_singleton, TensorProduct.comm_tmul, ofPair_tmul]
    exact (single_commute k g 2 (i := 1) (j := 0) (by decide) a b).eq
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- A homomorphism from `U(g)` to the tensor cube given on `g` by a sum of placements is the
composite of a homomorphism to the tensor square and the inclusion of the last two factors, as
soon as they agree on `g`. -/
theorem lift_legSumOn_eq_legs_comp (S : Finset (Fin 3))
    (P : UniversalEnvelopingAlgebra k g →ₐ[k] ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (h : ∀ x : g, ∑ i ∈ S, legι k g 3 i x = legs k g (Fin.succEmb 2) (P (ι k x))) :
    lift k (legSumOn k g (Fin 3) S) = (legs k g (Fin.succEmb 2)).comp P := by
  refine hom_ext (R := k) (L := g) ?_
  ext x
  change lift k (legSumOn k g (Fin 3) S) (ι k x) = legs k g (Fin.succEmb 2) (P (ι k x))
  rw [lift_ι_apply, legSumOn_apply, ← h]
  rfl

/-- A cabling map from the tensor square to the tensor cube that keeps the first factor and
applies a homomorphism `P` to the second one, in terms of `U(g) ⊗ U(g)`. -/
theorem pull_ofPair_eq_lift (f : Fin 3 → Option (Fin 2))
    (P : UniversalEnvelopingAlgebra k g →ₐ[k] ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (h0 : (Finset.univ.filter fun i : Fin 3 => f i = some 0) = {0})
    (h1 : ∀ x : g, ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => f i = some 1), legι k g 3 i x =
      legs k g (Fin.succEmb 2) (P (ι k x)))
    (τ : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    pull k g f (ofPair k g τ) =
      Algebra.TensorProduct.lift
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0)
        (legs k g (Fin.succEmb 2)) (commute_single_zero_legs_succ k g)
        (P.toLinearMap.lTensor _ τ) := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [ofPair_tmul, map_mul, pull_single, pull_single, h0, lift_legSumOn_singleton,
      lift_legSumOn_eq_legs_comp k g _ P h1, AlgHom.comp_apply, LinearMap.lTensor_tmul,
      Algebra.TensorProduct.lift_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

end Pair

section Primitive

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

attribute [local instance] LieRing.ofAssociativeRing

/-- Placing a two-tensor of `L` in the two factors of the tensor square of `U(L)`, in terms of
`U(L) ⊗ U(L)`. -/
theorem legPair_eq_ofPair_map (s : L ⊗[K] L) :
    legPair K L 2 0 1 s = ofPair K L (TensorProduct.map
      (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap
      (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [legPair_tmul, TensorProduct.map_tmul, ofPair_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- If `L` embeds in `U(L)`, the placement of two-tensors of `L` in the tensor square of
`U(L)` is injective. -/
theorem legPair_injective (hι : Function.Injective (ι K : L → UniversalEnvelopingAlgebra K L)) :
    Function.Injective (legPair K L 2 0 1) := by
  intro s₁ s₂ h
  rw [legPair_eq_ofPair_map, legPair_eq_ofPair_map] at h
  have h2 := congrArg (toPair K L) h
  rw [toPair_ofPair, toPair_ofPair] at h2
  exact TensorProduct.map_injective_of_flat_flat _ _ hι hι h2

/-- Over a field of characteristic zero, if `L` embeds in `U(L)`, an invariant symmetric element
of `U(L) ⊗ U(L)` that is primitive in the second factor is `s₁₂` for a symmetric invariant
tensor `s` of `L`. -/
theorem exists_isSymmInvariantTensor_legPair_eq [CharZero K]
    (hι : Function.Injective (ι K : L → UniversalEnvelopingAlgebra K L))
    {ρ : ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L} (hρ : ρ ∈ invariants K L 2)
    (hsymm : pull K L (![some 1, some 0] : Fin 2 → Option (Fin 2)) ρ = ρ)
    (hprim : pull K L (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) ρ =
      pull K L (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) ρ +
        pull K L (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) ρ) :
    ∃ s : L ⊗[K] L, LieAlgebra.IsSymmInvariantTensor K s ∧ legPair K L 2 0 1 s = ρ := by
  have hρτ : ofPair K L (toPair K L ρ) = ρ := ofPair_toPair K L ρ
  generalize toPair K L ρ = τ at hρτ
  -- `τ` is symmetric
  have hτsymm : TensorProduct.comm K _ _ τ = τ := by
    have h := pull_swap_ofPair K L τ
    rw [hρτ, hsymm, ← hρτ] at h
    have h2 := congrArg (toPair K L) h
    rw [toPair_ofPair, toPair_ofPair] at h2
    exact h2.symm
  -- `τ` is primitive in the second factor
  have hP : (comul K L).toLinearMap.lTensor _ τ =
      (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K L) 0).toLinearMap.lTensor _ τ +
        (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K L) 1).toLinearMap.lTensor _ τ := by
    have h := hprim
    rw [← hρτ,
      pull_ofPair_eq_lift K L _ (comul K L) (by decide) (fun x => by
        have hS : (Finset.univ.filter fun i : Fin 3 =>
            (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) i = some 1) = {1, 2} := by
          decide
        rw [hS, Finset.sum_pair (by decide), comul_apply_ι, map_add, legs_apply_legι,
          legs_apply_legι]
        rfl),
      pull_ofPair_eq_lift K L _ (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K L) 0) (by decide) (fun x => by
        have hS : (Finset.univ.filter fun i : Fin 3 =>
            (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) i = some 1) = {1} := by
          decide
        rw [hS, Finset.sum_singleton, legs_singleAlgHom]
        rfl),
      pull_ofPair_eq_lift K L _ (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K L) 1) (by decide) (fun x => by
        have hS : (Finset.univ.filter fun i : Fin 3 =>
            (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) i = some 1) = {2} := by
          decide
        rw [hS, Finset.sum_singleton, legs_singleAlgHom]
        rfl), ← map_add] at h
    exact (bijective_lift_single_zero_legs_succ K L).injective h
  -- the contractions of `τ` in the first factor are primitive
  have nat : ∀ (φ : Module.Dual K (UniversalEnvelopingAlgebra K L))
      (P : UniversalEnvelopingAlgebra K L →ₗ[K] ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L)
      (σ : UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L),
      TensorProduct.lid K _ (φ.rTensor _ (P.lTensor _ σ)) =
        P (TensorProduct.lid K _ (φ.rTensor _ σ)) := by
    intro φ P σ
    induction σ using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁ : ∀ φ : Module.Dual K (UniversalEnvelopingAlgebra K L),
      TensorProduct.lid K _ (φ.rTensor _ τ) ∈
        LinearMap.range (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap := by
    intro φ
    have h := congrArg (fun σ => TensorProduct.lid K _ (φ.rTensor _ σ)) hP
    simp only [map_add, nat] at h
    obtain ⟨y, hy⟩ := mem_range_ι_of_comul_eq K L h
    exact ⟨y, hy⟩
  have h₂ : ∀ ψ : Module.Dual K (UniversalEnvelopingAlgebra K L),
      TensorProduct.rid K _ (ψ.lTensor _ τ) ∈
        LinearMap.range (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap := by
    intro ψ
    have e : ∀ σ : UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L,
        TensorProduct.rid K _ (ψ.lTensor _ σ) =
          TensorProduct.lid K _ (ψ.rTensor _ (TensorProduct.comm K _ _ σ)) := by
      intro σ
      induction σ using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [e, hτsymm]
    exact h₁ ψ
  obtain ⟨s, hs⟩ := TensorProduct.mem_range_map_of_forall_dual _ _ hι τ h₁ h₂
  have hsρ : legPair K L 2 0 1 s = ρ := by rw [legPair_eq_ofPair_map, hs, hρτ]
  refine ⟨s, ⟨?_, fun x => ?_⟩, hsρ⟩
  · apply legPair_injective K L hι
    have h : legs K L (Equiv.swap (0 : Fin 2) 1).toEmbedding =
        pull K L (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
      legs_eq_pull K L _ _ (by decide)
    have h2 := legs_apply_legPair K L (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 1 s
    rw [h, hsρ, hsymm] at h2
    rw [← legPair_comm K L 2 (i := 0) (j := 1) (by decide) s, hsρ]
    exact h2.symm
  · apply legPair_injective K L hι
    rw [map_zero, ← diag_mul_legPair_sub, hsρ, sub_eq_zero]
    rw [invariants, Subalgebra.mem_centralizer_iff] at hρ
    exact hρ _ ⟨x, rfl⟩

end Primitive

section Injective

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- A Lie algebra whose adjoint representation is faithful embeds in its enveloping algebra. -/
theorem ι_injective_of_ker_ad_eq_bot (h : (LieAlgebra.ad k g).ker = ⊥) :
    Function.Injective (ι k : g → UniversalEnvelopingAlgebra k g) := by
  intro x y hxy
  have h1 := congrArg (lift k (LieAlgebra.ad k g)) hxy
  rw [lift_ι_apply, lift_ι_apply] at h1
  have h2 : x - y ∈ (LieAlgebra.ad k g).ker := by
    rw [LieHom.mem_ker, map_sub, h1, sub_self]
  rw [h] at h2
  exact sub_eq_zero.mp ((LieSubmodule.mem_bot _).mp h2)

end Injective

section Killing

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
  [Module.Finite K L] [LieAlgebra.IsKilling K L]

/-- A finite-dimensional Lie algebra with nondegenerate Killing form embeds in its enveloping
algebra. -/
theorem ι_injective_of_isKilling :
    Function.Injective (ι K : L → UniversalEnvelopingAlgebra K L) :=
  ι_injective_of_ker_ad_eq_bot K L (LieAlgebra.ad_ker_eq_bot_of_hasTrivialRadical K L)

/-- For a finite-dimensional Lie algebra `L` with nondegenerate Killing form over a field of
characteristic zero, an invariant symmetric element of `U(L) ⊗ U(L)` that is primitive in the
second factor is `s₁₂` for a symmetric invariant tensor `s` of `L`. -/
theorem exists_isSymmInvariantTensor_legPair_eq_of_isKilling [CharZero K]
    {ρ : ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L} (hρ : ρ ∈ invariants K L 2)
    (hsymm : pull K L (![some 1, some 0] : Fin 2 → Option (Fin 2)) ρ = ρ)
    (hprim : pull K L (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) ρ =
      pull K L (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) ρ +
        pull K L (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) ρ) :
    ∃ s : L ⊗[K] L, LieAlgebra.IsSymmInvariantTensor K s ∧ legPair K L 2 0 1 s = ρ :=
  exists_isSymmInvariantTensor_legPair_eq K L (ι_injective_of_isKilling K L) hρ hsymm hprim

end Killing

end UniversalEnvelopingAlgebra
