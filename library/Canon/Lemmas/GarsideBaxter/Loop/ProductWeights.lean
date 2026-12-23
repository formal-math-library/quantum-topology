/-
Weight spaces of finite-dimensional subspaces of an algebra that an adjoint action preserves.
-/
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.GarsideBaxter.Loop.RootPair
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Weight spaces of stable subspaces and of their products

A finite-dimensional subspace stable under the operators of a string at each node has weight
spaces of the same dimension at all weights of an orbit of simple reflections, and the product
of two subspaces stable under an adjoint action is stable. So two products of one weight are
proportional as soon as a weight of its orbit has a weight space of dimension at most one.

## Main statements

* `GarsideBaxter.finrank_inf_weight_foldr`.
* `GarsideBaxter.iSup_inf_le_of_le`.
* `GarsideBaxter.adRaise_mem_mul`, `GarsideBaxter.adLower_mem_mul`.
-/

open Module QuantumGroup
open _root_.QuantumAffine

namespace GarsideBaxter

section Strings

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K V : Type*} [Field K]
  [AddCommGroup V] [Module K V] {v : I → Kˣ} {W : (I → ℤ) → Submodule K V} {E F : I → End K V}

/-- In a finite-dimensional stable subspace the weights of one orbit of simple reflections have
weight spaces of the same dimension. -/
theorem finrank_inf_weight_foldr
    (hind : iSupIndep W) (hraise : ∀ i μ, ∀ y ∈ W μ, E i y ∈ W (μ + Pi.single i 1))
    (hlower : ∀ i μ, ∀ y ∈ W μ, F i y ∈ W (μ - Pi.single i 1))
    (hcomm : ∀ i μ, ∀ y ∈ W μ, E i (F i y) - F i (E i y) = qInt (v i) (C.toWeight μ i) • y)
    (hv : ∀ i, ¬ IsOfFinOrder (v i)) (M : Submodule K V) [FiniteDimensional K M]
    (hE : ∀ i, ∀ y ∈ M, E i y ∈ M) (hF : ∀ i, ∀ y ∈ M, F i y ∈ M) (w : List I) (μ : I → ℤ) :
    finrank K ↥(M ⊓ W (w.foldr C.rootReflection μ)) = finrank K ↥(M ⊓ W μ) := by
  set W' : (I → ℤ) → Submodule K M := fun ν => (W ν).comap M.subtype with hW'
  have hrank : ∀ ν, finrank K (W' ν) = finrank K ↥(M ⊓ W ν) := fun ν => by
    change finrank K ↥((W ν).comap M.subtype) = _
    rw [(Submodule.equivMapOfInjective M.subtype M.injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype]
  have hind' : iSupIndep W' := by
    intro ν
    rw [Submodule.disjoint_def]
    intro y hy hy'
    refine M.injective_subtype (Submodule.disjoint_def.1 (hind ν) _ hy ?_)
    have hy'' := Submodule.mem_map_of_mem (f := M.subtype) hy'
    simp only [Submodule.map_iSup] at hy''
    exact (iSup₂_mono fun a _ => Submodule.map_comap_le _ _) hy''
  -- in finite dimension the operators are nilpotent on weight vectors
  have hnil : ∀ (T : End K M) (i : I) (s : ℤ), s ≠ 0 →
      (∀ ν, ∀ y ∈ W' ν, T y ∈ W' (ν + s • Pi.single i 1)) →
      ∀ ν, ∀ y ∈ W' ν, ∃ n, (T ^ n) y = 0 := fun T i s hs hT ν y hy => by
    refine exists_pow_eq_zero_of_iSupIndep hind'
      (c := fun n : ℕ => ν + ((n : ℤ) * s) • Pi.single i 1) (fun a b hab => ?_) fun n => ?_
    · have := congrFun hab i
      simpa [hs] using this
    · induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', End.mul_apply, Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc]
        exact hT _ _ ih
  induction w with
  | nil => rfl
  | cons i w ih =>
    have S' : WeightString (v i) W' (Pi.single i 1) (corootHom C i) ((E i).restrict (hE i))
        ((F i).restrict (hF i)) :=
      { indep := hind'
        ev_root := by rw [corootHom_apply, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
        raise_mem := fun ν y hy => hraise i ν y hy
        lower_mem := fun ν y hy => hlower i ν y hy
        comm := fun ν y hy => Subtype.ext (hcomm i ν y hy)
        raise_nilpotent := hnil _ i 1 one_ne_zero fun ν y hy => by
          rw [one_smul]; exact hraise i ν y hy
        lower_nilpotent := hnil _ i (-1) (by norm_num) fun ν y hy => by
          rw [neg_one_smul, ← sub_eq_add_neg]; exact hlower i ν y hy }
    have h := S'.finrank_reflect (hv i) (w.foldr C.rootReflection μ)
    rw [hrank, hrank, corootHom_apply] at h
    rw [List.foldr_cons, ← ih, ← h]
    rfl

end Strings

/-- A sum of subspaces of given weights meets a weight space in the summands of that weight. -/
theorem iSup_inf_le_of_le {K V P ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : P → Submodule K V} (hW : iSupIndep W) {Q : ι → Submodule K V} (f : ι → P)
    (hQ : ∀ a, Q a ≤ W (f a)) (p : P) :
    (⨆ a, Q a) ⊓ W p ≤ ⨆ (a) (_ : f a = p), Q a := by
  rintro x ⟨hx, hxp⟩
  have hle : ⨆ a, Q a ≤ (⨆ (a) (_ : f a = p), Q a) ⊔ ⨆ (r) (_ : r ≠ p), W r := by
    refine iSup_le fun a => ?_
    by_cases ha : f a = p
    · exact le_sup_of_le_left (le_iSup₂ (f := fun a (_ : f a = p) => Q a) a ha)
    · exact le_sup_of_le_right ((hQ a).trans (le_iSup₂ (f := fun r (_ : r ≠ p) => W r) (f a) ha))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  have hyp : y ∈ W p := (iSup₂_le fun a ha => ha ▸ hQ a :
    (⨆ (a) (_ : f a = p), Q a) ≤ W p) hy
  have hz0 : z = 0 :=
    Submodule.disjoint_def.1 (hW p) z ((Submodule.add_mem_iff_right _ hyp).1 hxp) hz
  rwa [hz0, add_zero]

section Products

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The product of two subspaces stable under the raising adjoint operator and a conjugation is
stable under the raising operator. -/
theorem adRaise_mem_mul (e : A) (k : Aˣ) {M N : Submodule ℂ A}
    (hM : ∀ y ∈ M, adRaise e k y ∈ M) (hN : ∀ y ∈ N, adRaise e k y ∈ N)
    (hk : ∀ y ∈ N, (k : A) * y * (k⁻¹ : Aˣ) ∈ N) {y : A} (hy : y ∈ M * N) :
    adRaise e k y ∈ M * N := by
  induction hy using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [Borel.adRaise_mul]
    exact add_mem (Submodule.mul_mem_mul (hM a ha) (hk b hb)) (Submodule.mul_mem_mul ha (hN b hb))
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- The product of two subspaces stable under the lowering adjoint operator and a conjugation is
stable under the lowering operator. -/
theorem adLower_mem_mul (f : A) (k : Aˣ) {M N : Submodule ℂ A}
    (hM : ∀ y ∈ M, adLower f k y ∈ M) (hN : ∀ y ∈ N, adLower f k y ∈ N)
    (hk : ∀ y ∈ M, ((k⁻¹ : Aˣ) : A) * y * k ∈ M) {y : A} (hy : y ∈ M * N) :
    adLower f k y ∈ M * N := by
  induction hy using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [Borel.adLower_mul]
    exact add_mem (Submodule.mul_mem_mul (hM a ha) hb) (Submodule.mul_mem_mul (hk a ha) (hN b hb))
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

end Products

end GarsideBaxter
