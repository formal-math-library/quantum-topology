/-
Irreducible matrices over an extension of the ground field.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.IrreducibleBlocks
import Canon.Lemmas.RingTheory.SimpleModuleBaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Irreducible blocks over an extension of the ground field

Operators over an algebraically closed field without a common invariant subspace generate all
operators, so they have none over an extension of the field.

## Main results

* `Module.End.adjoin_eq_top_of_irreducible`: Burnside's theorem.
* `Matrix.eq_bot_or_eq_top_of_irreducible`: extensions of the ground field.
-/

noncomputable section

open Matrix

universe u

/-- **Burnside's theorem**: operators without a common invariant subspace generate all operators. -/
theorem Module.End.adjoin_eq_top_of_irreducible {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {S : Set (Module.End k V)}
    (hS : ∀ U : Submodule k V, (∀ s ∈ S, ∀ u ∈ U, s u ∈ U) → U = ⊥ ∨ U = ⊤) :
    Algebra.adjoin k S = ⊤ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact eq_top_iff.2 fun f _ ↦ Subsingleton.elim 0 f ▸ zero_mem _
  have : IsSimpleModule (Algebra.adjoin k S) V :=
    { eq_bot_or_eq_top := fun U ↦ by
        have h := hS (U.restrictScalars k) fun s hs u hu ↦
          U.smul_mem ⟨s, Algebra.subset_adjoin hs⟩ hu
        simpa using h }
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨a, ha⟩ := IsSimpleModule.exists_smul_eq_of_end_eq_smul (A := Algebra.adjoin k S)
    (fun φ ↦ by
      obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 φ
      exact ⟨c, fun m ↦ (LinearMap.congr_fun hc m).symm⟩) g
  exact (LinearMap.ext ha : (a : Module.End k V) = g) ▸ a.2

/-- **Irreducible matrices over an extension**: matrices over an algebraically closed field without
a common invariant subspace have none over an extension of the field. -/
theorem Matrix.eq_bot_or_eq_top_of_irreducible {k ι : Type*} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] {S : Set (Matrix ι ι k)}
    (hS : ∀ U : Submodule k (ι → k), (∀ M ∈ S, ∀ u ∈ U, u ᵥ* M ∈ U) → U = ⊥ ∨ U = ⊤)
    {K : Type*} [Field K] [Algebra k K] {W : Submodule K (ι → K)}
    (hW : ∀ M ∈ S, ∀ w ∈ W, w ᵥ* M.map (algebraMap k K) ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let φ : Module.End k (ι → k) →ₐ[k] Matrix ι ι K :=
    (Algebra.ofId k K).mapMatrix.comp LinearMap.toMatrixAlgEquiv'.toAlgHom
  let B : Subalgebra k (Module.End k (ι → k)) :=
    { carrier := {f | ∀ w ∈ W, φ f *ᵥ w ∈ W}
      mul_mem' := fun {f g} hf hg w hw ↦ by
        rw [map_mul, ← mulVec_mulVec]
        exact hf _ (hg w hw)
      add_mem' := fun {f g} hf hg w hw ↦ by
        rw [map_add, add_mulVec]
        exact add_mem (hf w hw) (hg w hw)
      algebraMap_mem' := fun r w hw ↦ by
        rw [φ.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
        exact W.smul_of_tower_mem r hw }
  have hφ (M : Matrix ι ι k) : φ (toLin' M) = M.map (algebraMap k K) :=
    congrArg (fun N : Matrix ι ι k ↦ N.map (algebraMap k K)) (LinearMap.toMatrix'_toLin' M)
  have hB : B = ⊤ := by
    refine top_le_iff.1 ((Module.End.adjoin_eq_top_of_irreducible
      (S := (fun M ↦ toLin' Mᵀ) '' S) fun U hU ↦ hS U fun M hM u hu ↦ ?_).ge.trans
        (Algebra.adjoin_le ?_))
    · have h := hU _ ⟨M, hM, rfl⟩ u hu
      rwa [toLin'_apply, mulVec_transpose] at h
    · rintro _ ⟨M, hM, rfl⟩ w hw
      rw [hφ, transpose_map, mulVec_transpose]
      exact hW M hM w hw
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have h : φ (toLin' (single j i 1)) *ᵥ w ∈ W := (hB ▸ Algebra.mem_top : _ ∈ B) w hw
  rw [hφ, map_single, map_one, single_mulVec_eq, one_mul] at h
  rw [Pi.basisFun_apply]
  exact (W.smul_mem_iff hi).1 h

namespace BundleQuotient.BlockRepresentation

open HopfAlgebra (PointDerivation)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (V : BlockRepresentation k H)

variable {V} in
/-- Vectors that are extended by zero vanish outside the block. -/
theorem extendByZero_eq_zero {R : Type*} [Field R] {b : ℕ} (u : {i // V.block i = b} → R)
    {i : Fin V.n} (hi : V.block i ≠ b) : Function.ExtendByZero.linearMap R Subtype.val u i = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hi (ha ▸ a.2)

variable {V} in
/-- Vectors supported in a block are extended by zero. -/
theorem extendByZero_eq {R : Type*} [Field R] {b : ℕ} {u : Fin V.n → R}
    (hu : ∀ i, V.block i ≠ b → u i = 0) :
    Function.ExtendByZero.linearMap R Subtype.val (fun i : {i // V.block i = b} ↦ u i) = u := by
  funext i
  by_cases hi : V.block i = b
  · have h : Function.ExtendByZero.linearMap R Subtype.val (fun i : {i // V.block i = b} ↦ u i)
        (⟨i, hi⟩ : {i // V.block i = b}).1 = u i :=
      Subtype.val_injective.extend_apply (fun i : {i // V.block i = b} ↦ u i) 0 ⟨i, hi⟩
    exact h
  · rw [extendByZero_eq_zero _ hi, hu i hi]

/-- The derivatives of the coefficients act on a block. -/
theorem sum_extendByZero_mul {K : Type*} [Field K] [Algebra k K] (b : ℕ)
    (ξ : PointDerivation k H) (u : {i // V.block i = b} → K) :
    (fun j ↦ ∑ i, Function.ExtendByZero.linearMap K Subtype.val u i *
      algebraMap k K (PointDerivation.toForm k H ξ (V.c i j))) =
        Function.ExtendByZero.linearMap K Subtype.val (u ᵥ* (of fun i j : {i // V.block i = b} ↦
          PointDerivation.toForm k H ξ (V.c i j)).map (algebraMap k K)) := by
  have hu (i : {i // V.block i = b}) : Function.ExtendByZero.linearMap K Subtype.val u i.1 = u i :=
    Subtype.val_injective.extend_apply u 0 i
  rw [← extendByZero_eq (V := V) (u := fun j ↦ ∑ i, Function.ExtendByZero.linearMap K Subtype.val
    u i * algebraMap k K (PointDerivation.toForm k H ξ (V.c i j))) (b := b) fun j hj ↦
      Finset.sum_eq_zero fun i _ ↦ ?_]
  · congr 1
    funext j
    rw [← Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun i : {i // V.block i = b} ↦ u i * algebraMap k K (PointDerivation.toForm k H ξ (V.c i j)))
      _ (fun i hi ↦ by rw [extendByZero_eq_zero u (by simpa using hi), zero_mul])
      fun i ↦ by rw [hu]]
    rfl
  · by_cases hi : V.block i = b
    · rw [V.eq_zero_of_block_ne i j fun h ↦ hj (h ▸ hi), map_zero, map_zero, mul_zero]
    · rw [extendByZero_eq_zero u hi, zero_mul]

variable {V}

/-- **Irreducible blocks over an extension of the ground field.** -/
theorem IsIrreducible.eq_bot_or_forall_mem_extension [IsAlgClosed k] (hV : V.IsIrreducible) (b : ℕ)
    {K : Type*} [Field K] [Algebra k K] (W : Submodule K (Fin V.n → K))
    (hWb : ∀ u ∈ W, ∀ i, V.block i ≠ b → u i = 0)
    (hW : ∀ ξ, ∀ u ∈ W, (fun j ↦ ∑ i, u i *
      algebraMap k K (PointDerivation.toForm k H ξ (V.c i j))) ∈ W) :
    W = ⊥ ∨ ∀ u : Fin V.n → K, (∀ i, V.block i ≠ b → u i = 0) → u ∈ W := by
  have hinj : Function.Injective (Function.ExtendByZero.linearMap k
      (Subtype.val : {i // V.block i = b} → Fin V.n)) :=
    Function.extend_injective Subtype.val_injective (0 : Fin V.n → k)
  refine (Matrix.eq_bot_or_eq_top_of_irreducible (S := Set.range fun ξ ↦
    of fun i j : {i // V.block i = b} ↦ PointDerivation.toForm k H ξ (V.c i j))
    (W := W.comap (Function.ExtendByZero.linearMap K Subtype.val)) (fun U hU ↦ ?_) ?_).imp
      (fun h ↦ ?_) fun h u hu ↦ ?_
  · refine (hV.eq_bot_or_forall_mem b (U.map (Function.ExtendByZero.linearMap k Subtype.val))
      ?_ ?_).imp (fun h ↦ ?_) fun h ↦ ?_
    · rintro _ ⟨u, -, rfl⟩ i hi
      exact extendByZero_eq_zero u hi
    · rintro ξ _ ⟨u, hu, rfl⟩
      have h := V.sum_extendByZero_mul b ξ u
      rw [Algebra.algebraMap_self] at h
      exact h ▸ Submodule.mem_map_of_mem (hU _ ⟨ξ, rfl⟩ u hu)
    · exact Submodule.map_injective_of_injective hinj (h.trans (Submodule.map_bot _).symm)
    · refine eq_top_iff.2 fun u _ ↦ ?_
      obtain ⟨v, hv, h'⟩ := h (Function.ExtendByZero.linearMap k Subtype.val u)
        fun i hi ↦ extendByZero_eq_zero u hi
      exact hinj h' ▸ hv
  · rintro _ ⟨ξ, rfl⟩ w hw
    rw [Submodule.mem_comap, ← sum_extendByZero_mul]
    exact hW ξ _ hw
  · refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
    have hu' := extendByZero_eq (hWb u hu)
    rw [← hu', (Submodule.eq_bot_iff _).1 h (fun i : {i // V.block i = b} ↦ u i)
      (by rwa [Submodule.mem_comap, hu']), map_zero]
  · rw [← extendByZero_eq hu]
    exact (h ▸ Submodule.mem_top : _ ∈ W.comap (Function.ExtendByZero.linearMap K Subtype.val))

end BundleQuotient.BlockRepresentation
