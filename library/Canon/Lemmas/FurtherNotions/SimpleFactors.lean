/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# The simple factors as ideals

A decomposition of the simple roots of a semisimple Lie algebra into indecomposable Cartan data,
orthogonal to each other, is its decomposition into simple ideals.

## Main definitions

* `FurtherNotions.SimpleFactors.rootSpan`: the span of the simple roots of a factor.

## Main results

* `FurtherNotions.SimpleFactors.exists_equiv_isAtom`: **the factors are the simple ideals.**
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup KTheory.ConjugationTwisting

namespace FurtherNotions.SimpleFactors

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} {I : J → Type*}
  [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- A root outside an invariant space of weights has a coroot that vanishes on this space. -/
theorem apply_coroot_eq_zero {q : Submodule ℂ (Dual ℂ H)}
    (hq : q ∈ (rootSystem H).invtRootSubmodule) {α : H.root} (hα : (rootSystem H).root α ∉ q)
    {x : Dual ℂ H} (hx : x ∈ q) : x ((rootSystem H).coroot α) = 0 := by
  by_contra h
  refine hα ((q.smul_mem_iff h).1 ?_)
  have h1 := (End.mem_invtSubmodule _).1 (RootPairing.mem_invtRootSubmodule_iff _ |>.1 hq α) hx
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, RootPairing.reflection_apply] at h1
  have h2 := q.sub_mem hx h1
  rw [sub_sub_cancel] at h2
  exact h2

/-- The span of the simple roots of one factor. -/
def rootSpan (e : (Σ j, I j) ≃ ↥b.support) (j : J) : Submodule ℂ (Dual ℂ H) :=
  Submodule.span ℂ (Set.range fun i => (rootSystem H).root (e ⟨j, i⟩ : H.root))

/-- The span of a factor is invariant under the Weyl group. -/
theorem rootSpan_mem (hd : IsFactorDecomposition H b C e) (j : J) :
    rootSpan e j ∈ (rootSystem H).invtRootSubmodule := by
  rw [RootPairing.mem_invtRootSubmodule_iff, ← b.forall_mem_support_invtSubmodule_iff]
  intro α hα
  obtain ⟨⟨j', i'⟩, h⟩ := e.surjective ⟨α, hα⟩
  obtain rfl : (e ⟨j', i'⟩ : H.root) = α := congrArg Subtype.val h
  refine (End.mem_invtSubmodule _).2 fun x hx => ?_
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, RootPairing.reflection_apply]
  refine (rootSpan e j).sub_mem hx ?_
  rcases eq_or_ne j' j with rfl | hne
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  · have h0 : (rootSystem H).coroot' (e ⟨j', i'⟩ : H.root) x = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hd.pairing_eq_zero j' j i' i hne
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

omit [∀ j, Fintype (I j)] in
/-- A simple root is in the span of a factor when it belongs to it. -/
theorem root_mem_rootSpan_iff (j : J) (x : Σ j, I j) :
    (rootSystem H).root (e x : H.root) ∈ rootSpan e j ↔ x.1 = j := by
  constructor
  · intro h
    have hli := b.linearIndepOn_root.linearIndependent
    by_contra hne
    refine hli.notMem_span_image (s := {y | (e.symm y).1 = j}) (x := e x) (by simpa using hne) ?_
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i, rfl⟩
    exact ⟨e ⟨j, i⟩, by simp, rfl⟩
  · rintro rfl
    exact Submodule.subset_span ⟨x.2, rfl⟩

/-- An invariant space of weights with one simple root of a factor contains them all. -/
theorem rootSpan_le (hd : IsFactorDecomposition H b C e) {q : Submodule ℂ (Dual ℂ H)}
    (hq : q ∈ (rootSystem H).invtRootSubmodule) {j : J} {i : I j}
    (hi : (rootSystem H).root (e ⟨j, i⟩ : H.root) ∈ q) : rootSpan e j ≤ q := by
  classical
  let S : Finset (I j) :=
    Finset.univ.filter fun i => (rootSystem H).root (e ⟨j, i⟩ : H.root) ∈ q
  have hS : S = Finset.univ := (hd.isIndecomposable j).2 S
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩ fun i hi l hl => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
      have h2 : (rootSystem H).pairing (e ⟨j, l⟩ : H.root) (e ⟨j, i⟩ : H.root) = 0 :=
        (rootSystem H).pairing_eq_zero_iff.1 (apply_coroot_eq_zero hq hl hi)
      rw [hd.pairing_eq] at h2
      exact_mod_cast h2
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have h : i ∈ S := hS.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.1 h).2

/-- An invariant space of weights that is not zero contains the span of a factor. -/
theorem exists_rootSpan_le (hd : IsFactorDecomposition H b C e) {q : Submodule ℂ (Dual ℂ H)}
    (hq : q ∈ (rootSystem H).invtRootSubmodule) (h0 : q ≠ ⊥) : ∃ j, rootSpan e j ≤ q := by
  by_contra! h
  refine h0 ((Submodule.eq_bot_iff q).2 fun x hx => LinearMap.ext fun y => ?_)
  have hy : y ∈ (rootSystem H).corootSpan ℂ := by
    rw [show (rootSystem H).corootSpan ℂ = ⊤ from RootPairing.IsRootSystem.span_coroot_eq_top]
    exact Submodule.mem_top
  rw [← b.span_coroot_support] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, hα, rfl⟩ := hy
    obtain ⟨⟨j, i⟩, h1⟩ := e.surjective ⟨α, hα⟩
    obtain rfl : (e ⟨j, i⟩ : H.root) = α := congrArg Subtype.val h1
    exact apply_coroot_eq_zero hq (fun hi => h j (rootSpan_le hd hq hi)) hx
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, map_add]
  | smul a y _ hy => rw [map_smul, hy, map_smul]

/-- The span of one factor lies in that of no other one. -/
theorem eq_of_rootSpan_le (hd : IsFactorDecomposition H b C e) {j j' : J}
    (h : rootSpan e j ≤ rootSpan e j') : j = j' := by
  obtain ⟨i⟩ := (hd.isIndecomposable j).1
  exact (root_mem_rootSpan_iff j' ⟨j, i⟩).1 (h ((root_mem_rootSpan_iff j ⟨j, i⟩).2 rfl))

/-- The span of a factor is a minimal invariant space. -/
theorem isAtom_rootSpan (hd : IsFactorDecomposition H b C e) (j : J) :
    IsAtom (⟨rootSpan e j, rootSpan_mem hd j⟩ : (rootSystem H).invtRootSubmodule) := by
  obtain ⟨i⟩ := (hd.isIndecomposable j).1
  refine ⟨fun h => (rootSystem H).ne_zero (e ⟨j, i⟩ : H.root) ?_, fun q hq => ?_⟩
  · have h1 := (root_mem_rootSpan_iff (e := e) j ⟨j, i⟩).2 rfl
    rwa [show rootSpan e j = ⊥ from congrArg Subtype.val h, Submodule.mem_bot] at h1
  · by_contra h0
    obtain ⟨j', hj'⟩ := exists_rootSpan_le hd q.2 fun h => h0 (Subtype.ext h)
    obtain rfl := eq_of_rootSpan_le hd (hj'.trans hq.le)
    exact hq.not_ge hj'

/-- **The factors are the simple ideals of the Lie algebra:** each factor `j` has a simple ideal,
whose simple roots are those of `j`, and these are all the minimal ideals. -/
theorem exists_equiv_isAtom (hd : IsFactorDecomposition H b C e) :
    ∃ F : J ≃ {A : LieIdeal ℂ L // IsAtom A}, ∀ j, LieAlgebra.IsSimple ℂ (F j).1 ∧
      ∀ x, (e x : H.root) ∈ (F j).1.rootSet ↔ x.1 = j := by
  let q (j : J) : (rootSystem H).invtRootSubmodule := ⟨rootSpan e j, rootSpan_mem hd j⟩
  let F (j : J) : {A : LieIdeal ℂ L // IsAtom A} :=
    ⟨(lieIdealOrderIso H).symm (q j), (OrderIso.isAtom_iff _ _).2 (isAtom_rootSpan hd j)⟩
  have hF : Function.Bijective F := by
    refine ⟨fun j j' h => ?_, fun A => ?_⟩
    · have h1 := (lieIdealOrderIso H).symm.injective (congrArg Subtype.val h)
      exact eq_of_rootSpan_le hd (congrArg Subtype.val h1).le
    · have hA : IsAtom (lieIdealOrderIso H A.1) := (OrderIso.isAtom_iff _ _).2 A.2
      obtain ⟨j, hj⟩ := exists_rootSpan_le hd (lieIdealOrderIso H A.1).2
        fun h => hA.1 (Subtype.ext h)
      refine ⟨j, Subtype.ext ((OrderIso.symm_apply_eq _).2 ?_)⟩
      exact (hA.le_iff.1 hj).resolve_left (isAtom_rootSpan hd j).1
  refine ⟨Equiv.ofBijective F hF, fun j => ⟨IsSemisimple.isSimple_of_isAtom _ (F j).2,
    fun x => ?_⟩⟩
  exact (mem_rootSet_invtSubmoduleToLieIdeal (rootSpan e j)
    ((rootSystem H).mem_invtRootSubmodule_iff.1 (rootSpan_mem hd j))).trans
      (root_mem_rootSpan_iff j x)

end FurtherNotions.SimpleFactors
