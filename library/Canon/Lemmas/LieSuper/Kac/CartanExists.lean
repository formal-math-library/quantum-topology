/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Weights/Killing.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
/-
Existence of a Cartan subspace of a Lie superalgebra with a non-degenerate Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.GenWeight
import Canon.Lemmas.LieSuper.Kac.CartanDerivation
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Existence of a Cartan subspace

Let `g` be a finite-dimensional Lie superalgebra over an algebraically closed field of
characteristic zero whose Killing form `(x, y) ↦ str (ad x ∘ ad y)` is non-degenerate.  Then `g`
has a Cartan subspace (`LieSuperalgebraB.IsCartanSubspace`): an even commutative subspace that
acts diagonally on `g` and is its own centraliser.

The subspace is a Cartan subalgebra `H` of the Lie algebra `g.part 0`, and `g` is a module over
the nilpotent Lie algebra `H`, the sum of its generalised weight spaces.  The Killing form is
non-degenerate on `H`, and `H` is commutative.  The proof then follows the one for Lie algebras:

* the semisimple part of `ad h`, for `h` in `H`, is a derivation that preserves the degree, hence
  `ad s` for an even `s`, and `h - s` is orthogonal to `H`: so `ad h` is semisimple, and the
  generalised weight spaces are weight spaces;
* two odd vectors of weight zero have bracket zero, hence are orthogonal: there are none.

## Main results

* `LieSuperalgebraB.isSemisimple_bracket_of_mem_cartan`: a Cartan subalgebra of the even part
  acts semisimply.
* `LieSuperalgebraB.eq_zero_of_mem_part_one_of_mem_genWeightSpace_zero`: no odd vector other
  than zero has weight zero.
* `LieSuperalgebraB.exists_isCartanSubspace`: existence of a Cartan subspace, on which the
  Killing form is non-degenerate.
* `LieSuperalgebraB.IsMetrized.exists_isCartanSubspace_of_isSimple`: a simple metrized Lie
  superalgebra whose Killing form is not zero has a Cartan subspace, and its Killing form is a
  non-zero multiple of the metrizing form.
-/

open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L]

section Cartan

variable {g : LieSuperalgebraB K L} {H : LieSubalgebra K (g.part 0)} [H.IsCartanSubalgebra]

/-- If the Killing form is non-degenerate, the adjoint action of every element of a Cartan
subalgebra of the even part is semisimple: its semisimple part is a derivation that preserves
the degree, hence inner, and the difference is orthogonal to the subalgebra. -/
theorem isSemisimple_bracket_of_mem_cartan
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0) (h : H) :
    Module.End.IsSemisimple (g.bracket (h : L)) := by
  have : IsLieAbelian H := g.isLieAbelian_of_isCartanSubalgebra H hκ
  obtain ⟨N, -, S, hS₀, hN, hS, hSN⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := g.bracket (h : L))
  have hSc : Commute (g.bracket (h : L)) S := Algebra.commute_of_mem_adjoin_self hS₀
  rw [eq_sub_of_add_eq hSN.symm] at hN
  -- the semisimple part preserves the degree
  have hSeven : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → S x ∈ g.part i := by
    intro i
    refine Algebra.adjoin_induction (p := fun T _ => ∀ x ∈ g.part i, T x ∈ g.part i)
      ?_ ?_ ?_ ?_ hS₀
    · rintro T rfl y hy
      simpa using g.bracket_mem 0 i _ y (h : g.part 0).2 hy
    · intro r y hy
      exact (g.part i).smul_mem r hy
    · intro T U _ _ hT hU y hy
      exact (g.part i).add_mem (hT y hy) (hU y hy)
    · intro T U _ _ hT hU y hy
      exact hT _ (hU y hy)
  -- it is a scalar on every generalised weight space
  have aux : ∀ {α : H → K} {y : L}, y ∈ genWeightSpace L α → S y = α h • y := by
    intro α y hy
    replace hy : y ∈ Module.End.maxGenEigenspace (g.bracket (h : L)) (α h) :=
      genWeightSpace_le_genWeightSpaceOf L h α hy
    rw [Module.End.maxGenEigenspace_eq] at hy
    exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy hSc
      hS.isFinitelySemisimple hN
  -- hence a derivation
  have h_der : ∀ y z : L, S (g.bracket y z) = g.bracket (S y) z + g.bracket y (S z) := by
    intro y z
    have hy : y ∈ ⨆ α : H → K, genWeightSpace L α := by
      rw [iSup_genWeightSpace_eq_top K H L]
      exact LieSubmodule.mem_top y
    have hz : z ∈ ⨆ α : H → K, genWeightSpace L α := by
      rw [iSup_genWeightSpace_eq_top K H L]
      exact LieSubmodule.mem_top z
    induction hy using LieSubmodule.iSup_induction' with
    | mem α y hy =>
      induction hz using LieSubmodule.iSup_induction' with
      | mem β z hz =>
        rw [aux hy, aux hz, aux (g.bracket_mem_genWeightSpace H hy hz), map_smul, map_smul,
          LinearMap.smul_apply, Pi.add_apply, add_smul]
      | zero => simp
      | add _ _ _ _ h h' => simp only [map_add, h, h']; abel
    | zero => simp
    | add _ _ _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  obtain ⟨s, hs, hSs⟩ := exists_bracket_eq_of_derivation hκ hSeven h_der
  -- the element `s` lies in the subalgebra
  have hsH : (⟨s, hs⟩ : g.part 0) ∈ H := by
    refine g.mem_of_mem_genWeightSpace_zero H (y := ⟨s, hs⟩) ?_
    rw [mem_genWeightSpace]
    intro h'
    refine ⟨1, ?_⟩
    have h1 : S ((h' : g.part 0) : L) = 0 := by
      rw [aux (g.coe_mem_genWeightSpace_zero H h'.2), Pi.zero_apply, zero_smul]
    rw [hSs] at h1
    rw [pow_one, Pi.zero_apply, zero_smul, sub_zero]
    change g.bracket ((h' : g.part 0) : L) s = 0
    rw [g.bracket_eq_neg_of_mem_part_zero (h' : g.part 0).2, h1, neg_zero]
  -- the difference is orthogonal to the subalgebra
  have hn : ((h - ⟨⟨s, hs⟩, hsH⟩ : H) : g.part 0) = 0 := by
    refine g.eq_zero_of_mem_cartan_of_forall H hκ (h - ⟨⟨s, hs⟩, hsH⟩ : H).2 fun y hy => ?_
    have e : g.bracket (((h - ⟨⟨s, hs⟩, hsH⟩ : H) : g.part 0) : L) = g.bracket (h : L) - S := by
      rw [hSs, ← map_sub]
      rfl
    have hc : Commute (toEnd K H L (h - ⟨⟨s, hs⟩, hsH⟩)) (toEnd K H L ⟨y, hy⟩) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, trivial_lie_zero, map_zero]
    refine LieSuper.supertrace_eq_zero_of_isNilpotent g.part g.isCompl (fun a x hx => ?_)
      (hc.isNilpotent_mul_right (e ▸ hN))
    simpa using g.bracket_mem 0 (0 + a) _ _ ((h - ⟨⟨s, hs⟩, hsH⟩ : H) : g.part 0).2
      (g.bracket_mem 0 a _ x y.2 hx)
  have hhs : g.bracket (h : L) = S := by
    rw [hSs]
    have h2 : ((h : g.part 0) : L) - s = 0 := congrArg Subtype.val hn
    exact congrArg g.bracket (sub_eq_zero.mp h2)
  rw [hhs]
  exact hS

/-- If the Killing form is non-degenerate, a Cartan subalgebra of the even part acts on each of
its generalised weight spaces by the weight. -/
theorem bracket_eq_smul_of_mem_genWeightSpace
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0)
    {χ : H → K} {x : L} (hx : x ∈ genWeightSpace L χ) (h : H) :
    g.bracket (h : L) x = χ h • x := by
  replace hx : x ∈ Module.End.maxGenEigenspace (g.bracket (h : L)) (χ h) :=
    genWeightSpace_le_genWeightSpaceOf L h χ hx
  rw [(isSemisimple_bracket_of_mem_cartan hκ h).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff] at hx
  exact hx

/-- If the Killing form is non-degenerate, no odd element other than zero commutes with a
Cartan subalgebra of the even part: two such elements have bracket zero, so they are orthogonal,
and the Killing form is non-degenerate on the vectors of weight zero. -/
theorem eq_zero_of_mem_part_one_of_mem_genWeightSpace_zero
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0)
    {x : L} (hx : x ∈ g.part 1) (hx0 : x ∈ genWeightSpace L (0 : H → K)) : x = 0 := by
  have hκa : ∀ x y : L,
      (((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace) x y
        = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  have hev := isEvenForm_of_eq_supertrace hκa
  have hinv := isInvariantForm_of_eq_supertrace hκa
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hbr : ∀ u v : L, u ∈ g.part 1 → v ∈ g.part 1 → u ∈ genWeightSpace L (0 : H → K) →
      v ∈ genWeightSpace L (0 : H → K) → g.bracket u v = 0 := by
    intro u v hu hv hu0 hv0
    have huv : g.bracket u v ∈ g.part 0 := by
      have h := g.bracket_mem 1 1 u v hu hv
      rwa [h11] at h
    have huv0 : g.bracket u v ∈ genWeightSpace L (0 : H → K) := by
      have h := g.bracket_mem_genWeightSpace H hu0 hv0
      rwa [add_zero] at h
    have h0 : (⟨g.bracket u v, huv⟩ : g.part 0) = 0 := by
      refine g.eq_zero_of_mem_cartan_of_forall H hκ
        (g.mem_of_mem_genWeightSpace_zero H (y := ⟨g.bracket u v, huv⟩) huv0) fun y hy => ?_
      have h1 : g.bracket v (y : L) = 0 := by
        have h2 := g.bracket_eq_neg_of_mem_part_zero y.2 v
        rw [bracket_eq_smul_of_mem_genWeightSpace hκ hv0 ⟨y, hy⟩, Pi.zero_apply, zero_smul] at h2
        exact neg_eq_zero.mp h2.symm
      change g.supertrace (g.bracket (g.bracket u v) ∘ₗ g.bracket (y : L)) = 0
      rw [← hκa, hinv, h1, map_zero]
    exact congrArg Subtype.val h0
  refine g.eq_zero_of_mem_genWeightSpace_of_forall_neg H hκ hx0 fun y hy => ?_
  rw [neg_zero] at hy
  obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 y
  obtain ⟨-, hv0⟩ := g.mem_genWeightSpace_of_add_mem H hu hv hy
  rw [← hκa, map_add, (hev u hu x hx).2, zero_add, hκa]
  exact supertrace_bracket_comp_bracket_eq_zero_of_bracket_eq_zero two_ne_zero hx hv
    (hbr x x hx hx hx0 hx0) (hbr v v hv hv hv0 hv0) (hbr x v hx hv hx0 hv0)

end Cartan

/-- **Existence of a Cartan subspace.** A finite-dimensional Lie superalgebra over an
algebraically closed field of characteristic zero whose Killing form `str (ad x ∘ ad y)` is
non-degenerate has a Cartan subspace: an even commutative subspace `H` that acts diagonally and
is its own centraliser.  Moreover the Killing form is non-degenerate on `H`. -/
theorem exists_isCartanSubspace (g : LieSuperalgebraB K L)
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0) :
    ∃ H : Submodule K L, g.IsCartanSubspace H ∧
      (∀ x ∈ H, (∀ y ∈ H, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0) := by
  obtain ⟨a, ha⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K (g.part 0)
  set H₀ : LieSubalgebra K (g.part 0) := LieSubalgebra.engel K a
  have hab : IsLieAbelian H₀ := g.isLieAbelian_of_isCartanSubalgebra H₀ hκ
  let f : H₀ →ₗ[K] L := (g.part 0).subtype ∘ₗ (H₀.incl : H₀ →ₗ[K] g.part 0)
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let e : H₀ ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf
  have he : ∀ x : LinearMap.range f, (x : L) = (((e.symm x : H₀) : g.part 0) : L) := by
    intro x
    conv_lhs => rw [← e.apply_symm_apply x]
    rfl
  have h0 : ∀ v : L, v ∈ g.weightSpace (LinearMap.range f) 0 ↔
      ∀ h : H₀, g.bracket ((h : g.part 0) : L) v = 0 := by
    intro v
    rw [mem_weightSpace]
    constructor
    · intro hv h
      have h1 := hv ⟨f h, h, rfl⟩
      rwa [LinearMap.zero_apply, zero_smul] at h1
    · intro hv x
      rw [he x, hv, LinearMap.zero_apply, zero_smul]
  refine ⟨LinearMap.range f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact (h : g.part 0).2
  · rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    exact congrArg (fun n : H₀ => ((n : g.part 0) : L)) (trivial_lie_zero H₀ H₀ h₁ h₂)
  · rw [eq_top_iff]
    have htop : (⨆ χ : Weight K H₀ L, (genWeightSpace L χ : Submodule K L)) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' K H₀ L,
        LieSubmodule.top_toSubmodule]
    rw [← htop]
    refine iSup_le fun χ => le_trans ?_
      (le_iSup _ ((χ : H₀ →ₗ[K] K) ∘ₗ (e.symm : LinearMap.range f →ₗ[K] H₀)))
    intro v hv x
    rw [he x]
    exact bracket_eq_smul_of_mem_genWeightSpace hκ hv (e.symm x)
  · refine le_antisymm (fun v hv => ?_) ?_
    · rw [h0] at hv
      have hv0 : v ∈ genWeightSpace L (0 : H₀ → K) := by
        rw [mem_genWeightSpace]
        intro h
        refine ⟨1, ?_⟩
        rw [pow_one, Pi.zero_apply, zero_smul, sub_zero]
        exact hv h
      obtain ⟨u, hu, w, hw, rfl⟩ := LieSuper.exists_add_part g 0 v
      obtain ⟨hu0, hw0⟩ := g.mem_genWeightSpace_of_add_mem H₀ hu hw hv0
      rw [eq_zero_of_mem_part_one_of_mem_genWeightSpace_zero hκ hw hw0, add_zero]
      exact ⟨⟨⟨u, hu⟩, g.mem_of_mem_genWeightSpace_zero H₀ (y := ⟨u, hu⟩) hu0⟩, rfl⟩
    · rintro _ ⟨h₁, rfl⟩
      rw [h0]
      intro h
      exact congrArg (fun n : H₀ => ((n : g.part 0) : L)) (trivial_lie_zero H₀ H₀ h h₁)
  · rintro _ ⟨h, rfl⟩ hx
    have h1 : (h : g.part 0) = 0 :=
      g.eq_zero_of_mem_cartan_of_forall H₀ hκ h.2 fun y hy => hx _ ⟨⟨y, hy⟩, rfl⟩
    change ((h : g.part 0) : L) = 0
    rw [h1]
    rfl

/-- A simple Lie superalgebra metrized by `B`, of finite dimension over an algebraically closed
field of characteristic zero, whose Killing form is not zero: the Killing form is a non-zero
multiple of `B`, no element other than zero has adjoint action zero, and there is a Cartan
subspace. -/
theorem IsMetrized.exists_isCartanSubspace_of_isSimple {g : LieSuperalgebraB K L}
    {B : LinearMap.BilinForm K L} (h : g.IsMetrized B) (hs : g.IsSimple)
    (hK : ∃ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) ∧
      (∀ x : L, g.bracket x = 0 → x = 0) ∧ ∃ H : Submodule K L, g.IsCartanSubspace H := by
  obtain ⟨t, ht⟩ := h.exists_supertrace_bracket_comp_bracket hs
  have hc : 2 * t ≠ 0 := by
    intro h0
    obtain ⟨x, y, hxy⟩ := hK
    exact hxy (by rw [ht, h0, zero_mul])
  have hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0 :=
    fun x hx => h.nondegenerate.1 x fun y => by
      have h1 := hx y
      rw [ht] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc
  obtain ⟨H, hH, -⟩ := g.exists_isCartanSubspace hκ
  refine ⟨2 * t, hc, ht, fun x hx => hκ x fun y => ?_, H, hH⟩
  rw [hx, LinearMap.zero_comp, map_zero]

end LieSuperalgebraB
