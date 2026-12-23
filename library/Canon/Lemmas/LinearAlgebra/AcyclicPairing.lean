/-
Acyclic pairings on a free complex.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# Acyclic pairings on a free complex

An endomorphism `d` of square zero of the free module on a finite type is exact as soon as the
basis is paired into sources `a` and targets `e a` with invertible coefficient from `a` to `e a`,
and there is no closed zigzag `a → e a'`, `a' → e a''`, ... with distinct neighbours.  This is
the extreme case of algebraic discrete Morse theory, in which every cell is paired.

The coefficients from sources to targets then form a triangular matrix with invertible diagonal.

## Main results

* `Finsupp.exists_forall_apply_eq_of_acyclicPairing`
* `Finsupp.eq_zero_of_forall_apply_eq_zero_of_acyclicPairing`
* `Finsupp.ker_le_range_of_acyclicPairing`
-/

namespace Finsupp

variable {R X : Type*} [CommRing R] [Finite X] (d : (X →₀ R) →ₗ[R] (X →₀ R)) {A : Set X}
  (e : ↥A ≃ ↥Aᶜ)

/-- The coefficients of an image at the targets can be prescribed. -/
theorem exists_forall_apply_eq_of_acyclicPairing
    (hunit : ∀ a : A, IsUnit (d (single (a : X) 1) (e a)))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen
      (fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0) a a)
    (g : A → R) : ∃ u : X →₀ R, ∀ a : A, d u (e a) = g a := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let r := fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0
  have : IsTrans A (flip (Relation.TransGen r)) := ⟨fun _ _ _ h h' => h'.trans h⟩
  have : Std.Irrefl (flip (Relation.TransGen r)) := ⟨hacyclic⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen r))
  let f : (X →₀ R) →ₗ[R] (A → R) := LinearMap.pi fun a => lapply (e a : X) ∘ₗ d
  have hmem : ∀ a, Pi.single a (1 : R) ∈ LinearMap.range f := by
    intro a
    induction a using hwf.induction with
    | h a ih =>
      obtain ⟨u, hu⟩ := hunit a
      have hrest : f (single (a : X) 1) - (u : R) • Pi.single a 1 ∈ LinearMap.range f := by
        rw [pi_eq_sum_univ' (f (single (a : X) 1) - (u : R) • Pi.single a 1)]
        refine Submodule.sum_mem _ fun a' _ => ?_
        by_cases h : r a a'
        · exact Submodule.smul_mem _ _ (ih a' (.single h))
        · convert Submodule.zero_mem _
          by_cases haa : a = a'
          · subst haa; simp [f, hu]
          · simp only [r, not_and, not_not] at h
            simp [f, h haa, Ne.symm haa]
      have h := Submodule.sub_mem _ (LinearMap.mem_range_self f (single (a : X) 1)) hrest
      rw [sub_sub_cancel] at h
      simpa [smul_smul] using Submodule.smul_mem _ (↑u⁻¹ : R) h
  obtain ⟨u, hu⟩ : g ∈ LinearMap.range f := by
    rw [pi_eq_sum_univ' g]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hmem a)
  exact ⟨u, fun a => congrFun hu a⟩

/-- A combination of sources is determined by the coefficients of its image at the targets. -/
theorem eq_zero_of_forall_apply_eq_zero_of_acyclicPairing
    (hunit : ∀ a : A, IsUnit (d (single (a : X) 1) (e a)))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen
      (fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0) a a)
    {c : X →₀ R} (hc : ∀ x ∉ A, c x = 0) (hdc : ∀ a : A, d c (e a) = 0) : c = 0 := by
  classical
  by_contra hne
  let r := fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0
  have : IsTrans A (Relation.TransGen r) := ⟨fun _ _ _ h h' => h.trans h'⟩
  have : Std.Irrefl (Relation.TransGen r) := ⟨hacyclic⟩
  obtain ⟨x, hx⟩ := support_nonempty_iff.2 hne
  obtain ⟨a, ha, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen r)).has_min
    {a : A | c a ≠ 0} ⟨⟨x, by by_contra h; exact mem_support_iff.1 hx (hc x h)⟩,
      mem_support_iff.1 hx⟩
  have hsum : d c (e a) = c a * d (single (a : X) 1) (e a) := by
    conv_lhs => rw [← c.sum_single, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
    simp only [← smul_single_one _ (c _), map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_single_of_mem (a : X) (mem_support_iff.2 ha) fun y hy hya => ?_
    have hyA : y ∈ A := by by_contra h; exact mem_support_iff.1 hy (hc y h)
    by_contra h
    exact hmin ⟨y, hyA⟩ (mem_support_iff.1 hy)
      (.single ⟨fun h' => hya (congrArg Subtype.val h'), right_ne_zero_of_mul h⟩)
  rw [hdc a] at hsum
  exact ha ((hunit a).mul_left_eq_zero.1 hsum.symm)

/-- A complex with an acyclic pairing of all its generators is exact. -/
theorem ker_le_range_of_acyclicPairing (hd : ∀ c, d (d c) = 0)
    (hunit : ∀ a : A, IsUnit (d (single (a : X) 1) (e a)))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen
      (fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0) a a) :
    LinearMap.ker d ≤ LinearMap.range d := by
  intro c hc
  obtain ⟨u, hu⟩ := exists_forall_apply_eq_of_acyclicPairing d e hunit hacyclic fun a => c (e a)
  refine ⟨u, (sub_eq_zero.1 ?_).symm⟩
  refine eq_zero_of_forall_apply_eq_zero_of_acyclicPairing d e hunit hacyclic (fun x hx => ?_)
    fun a => by simp [LinearMap.mem_ker.1 hc, hd u]
  obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
  simpa [ha, sub_eq_zero] using (hu a).symm

/-- In a complex with an acyclic pairing of all its generators the boundaries that are cycles
are all the cycles, so that the homology is zero. -/
theorem submoduleOf_range_ker_eq_top_of_acyclicPairing (hd : ∀ c, d (d c) = 0)
    (hunit : ∀ a : A, IsUnit (d (single (a : X) 1) (e a)))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen
      (fun a a' : A => a ≠ a' ∧ d (single (a : X) 1) (e a') ≠ 0) a a) :
    (LinearMap.range d).submoduleOf (LinearMap.ker d) = ⊤ :=
  Submodule.submoduleOf_eq_top.2 (ker_le_range_of_acyclicPairing d e hd hunit hacyclic)

end Finsupp
