/-
Linear maps which are given by numbers on a part of the generators.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear maps with given entries

Maps between complexes of the instanton homology of webs count instantons on all marked bundles.
Those on one bundle run between the classes of critical connections on two marked bundles at the
ends.

## Main definition

* `InstantonWeb.HasEntries p q L n`: the linear map `L` is given by the numbers `n` on a part of the
  generators and is zero elsewhere.
-/

open Set

noncomputable section

namespace InstantonWeb

variable {X Y C D : Type*}

/-- The entries of the linear map `L` between the values of `p` and of `q` are the numbers `n`, and
all other entries are zero. -/
structure HasEntries (p : X → C) (q : Y → D) (L : (C →₀ ZMod 2) →ₗ[ZMod 2] D →₀ ZMod 2)
    (n : X → Y → ZMod 2) : Prop where
  apply_apply (x : X) (y : Y) : L (.single (p x) 1) (q y) = n x y
  apply_eq_zero {x : C} : x ∉ range p → L (.single x 1) = 0
  apply_apply_eq_zero (a : C →₀ ZMod 2) {y : D} : y ∉ range q → L a y = 0

namespace HasEntries

variable {p : X → C} {q : Y → D} {L L' : (C →₀ ZMod 2) →ₗ[ZMod 2] D →₀ ZMod 2}
  {n n' : X → Y → ZMod 2}

theorem eq (h : HasEntries p q L n) (h' : HasEntries p q L' n) : L = L' := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hc : c ∈ range p
  · obtain ⟨x, rfl⟩ := hc
    ext d
    by_cases hd : d ∈ range q
    · obtain ⟨y, rfl⟩ := hd
      rw [h.apply_apply, h'.apply_apply]
    · rw [h.apply_apply_eq_zero _ hd, h'.apply_apply_eq_zero _ hd]
  · rw [h.apply_eq_zero hc, h'.apply_eq_zero hc]

theorem add (h : HasEntries p q L n) (h' : HasEntries p q L' n') :
    HasEntries p q (L + L') fun x y => n x y + n' x y where
  apply_apply x y := by simp [h.apply_apply, h'.apply_apply]
  apply_eq_zero hx := by simp [h.apply_eq_zero hx, h'.apply_eq_zero hx]
  apply_apply_eq_zero a _ hy := by
    simp [h.apply_apply_eq_zero a hy, h'.apply_apply_eq_zero a hy]

end HasEntries

/-- **Linear maps with given entries** exist. -/
theorem exists_hasEntries [Finite Y] (p : X → C) (q : Y → D) {n : X → Y → ZMod 2}
    (hn : ∀ x x' y y', p x = p x' → q y = q y' → n x y = n x' y') :
    ∃ L, HasEntries p q L n := by
  classical
  let f (c : C) : D →₀ ZMod 2 :=
    if h : c ∈ range p then
      .onFinset (finite_range q).toFinset (fun d => if h' : d ∈ range q then n h.choose h'.choose
        else 0) fun d hd => (finite_range q).mem_toFinset.2 (by_contra fun h' => hd (dif_neg h'))
    else 0
  refine ⟨Finsupp.linearCombination _ f, fun x y => ?_, fun {c} hc => ?_, fun a {d} hd => ?_⟩
  · have h : p x ∈ range p := mem_range_self x
    have h' : q y ∈ range q := mem_range_self y
    simpa [f] using hn _ _ _ _ h.choose_spec h'.choose_spec
  · simp only [Finsupp.linearCombination_single, one_smul]
    exact dif_neg hc
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h : f c d = 0 := by
      simp only [f]
      split_ifs with h
      exacts [dif_neg hd, rfl]
    simp [h]

end InstantonWeb
