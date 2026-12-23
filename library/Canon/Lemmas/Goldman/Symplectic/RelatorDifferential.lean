import Mathlib.Algebra.Group.Commutator
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.Group

/-!
# The differential of the relator of a surface group

Let `ρ` be a representation of a group `Γ` on a vector space `V` and `a, b` two families of `g`
elements. A cocycle of `ρ` takes on the product of the commutators `⁅aᵢ, bᵢ⁆` the value of a linear
map of its values on `a` and `b`. For an invariant form the orthogonal of the range of this map is
the space of vectors fixed by `a` and `b`.

## Main results

* `Goldman.relatorDifferential_apply_cocycle`: the map computes the value at the relator.
* `Goldman.relatorDifferential_adjoint`: its adjoint for an invariant form.
* `Goldman.orthogonal_range_relatorDifferential`: the orthogonal of its range is the fixed space.
* `Goldman.range_relatorDifferential`: hence the range is the orthogonal of the fixed space.
-/

open scoped commutatorElement

namespace Goldman

section Group

variable {Γ : Type*} [Group Γ] {g : ℕ} (a b : Fin g → Γ)

/-- The product of the first `i` commutators. -/
def commutatorPrefix (i : ℕ) : Γ :=
  ((List.ofFn fun j => ⁅a j, b j⁆).take i).prod

/-- The empty product of commutators. -/
@[simp] theorem commutatorPrefix_zero : commutatorPrefix a b 0 = 1 := by
  simp [commutatorPrefix]

/-- One more commutator. -/
theorem commutatorPrefix_succ (i : Fin g) :
    commutatorPrefix a b ((i : ℕ) + 1) = commutatorPrefix a b i * ⁅a i, b i⁆ := by
  have h : (i : ℕ) < (List.ofFn fun j => ⁅a j, b j⁆).length := by simp
  rw [commutatorPrefix, commutatorPrefix, List.prod_take_succ _ _ h, List.getElem_ofFn]

/-- The product of all the commutators. -/
theorem commutatorPrefix_self :
    commutatorPrefix a b g = (List.ofFn fun j => ⁅a j, b j⁆).prod := by
  rw [commutatorPrefix, List.take_of_length_le (by simp)]

end Group

section Linear

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {Γ : Type*} [Group Γ] (ρ : Representation k Γ V) {g : ℕ} (a b : Fin g → Γ)

/-- The value at the product of the commutators of a cocycle with given values on `a` and `b`. -/
noncomputable def relatorDifferential : (Fin g → V) × (Fin g → V) →ₗ[k] V :=
  ∑ i : Fin g,
    ((ρ (commutatorPrefix a b i) - ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) ∘ₗ
        LinearMap.proj i ∘ₗ LinearMap.fst k _ _ +
      (ρ (commutatorPrefix a b i * a i) - ρ (commutatorPrefix a b i * ⁅a i, b i⁆)) ∘ₗ
        LinearMap.proj i ∘ₗ LinearMap.snd k _ _)

/-- The vectors fixed by all `a i` and `b i`. -/
def fixedSpace : Submodule k V :=
  ⨅ i, LinearMap.eqLocus (ρ (a i)) LinearMap.id ⊓ LinearMap.eqLocus (ρ (b i)) LinearMap.id

variable {ρ a b}

/-- A vector is in the fixed space when all `a i` and `b i` fix it. -/
theorem mem_fixedSpace {z : V} :
    z ∈ fixedSpace ρ a b ↔ ∀ i, ρ (a i) z = z ∧ ρ (b i) z = z := by
  simp [fixedSpace, Submodule.mem_iInf]

/-- A vector fixed by the generators is fixed by every product of commutators. -/
theorem apply_eq_of_mem_closure {z : V} (hz : z ∈ fixedSpace ρ a b) {w : Γ}
    (hw : w ∈ Subgroup.closure (Set.range a ∪ Set.range b)) : ρ w z = z := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (mem_fixedSpace.1 hz i).1
    · exact (mem_fixedSpace.1 hz i).2
  | one => simp
  | mul x y _ _ hx hy => simp [hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    simp

/-- A product of commutators of the generators lies in the subgroup that they generate. -/
theorem commutatorPrefix_mem_closure (n : ℕ) :
    commutatorPrefix a b n ∈ Subgroup.closure (Set.range a ∪ Set.range b) := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
  have ha := Subgroup.subset_closure (k := Set.range a ∪ Set.range b) (Or.inl ⟨i, rfl⟩ : a i ∈ _)
  have hb := Subgroup.subset_closure (k := Set.range a ∪ Set.range b) (Or.inr ⟨i, rfl⟩ : b i ∈ _)
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

/-- A cocycle vanishes at the identity. -/
theorem cocycle_one {u : Γ → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) : u 1 = 0 := by
  simpa using hu 1 1

/-- The value of a cocycle at an inverse. -/
theorem cocycle_inv {u : Γ → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (x : Γ) :
    u x⁻¹ = -ρ x⁻¹ (u x) := by
  have h := hu x⁻¹ x
  rw [inv_mul_cancel, cocycle_one hu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The value of a cocycle at the product of the commutators. -/
theorem relatorDifferential_apply_cocycle {u : Γ → V}
    (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) :
    u (commutatorPrefix a b g) = relatorDifferential ρ a b (u ∘ a, u ∘ b) := by
  have key : ∀ n, n ≤ g → u (commutatorPrefix a b n) = ∑ i : Fin g, if (i : ℕ) < n then
      ((ρ (commutatorPrefix a b i) - ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) (u (a i)) +
        (ρ (commutatorPrefix a b i * a i) - ρ (commutatorPrefix a b i * ⁅a i, b i⁆)) (u (b i)))
      else 0 := by
    intro n hn
    induction n with
    | zero => simp [cocycle_one hu]
    | succ n ih =>
      rw [commutatorPrefix_succ a b ⟨n, hn⟩, hu, ih (Nat.le_of_succ_le hn),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin g)),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin g))]
      simp only [lt_irrefl, if_false, Nat.lt_succ_self, if_true, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have : (i : ℕ) ≠ n := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, this, or_false]
      · simp only [commutatorElement_def, hu, cocycle_inv hu, map_mul, Module.End.mul_apply,
          map_add, map_neg, LinearMap.sub_apply]
        abel
  rw [key g le_rfl]
  simp [relatorDifferential]

variable {B : LinearMap.BilinForm k V} (hB : ∀ (w : Γ) (x y : V), B (ρ w x) (ρ w y) = B x y)

include hB in
/-- Moving an element of the group to the other side of an invariant pairing. -/
theorem apply_left_eq (w : Γ) (x y : V) : B (ρ w x) y = B x (ρ w⁻¹ y) := by
  conv_rhs => rw [← hB w]
  simp

include hB in
/-- The adjoint of the relator differential. -/
theorem relatorDifferential_adjoint (ξ : (Fin g → V) × (Fin g → V)) (z : V) :
    B (relatorDifferential ρ a b ξ) z = ∑ i : Fin g,
      (B (ξ.1 i) (ρ (commutatorPrefix a b i)⁻¹ z -
          ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))⁻¹ z) +
        B (ξ.2 i) (ρ (commutatorPrefix a b i * a i)⁻¹ z -
          ρ (commutatorPrefix a b i * ⁅a i, b i⁆)⁻¹ z)) := by
  simp [relatorDifferential, apply_left_eq hB]

/-- A vector whose pairings with the two translates in each handle agree is fixed by the
generators. -/
theorem mem_fixedSpace_of_handles {z : V}
    (ha : ∀ i : Fin g, ρ (commutatorPrefix a b i)⁻¹ z =
      ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))⁻¹ z)
    (hb : ∀ i : Fin g, ρ (commutatorPrefix a b i * a i)⁻¹ z =
      ρ (commutatorPrefix a b i * ⁅a i, b i⁆)⁻¹ z) : z ∈ fixedSpace ρ a b := by
  have step : ∀ i : Fin g, ρ (commutatorPrefix a b i)⁻¹ z = z →
      ρ (a i) z = z ∧ ρ (b i) z = z ∧ ρ (commutatorPrefix a b ((i : ℕ) + 1))⁻¹ z = z := by
    intro i hC
    have h1 := ha i
    have h2 := hb i
    rw [hC] at h1
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, hC] at h1
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, hC, mul_inv_rev, map_mul,
      Module.End.mul_apply, hC] at h2
    have hy : ρ (b i) (ρ (a i)⁻¹ z) = ρ (a i)⁻¹ z := by
      conv_lhs => rw [h1]
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        show b i * (a i)⁻¹ * (a i * b i * (a i)⁻¹)⁻¹ = (a i)⁻¹ by group]
    have hy' : ρ (a i) (ρ (a i)⁻¹ z) = ρ (a i)⁻¹ z := by
      have hbi : ρ (b i)⁻¹ (ρ (a i)⁻¹ z) = ρ (a i)⁻¹ z := by
        conv_lhs => rw [← hy]
        simp
      have h3 : ρ (a i)⁻¹ z = ρ (b i) (ρ (a i) (ρ (b i)⁻¹ (ρ (a i)⁻¹ z))) := by
        conv_lhs => rw [h2]
        simp only [← Module.End.mul_apply, ← map_mul]
        congr 2
        simp [commutatorElement_def, mul_assoc]
      rw [hbi] at h3
      have h4 := congrArg (ρ (b i)⁻¹) h3
      rw [hbi] at h4
      simpa using h4.symm
    have hz : ρ (a i)⁻¹ z = z := by simpa using hy'.symm
    have hbz : ρ (b i) z = z := by simpa [hz] using hy
    have haz : ρ (a i) z = z := by simpa [hz] using hy'
    refine ⟨haz, hbz, ?_⟩
    rw [commutatorPrefix_succ, mul_inv_rev, map_mul, Module.End.mul_apply, hC]
    exact h2.symm.trans hz
  have hC : ∀ n, n ≤ g → ρ (commutatorPrefix a b n)⁻¹ z = z := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih => exact (step ⟨n, hn⟩ (ih (Nat.le_of_succ_le hn))).2.2
  exact mem_fixedSpace.2 fun i => ⟨(step i (hC i i.2.le)).1, (step i (hC i i.2.le)).2.1⟩

include hB in
/-- The orthogonal of the range of the relator differential is the fixed space. -/
theorem orthogonal_range_relatorDifferential (hn : B.Nondegenerate) :
    B.orthogonal (LinearMap.range (relatorDifferential ρ a b)) = fixedSpace ρ a b := by
  ext z
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, relatorDifferential_adjoint hB]
  constructor
  · intro h
    refine mem_fixedSpace_of_handles (fun i => ?_) fun i => ?_
    · refine sub_eq_zero.1 (hn.2 _ fun x => ?_)
      have h' := h (Pi.single i x, 0)
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        fun hi => absurd (Finset.mem_univ i) hi] at h'
      simpa using h'
    · refine sub_eq_zero.1 (hn.2 _ fun x => ?_)
      have h' := h (0, Pi.single i x)
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        fun hi => absurd (Finset.mem_univ i) hi] at h'
      simpa using h'
  · intro hz ξ
    refine Finset.sum_eq_zero fun i _ => ?_
    have hC := commutatorPrefix_mem_closure (a := a) (b := b) i
    have ha := Subgroup.subset_closure (k := Set.range a ∪ Set.range b) (Or.inl ⟨i, rfl⟩ : a i ∈ _)
    have hb := Subgroup.subset_closure (k := Set.range a ∪ Set.range b) (Or.inr ⟨i, rfl⟩ : b i ∈ _)
    have hfix := fun {w : Γ} (hw : w ∈ Subgroup.closure (Set.range a ∪ Set.range b)) =>
      apply_eq_of_mem_closure hz (inv_mem hw)
    rw [hfix hC, hfix (mul_mem hC (mul_mem (mul_mem ha hb) (inv_mem ha))), hfix (mul_mem hC ha),
      hfix (w := commutatorPrefix a b i * ⁅a i, b i⁆)]
    · simp
    · rw [← commutatorPrefix_succ]
      exact commutatorPrefix_mem_closure _

include hB in
/-- The range of the relator differential is the orthogonal of the fixed space. -/
theorem range_relatorDifferential [FiniteDimensional k V] (hn : B.Nondegenerate)
    (hr : B.IsRefl) :
    LinearMap.range (relatorDifferential ρ a b) = B.orthogonal (fixedSpace ρ a b) := by
  rw [← orthogonal_range_relatorDifferential hB hn,
    LinearMap.BilinForm.orthogonal_orthogonal hn hr]

end Linear

end Goldman
