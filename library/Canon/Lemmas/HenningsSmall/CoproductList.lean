/-
Iterated coproducts spread over a list of tensor factors.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Coproducts along lists

For a list `l` of indices the iterated coproduct of `a` puts the `i`-th leg of `a` on the `i`-th
index of `l`. It is the convolution product of the embeddings of the single factors, so that the
coproduct along a concatenation is a convolution product.

## Main definitions

* `HenningsSmall.coprodList`: the coproduct along a list.

## Main results

* `HenningsSmall.coprodList_mul`: it is multiplicative on a list without repetition.
* `HenningsSmall.comp_coprodList`: its image under an algebra map.
-/

noncomputable section

open scoped TensorProduct
open WithConv Coalgebra

namespace HenningsSmall

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
  {ι : Type*} [DecidableEq ι]

variable (k) in
/-- A bead on one index. -/
abbrev bead (p : ι) : A →ₐ[k] ⨂[k] _ : ι, A :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => A) p

/-- Beads on different indices commute. -/
theorem commute_bead {p r : ι} (h : p ≠ r) (a b : A) :
    Commute (bead k p a) (bead k r b : ⨂[k] _ : ι, A) :=
  Commute.tprod (Pi.mulSingle_commute (f := fun _ : ι => A) h a b)

variable (k A) in
/-- The iterated coproduct along a list, as an element of the convolution algebra. -/
def coprodConv (l : List ι) : WithConv (A →ₗ[k] ⨂[k] _ : ι, A) :=
  (l.map fun p => toConv (bead k p).toLinearMap).prod

variable (k A) in
/-- The iterated coproduct along a list. -/
def coprodList (l : List ι) : A →ₗ[k] ⨂[k] _ : ι, A := (coprodConv k A l).ofConv

/-- The empty list gives the counit. -/
@[simp] theorem coprodConv_nil : coprodConv k A ([] : List ι) = 1 := rfl

/-- A list with a first index. -/
theorem coprodConv_cons (p : ι) (l : List ι) :
    coprodConv k A (p :: l) = toConv (bead k p).toLinearMap * coprodConv k A l := by
  simp [coprodConv]

/-- The coproduct along a concatenation. -/
theorem coprodConv_append (l m : List ι) :
    coprodConv k A (l ++ m) = coprodConv k A l * coprodConv k A m := by
  simp [coprodConv]

/-- The coproduct along a concatenation, in terms of the comultiplication. -/
theorem coprodList_append_eq {l m : List ι} (a : A) :
    coprodList k A (l ++ m) a = LinearMap.mul' k _
      (TensorProduct.map (coprodList k A l) (coprodList k A m) (comul (R := k) a)) := by
  rw [coprodList, coprodConv_append]
  rfl

/-- The coproduct along a concatenation, on an element. -/
theorem coprodList_append {l m : List ι} (a : A) :
    coprodList k A (l ++ m) a = ∑ i ∈ (ℛ k a).index,
      coprodList k A l ((ℛ k a).left i) * coprodList k A m ((ℛ k a).right i) := by
  simp [coprodList_append_eq, ← (ℛ k a).eq]

/-- The coproduct along a list with a first index, in terms of the comultiplication. -/
theorem coprodList_cons_eq {p : ι} {l : List ι} (a : A) :
    coprodList k A (p :: l) a = LinearMap.mul' k _
      (TensorProduct.map (bead k p).toLinearMap (coprodList k A l) (comul (R := k) a)) := by
  rw [coprodList, coprodConv_cons]
  rfl

/-- The coproduct along a list with a first index, on an element. -/
theorem coprodList_cons {p : ι} {l : List ι} (a : A) :
    coprodList k A (p :: l) a = ∑ i ∈ (ℛ k a).index,
      bead k p ((ℛ k a).left i) * coprodList k A l ((ℛ k a).right i) := by
  simp [coprodList_cons_eq, ← (ℛ k a).eq]

/-- The coproduct along the empty list is the counit. -/
theorem coprodList_nil (a : A) :
    coprodList k A ([] : List ι) a = algebraMap k (⨂[k] _ : ι, A) (counit (R := k) a) := rfl

/-- The coproduct along one index is a bead. -/
theorem coprodList_singleton (p : ι) : coprodList k A [p] = (bead k p).toLinearMap := by
  simp [coprodList, coprodConv]

/-- What commutes with the beads on a list commutes with the coproduct along it. -/
theorem commute_coprodList {y : ⨂[k] _ : ι, A} :
    ∀ {l : List ι}, (∀ p ∈ l, ∀ a : A, Commute y (bead k p a)) → ∀ a : A,
      Commute y (coprodList k A l a)
  | [], _, a => by
    rw [coprodList_nil]
    exact (Algebra.commutes _ y).symm
  | p :: l, h, a => by
    rw [coprodList_cons a]
    exact Commute.sum_right _ _ _ fun i _ => (h p List.mem_cons_self _).mul_right
      (commute_coprodList (fun r hr => h r (List.mem_cons_of_mem _ hr)) _)

/-- Beads off a list commute with the coproduct along it. -/
theorem commute_bead_coprodList {p : ι} {l : List ι} (hp : p ∉ l) (a b : A) :
    Commute (bead k p a) (coprodList k A l b) :=
  commute_coprodList (fun _ hr _ => commute_bead (ne_of_mem_of_not_mem hr hp).symm _ _) b

variable (k A) in
/-- On a list without repetition the coproduct is an algebra map. -/
theorem exists_algHom_coprodList : ∀ {l : List ι}, l.Nodup →
    ∃ f : A →ₐ[k] ⨂[k] _ : ι, A, f.toLinearMap = coprodList k A l
  | [], _ => ⟨(Algebra.ofId k _).comp (Bialgebra.counitAlgHom k A), rfl⟩
  | p :: l, h => by
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 h
    obtain ⟨f, hf⟩ := exists_algHom_coprodList hl
    refine ⟨(Algebra.TensorProduct.lift (bead k p) f fun a b => ?_).comp
      (Bialgebra.comulAlgHom k A), LinearMap.ext fun a => ?_⟩
    · rw [show f b = coprodList k A l b from LinearMap.congr_fun hf b]
      exact commute_bead_coprodList hp a b
    · rw [coprodList_cons a, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        Bialgebra.comulAlgHom_apply, ← (ℛ k a).eq, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Algebra.TensorProduct.lift_tmul]
        exact congrArg _ (LinearMap.congr_fun hf _)

/-- The coproduct along a list without repetition is multiplicative. -/
theorem coprodList_mul {l : List ι} (h : l.Nodup) (a b : A) :
    coprodList k A l (a * b) = coprodList k A l a * coprodList k A l b := by
  obtain ⟨f, hf⟩ := exists_algHom_coprodList k A h
  simp [← hf]

/-- The coproduct along a list without repetition keeps the unit. -/
theorem coprodList_one {l : List ι} (h : l.Nodup) : coprodList k A l 1 = 1 := by
  obtain ⟨f, hf⟩ := exists_algHom_coprodList k A h
  simp [← hf]

/-- An algebra map sends the coproduct along a list to the coproduct along the lists to which it
sends the beads. -/
theorem comp_coprodList {κ : Type*} [DecidableEq κ] {B : Type*} [Semiring B] [Bialgebra k B]
    (g : (⨂[k] _ : ι, A) →ₐ[k] ⨂[k] _ : κ, B) (red : A →ₗ[k] B) (hred : ∀ a,
      comul (R := k) (red a) = TensorProduct.map red red (comul (R := k) a))
    (hcounit : ∀ a, counit (R := k) (red a) = counit (R := k) a) (block : ι → List κ) :
    ∀ {l : List ι}, (∀ p ∈ l, ∀ a, g (bead k p a) = coprodList k B (block p) (red a)) → ∀ a,
      g (coprodList k A l a) = coprodList k B (l.flatMap block) (red a)
  | [], _, a => by simp [coprodList_nil, hcounit]
  | p :: l, h, a => by
    rw [coprodList_cons a, map_sum, List.flatMap_cons, coprodList_append_eq, hred, ← (ℛ k a).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, h p List.mem_cons_self,
        comp_coprodList g red hred hcounit block (fun r hr => h r (List.mem_cons_of_mem _ hr))]

end HenningsSmall
