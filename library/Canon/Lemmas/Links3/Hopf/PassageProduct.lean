/-
Products of elements that are put on the passages of strands.
-/
import Canon.Lemmas.Links3.Hopf.BeadProduct
import Mathlib.RingTheory.PiTensorProduct

/-!
# Products along strands

Elements of an algebra are put on the passages of `n` strands, and two-tensors on pairs of passages;
then the elements of every strand are multiplied.

* `Published3.Links.PassageProduct.join`: the result, in the `n`-th tensor power.
* `Published3.Links.PassageProduct.join_eq_of_one`: its value without two-tensors.
-/

open TensorProduct

namespace Published3.Links.PassageProduct

variable (k : Type*) {A X : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}

/-- The product along `n` strands of the elements `E x` on the passages `(i, x)` of the list `s` and
of the two-tensors `T x y` on pairs of passages. -/
noncomputable def join (s : List (Fin n × X)) (T : X → X → A ⊗[k] A) (E : X → A) :
    PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k s.length (PiTensorProduct k fun _ : Fin n => A)).compLinearMap
      fun p => (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) s[p].1).toLinearMap)
    ((List.ofFn fun p => (List.ofFn fun q => LinearMap.mul' k _ (TensorProduct.map
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
        (T s[p].2 s[q].2))).prod).prod * PiTensorProduct.tprod k fun p => E s[p].2)

variable {k}

/-- The unit put on a pair of passages. -/
theorem mul_map_single_one {N : ℕ} (p q : Fin N) :
    LinearMap.mul' k _ (TensorProduct.map
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap 1) = 1 := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, map_one, one_mul]

/-- The product of elements put in factors of a tensor power. -/
theorem prod_map_single (s : List (Fin n × X)) (E : X → A) :
    (s.map fun x => PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) x.1 (E x.2)).prod =
      PiTensorProduct.tprod k fun i =>
        ((s.filter fun x => decide (x.1 = i)).map fun x => E x.2).prod := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons, List.prod_cons, ih, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun i => ?_)
    by_cases h : x.1 = i
    · subst h
      simp
    · simp [h]

/-- Without two-tensors the result consists of the products of the elements on the strands. -/
theorem join_eq_of_one {s : List (Fin n × X)} {T : X → X → A ⊗[k] A}
    (hT : ∀ x ∈ s, ∀ y ∈ s, T x.2 y.2 = 1) (E : X → A) :
    join k s T E = PiTensorProduct.tprod k fun i =>
      ((s.filter fun x => decide (x.1 = i)).map fun x => E x.2).prod := by
  have h1 : ∀ p q : Fin s.length, LinearMap.mul' k _ (TensorProduct.map
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
      (T s[p].2 s[q].2)) = 1 := fun p q => by
    have hpq : T s[p].2 s[q].2 = 1 := hT _ (List.getElem_mem p.isLt) _ (List.getElem_mem q.isLt)
    rw [hpq, mul_map_single_one]
  have h2 : (List.ofFn fun p : Fin s.length => (List.ofFn fun q => LinearMap.mul' k _
      (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
        (T s[p].2 s[q].2))).prod).prod = 1 := by
    simp only [h1]
    simp
  rw [join, h2, one_mul, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, ← prod_map_single]
  exact congrArg List.prod (List.ext_getElem (by simp) fun j h₁ h₂ => by simp)

end Published3.Links.PassageProduct
