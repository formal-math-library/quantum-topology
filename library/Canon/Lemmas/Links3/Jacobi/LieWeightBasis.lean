/-
The factors of a state sum are multilinear, and the sum does not depend on the orthonormal basis.
-/
import Canon.Lemmas.Links3.Jacobi.LieWeight
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# State sums in different orthonormal bases

In a state sum of a Jacobi diagram for a Lie algebra with an invariant form, every edge carries the
tensor `∑ i, b i ⊗ b i` of an orthonormal basis, which is the same for all orthonormal bases.

## Main results

* `Published3.LieWeight.sum_multilinear_eq`: the sum of the values of a multilinear map does not
  depend on the basis.
* `Published3.LieWeight.factorMultilinear`: the product of the factors of the vertices and of the
  components of a diagram, as a multilinear map.
* `Published3.LieWeight.exists_edges`: the edges of a diagram.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.LieWeight

open Finset Jacobi

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]

section bases

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {B : LinearMap.BilinForm K L} (b : Module.Basis ι K L) (b' : Module.Basis ι' K L)

/-- Let `q` map a finite set `H` onto a set `E` so that every fibre has two elements.  The sum of
the values of a multilinear map at the families that put the same element of an orthonormal basis at
the two points of every fibre does not depend on the orthonormal basis. -/
theorem sum_multilinear_eq (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0) {H E : Type*} [Fintype H]
    [DecidableEq H] [Fintype E] [DecidableEq E] {q : H → E} (hq : Function.Surjective q)
    {σ : H → H} (hσ : ∀ x, σ x ≠ x) (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = σ x)
    (M : MultilinearMap K (fun _ : H => L) K) :
    ∑ k : E → ι', M (fun h => b' (k (q h))) = ∑ k : E → ι, M fun h => b (k (q h)) := by
  have h1 (k : E → ι') : M (fun h => b' (k (q h))) =
      ∑ d : H → ι, (∏ h, B (b' (k (q h))) (b (d h))) * M fun h => b (d h) := by
    conv_lhs => rw [funext fun h => (sum_smul_self b hb (b' (k (q h)))).symm]
    rw [MultilinearMap.map_sum]
    exact sum_congr rfl fun d _ => MultilinearMap.map_smul_univ M _ _
  have h2 (d : H → ι) : ∑ k : E → ι', ∏ h, B (b' (k (q h))) (b (d h)) =
      if ∀ h, d (σ h) = d h then 1 else 0 := by
    have h3 (k : E → ι') : ∏ h, B (b' (k (q h))) (b (d h)) =
        ∏ e, ∏ h with q h = e, B (b' (k e)) (b (d h)) := by
      rw [← prod_fiberwise univ q]
      exact prod_congr rfl fun e _ => prod_congr rfl fun h hh => by rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl fun k _ => h3 k, ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun e j => ∏ h with q h = e, B (b' j) (b (d h))]
    have h4 (h : H) : ∑ j, ∏ h' with q h' = q h, B (b' j) (b (d h')) =
        if d (σ h) = d h then 1 else 0 := by
      have h5 : ({h' | q h' = q h} : Finset H) = {h, σ h} := by
        ext h'
        rw [mem_filter_univ, mem_insert, mem_singleton, eq_comm, hq']
      rw [h5, ← hb, form_comm b hb, ← sum_mul b' hb']
      exact sum_congr rfl fun j _ => by
        rw [prod_pair (hσ h).symm, form_comm b' hb', form_comm b' hb' (b' j)]
    split_ifs with hd
    · exact prod_eq_one fun e _ => by
        obtain ⟨h, rfl⟩ := hq e
        rw [h4, if_pos (hd h)]
    · obtain ⟨h, hh⟩ := not_forall.1 hd
      exact prod_eq_zero (mem_univ (q h)) (by rw [h4, if_neg hh])
  rw [sum_congr rfl fun k _ => h1 k, sum_comm]
  simp_rw [← Finset.sum_mul, h2, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun k => k ∘ q) (fun k _ => ?_) (hq.injective_comp_right.injOn)
    (fun d hd => ?_) fun _ _ => rfl
  · rw [mem_filter_univ]
    exact fun h => congrArg k ((hq' _ _).2 (Or.inr rfl)).symm
  · have hd' := (mem_filter.1 (mem_coe.1 hd)).2
    refine ⟨d ∘ Function.surjInv hq, mem_coe.2 (mem_univ _), funext fun h => ?_⟩
    rcases (hq' h _).1 (Function.surjInv_eq hq (q h)).symm with e | e
    · exact congrArg d e
    · exact (congrArg d e).trans (hd' h)

end bases

/-- The half-edges of a graph map onto the set of its edges. -/
theorem exists_edges {V M : Type} [Fintype V] [Fintype M] (G : Diagram V M) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (q : HalfEdge V M → E),
      Function.Surjective q ∧ ∀ x y, q x = q y ↔ y = x ∨ y = G.pair x := by
  classical
  let r : Setoid (HalfEdge V M) :=
    { r := fun x y => y = x ∨ y = G.pair x
      iseqv :=
        { refl := fun x => Or.inl rfl
          symm := by
            rintro x y (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (G.pair_pair x).symm
          trans := by
            rintro x y z (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (G.pair_pair x) } }
  exact ⟨Quotient r, inferInstance, inferInstance, Quotient.mk r, Quotient.mk_surjective,
    fun x y => Quotient.eq⟩

section factors

variable (B : LinearMap.BilinForm K L) {S : Type} [Fintype S] {A : S → Type*} [∀ s, Ring (A s)]
  [∀ s, Algebra K (A s)] (ρ : ∀ s, L →ₗ⁅K⁆ A s) (F : ∀ s, A s →ₗ[K] K) (D : TangleDiagram S)

/-- The product of the factors of the vertices and of the components of a diagram, when `x h` is the
element of the Lie algebra at the half-edge `h`. -/
def factorProd (x : HalfEdge D.V D.L → L) : K :=
  (∏ v, -B ⁅x (.inl (v, 0)), x (.inl (v, 1))⁆ (x (.inl (v, 2)))) *
    ∏ s, F s ((D.legs s).map fun l => ρ s (x (.inr l))).prod

/-- The product is linear in every element. -/
theorem isLinearMap_factorProd [DecidableEq (HalfEdge D.V D.L)] (x : HalfEdge D.V D.L → L)
    (h : HalfEdge D.V D.L) :
    IsLinearMap K fun y => factorProd B ρ F D (Function.update x h y) := by
  classical
  rcases h with ⟨v, i⟩ | l
  · have h1 (y : L) : factorProd B ρ F D (Function.update x (.inl (v, i)) y) =
        -B ⁅Function.update (fun j => x (.inl (v, j))) i y 0,
          Function.update (fun j => x (.inl (v, j))) i y 1⁆
          (Function.update (fun j => x (.inl (v, j))) i y 2) *
          ((∏ v ∈ univ.erase v, -B ⁅x (.inl (v, 0)), x (.inl (v, 1))⁆ (x (.inl (v, 2)))) *
            ∏ s, F s ((D.legs s).map fun l => ρ s (x (.inr l))).prod) := by
      have h2 (j : Fin 3) : Function.update x (.inl (v, i)) y (.inl (v, j)) =
          Function.update (fun j => x (.inl (v, j))) i y j := by
        by_cases hj : j = i
        · rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne (by simpa using hj)]
      have h3 {v' : D.V} (hv : v' ≠ v) (j : Fin 3) :
          Function.update x (.inl (v, i)) y (.inl (v', j)) = x (.inl (v', j)) :=
        Function.update_of_ne (by simp [hv]) _ _
      have h4 (l : D.L) : Function.update x (.inl (v, i)) y (.inr l) = x (.inr l) :=
        Function.update_of_ne (by simp) _ _
      rw [factorProd, ← mul_prod_erase univ _ (mem_univ v), mul_assoc, h2, h2, h2]
      simp only [h4]
      congr 2
      exact prod_congr rfl fun v' hv => by
        rw [h3 (ne_of_mem_erase hv), h3 (ne_of_mem_erase hv), h3 (ne_of_mem_erase hv)]
    constructor
    · intro y z
      rw [h1, h1, h1, ← add_mul]
      congr 1
      fin_cases i <;> simp [Function.update, add_comm]
    · intro r y
      rw [h1, h1, ← smul_mul_assoc]
      congr 1
      fin_cases i <;> simp [Function.update]
  · obtain ⟨s, hs⟩ := D.legs_cover l
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hs
    have hnd := D.legs_nodup s
    rw [hl] at hnd
    have h1 (y : L) : factorProd B ρ F D (Function.update x (.inr l) y) =
        F s ((l₁.map fun l => ρ s (x (.inr l))).prod * (ρ s y *
          (l₂.map fun l => ρ s (x (.inr l))).prod)) *
          ((∏ v, -B ⁅x (.inl (v, 0)), x (.inl (v, 1))⁆ (x (.inl (v, 2)))) *
            ∏ s ∈ univ.erase s, F s ((D.legs s).map fun l => ρ s (x (.inr l))).prod) := by
      have h2 (t : S) (l' : List D.L) (hl' : l ∉ l') :
          (l'.map fun m => ρ t (Function.update x (.inr l) y (.inr m))) =
            l'.map fun m => ρ t (x (.inr m)) := by
        refine List.map_congr_left fun m hm => ?_
        have hml : m ≠ l := fun e => hl' (e ▸ hm)
        rw [Function.update_of_ne (by simpa using hml)]
      have h3 : l ∉ l₁ := fun h => (List.nodup_append.1 hnd).2.2 l h l (by simp) rfl
      have h4 : l ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
      rw [factorProd, ← mul_prod_erase univ _ (mem_univ s), mul_left_comm, hl, List.map_append,
        List.map_cons, List.prod_append, List.prod_cons, h2 s l₁ h3, h2 s l₂ h4,
        Function.update_self]
      congr 2
      · exact prod_congr rfl fun v _ => by
          rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
            Function.update_of_ne (by simp)]
      · exact prod_congr rfl fun t ht => by
          rw [h2 t _ fun h => D.legs_disjoint t s (ne_of_mem_erase ht) h hs]
    constructor
    · intro y z
      rw [h1, h1, h1, ← add_mul, ← map_add, ← mul_add, ← add_mul, ← map_add]
    · intro r y
      rw [h1, h1, ← smul_mul_assoc, map_smul, smul_mul_assoc, mul_smul_comm, map_smul]

/-- The product of the factors of the vertices and of the components of a diagram, as a multilinear
map of the elements of the Lie algebra at the half-edges. -/
def factorMultilinear : MultilinearMap K (fun _ : HalfEdge D.V D.L => L) K where
  toFun := factorProd B ρ F D
  map_update_add' x h := (isLinearMap_factorProd B ρ F D x h).map_add
  map_update_smul' x h := (isLinearMap_factorProd B ρ F D x h).map_smul

end factors

end Published3.LieWeight
