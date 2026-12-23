/-
Iterated coproducts of an element, contracted with a multilinear form.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Sums over the legs of an iterated coproduct

For a finite-dimensional coalgebra `C` and a multilinear form `G` of `n` arguments,
`HandleCalculus.legSum n G x` is `∑ G (x₁, …, x_n)` for `Δ^(n) x = ∑ x₁ ⊗ ⋯ ⊗ x_n`.  It is
written in coordinates of the chosen basis, as the contractions of trisection data are, and is
computed by splitting off the first leg.

## Main results

* `HandleCalculus.legSum_succ`: the first leg splits off.
* `HandleCalculus.legSum_mul`: in a bialgebra the legs of a product are products of legs.
-/

open Coalgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

variable {k : Type*} [Field k] {C D : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
  [FiniteDimensional k C] [AddCommGroup D] [Module k D] [Coalgebra k D] [FiniteDimensional k D]

/-- The convolution product of the coordinate forms with the indices `a 0, …, a (n - 1)`. -/
def coordProd {n : ℕ} (a : Fin n → Fin (Module.finrank k C)) : WithConv (C →ₗ[k] k) :=
  (List.ofFn fun j => toConv ((Module.finBasis k C).coord (a j))).prod

/-- The linear form `x ↦ ∑ G (x₁, …, x_n)` on `C`, for the legs of `Δ^(n) x`. -/
def legSum (n : ℕ) (G : MultilinearMap k (fun _ : Fin n => C) k) : C →ₗ[k] k :=
  ∑ a : Fin n → Fin (Module.finrank k C),
    G (fun j => Module.finBasis k C (a j)) • (coordProd a).ofConv

/-- The value of `legSum` in coordinates. -/
theorem legSum_apply {n : ℕ} (G : MultilinearMap k (fun _ : Fin n => C) k) (x : C) :
    legSum n G x = ∑ a : Fin n → Fin (Module.finrank k C),
      coordProd a x * G (fun j => Module.finBasis k C (a j)) := by
  simp [legSum, mul_comm]

/-- Without legs the element is replaced by its counit. -/
theorem legSum_zero (G : MultilinearMap k (fun _ : Fin 0 => C) k) (x : C) :
    legSum 0 G x = counit (R := k) x * G ![] := by
  rw [legSum_apply, Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin (Module.finrank k C))]
  simp [coordProd, LinearMap.convOne_def, Subsingleton.elim (fun j => Module.finBasis k C _) ![]]

/-- The first leg of the iterated coproduct splits off. -/
theorem legSum_succ {n : ℕ} (G : MultilinearMap k (fun _ : Fin (n + 1) => C) k) (x : C)
    {κ : Type*} (s : Finset κ) (l r : κ → C) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul x) :
    legSum (n + 1) G x = ∑ i ∈ s, legSum n (G.curryLeft (l i)) (r i) := by
  classical
  have hsplit : ∀ (i₀ : Fin (Module.finrank k C)) (a : Fin n → Fin (Module.finrank k C)),
      coordProd (Fin.cons i₀ a : Fin (n + 1) → _) x =
        ∑ i ∈ s, (Module.finBasis k C).coord i₀ (l i) * coordProd a (r i) := by
    intro i₀ a
    rw [coordProd, List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.convMul_apply, ← hs, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  simp only [legSum_apply]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin (Module.finrank k C)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, hsplit, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← (Module.finBasis k C).sum_repr (l i)]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [MultilinearMap.curryLeft_apply, Module.Basis.coord_apply,
    show (fun j => Module.finBasis k C ((Fin.cons i₀ a : Fin (n + 1) → _) j)) =
      Fin.cons (Module.finBasis k C i₀) (fun j => Module.finBasis k C (a j)) from
      funext fun j => Fin.cases rfl (fun _ => rfl) j]
  ring

/-- `legSum` is linear in the form. -/
theorem legSum_sum {n : ℕ} {κ : Type*} (s : Finset κ) (c : κ → k)
    (G : κ → MultilinearMap k (fun _ : Fin n => C) k) (x : C) :
    legSum n (∑ i ∈ s, c i • G i) x = ∑ i ∈ s, c i * legSum n (G i) x := by
  simp only [legSum_apply, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

section Bialgebra

variable {K : Type*} [Ring K] [Bialgebra k K] [FiniteDimensional k K]

/-- The form `u ↦ legSum n (v ↦ G (u 0 * v 0, …)) y`, multilinear in `u`. -/
def legSumMulRight {n : ℕ} (G : MultilinearMap k (fun _ : Fin n => K) k) (y : K) :
    MultilinearMap k (fun _ : Fin n => K) k :=
  ∑ a : Fin n → Fin (Module.finrank k K),
    coordProd a y • G.compLinearMap fun j => LinearMap.mulRight k (Module.finBasis k K (a j))

/-- The value of `legSumMulRight`. -/
theorem legSumMulRight_apply {n : ℕ} (G : MultilinearMap k (fun _ : Fin n => K) k) (y : K)
    (u : Fin n → K) :
    legSumMulRight G y u = legSum n (G.compLinearMap fun j => LinearMap.mulLeft k (u j)) y := by
  simp [legSumMulRight, legSum_apply]

/-- In a bialgebra the legs of a product are the products of the legs. -/
theorem legSum_mul : ∀ {n : ℕ} (G : MultilinearMap k (fun _ : Fin n => K) k) (x y : K),
    legSum n G (x * y) = legSum n (legSumMulRight G y) x := by
  intro n
  induction n with
  | zero =>
    intro G x y
    rw [legSum_zero, legSum_zero, legSumMulRight_apply, legSum_zero, Bialgebra.counit_mul,
      mul_assoc, MultilinearMap.compLinearMap_apply]
    exact congrArg (fun v => _ * (_ * G v)) (Subsingleton.elim _ _)
  | succ n ih =>
    intro G x y
    have hs : ∑ p ∈ (ℛ k x).index ×ˢ (ℛ k y).index,
        ((ℛ k x).left p.1 * (ℛ k y).left p.2) ⊗ₜ[k]
          ((ℛ k x).right p.1 * (ℛ k y).right p.2) = comul (R := k) (x * y) := by
      rw [Bialgebra.comul_mul, ← (ℛ k x).eq, ← (ℛ k y).eq, Finset.sum_mul_sum,
        Finset.sum_product]
      simp
    rw [legSum_succ G _ _ _ _ hs, legSum_succ _ x _ _ _ (ℛ k x).eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hG : (legSumMulRight G y).curryLeft ((ℛ k x).left i) =
        ∑ j ∈ (ℛ k y).index, (1 : k) •
          legSumMulRight (G.curryLeft ((ℛ k x).left i * (ℛ k y).left j)) ((ℛ k y).right j) := by
      refine MultilinearMap.ext fun u => ?_
      rw [MultilinearMap.curryLeft_apply, legSumMulRight_apply,
        legSum_succ _ y _ _ _ (ℛ k y).eq, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_smul, legSumMulRight_apply]
      refine congrArg (fun H => legSum n H _) (MultilinearMap.ext fun v => ?_)
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.curryLeft_apply]
      refine congrArg G (funext fun m => ?_)
      refine Fin.cases ?_ (fun _ => ?_) m <;> simp
    rw [hG, legSum_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ih, one_mul]

end Bialgebra

end HandleCalculus

end
