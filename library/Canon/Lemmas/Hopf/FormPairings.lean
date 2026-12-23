/-
Pairings between Hopf algebras, their duals and their co-opposites: identities for products.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.DoubleToQuasitriangular
import Canon.Lemmas.Hopf.OpCop

/-!
# Forms paired with elements

The evaluation of forms on `H`, read on `H*cop,op × Hcop`, the pairings with the forms on a Hopf
algebra `K` that linear maps into `K` give, and what products and coproducts do to them.  These
identities use no notion of doublet or triplet.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- The co-opposite of a finite-dimensional algebra is finite-dimensional. -/
instance Cop.instModuleFinite : Module.Finite k (Cop k H) :=
  inferInstanceAs (Module.Finite k H)

/-- A product of two forms on a tensor, by the evaluation `H* ⊗ H* → (H ⊗ H)*`. -/
theorem mul'_map_eq_dualDistrib (f g : Dual k H) (t : H ⊗[k] H) :
    LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k H f) (Dual.linearEquiv k H g) t) =
      Dual.dualDistrib k H (f ⊗ₜ g) t := by
  induction t with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Exchanging the legs exchanges two forms. -/
theorem mul'_map_comm {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] k) (g : N →ₗ[k] k) (t : N ⊗[k] M) :
    LinearMap.mul' k k (TensorProduct.map f g (TensorProduct.comm k N M t)) =
      LinearMap.mul' k k (TensorProduct.map g f t) := by
  induction t with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The evaluation of the forms on `H`, read on `H*cop,op × Hcop`. -/
def evalPairing : OpCop k (Dual k H) →ₗ[k] Cop k H →ₗ[k] k :=
  (Dual.linearEquiv k H).toLinearMap

/-- The pairing `(h, p) ↦ p (f₂ h)` on `Hcop × K*`. -/
def rightPairing (f₂ : H →ₗ[k] K) : Cop k H →ₗ[k] Dual k K →ₗ[k] k :=
  (f₂.dualMap ∘ₗ (Dual.linearEquiv k K).toLinearMap).flip

/-- The pairing `(p, f) ↦ p (f₁ f)` on `K* × H*cop,op`. -/
def leftPairing (f₁ : Dual k H →ₗ[k] K) : Dual k K →ₗ[k] OpCop k (Dual k H) →ₗ[k] k :=
  f₁.dualMap ∘ₗ (Dual.linearEquiv k K).toLinearMap

/-- The coproduct of a form at a pair of elements. -/
theorem mul'_map_dual_comul (p : Dual k K) {M : Type*} [AddCommGroup M] [Module k M]
    (f g : M →ₗ[k] K) (x y : M) :
    LinearMap.mul' k k (TensorProduct.map
      ((LinearMap.applyₗ (f x)) ∘ₗ (Dual.linearEquiv k K).toLinearMap)
      ((LinearMap.applyₗ (g y)) ∘ₗ (Dual.linearEquiv k K).toLinearMap) (Dual.comul k K p)) =
      p (f x * g y) := by
  rw [← Dual.dualDistrib_comul_tmul k K p (f x) (g y)]
  generalize Dual.comul k K p = t
  induction t with
  | zero => simp
  | tmul a b => rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The evaluation of a product of forms. -/
theorem mul'_map_comm_comul_eval (x y : Dual k H) (b : H) :
    Dual.linearEquiv k H (y * x) b = LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k H x)
      (Dual.linearEquiv k H y) (TensorProduct.comm k H H (Coalgebra.comul (R := k) b))) := by
  rw [mul'_map_comm, mul'_map_eq_dualDistrib]
  exact Dual.mul_apply_eq_dualDistrib y x b

/-- A form at a product, by the coproduct of forms with exchanged legs. -/
theorem mul'_map_comm_dual_comul (x : Dual k H) {M : Type u} [AddCommGroup M] [Module k M]
    (f g : M →ₗ[k] H) (u v : M) :
    Dual.linearEquiv k H x (f u * g v) = LinearMap.mul' k k (TensorProduct.map
      ((LinearMap.applyₗ (g v)) ∘ₗ (Dual.linearEquiv k H).toLinearMap)
      ((LinearMap.applyₗ (f u)) ∘ₗ (Dual.linearEquiv k H).toLinearMap)
      (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H x))) := by
  rw [mul'_map_comm, mul'_map_dual_comul]
  rfl

/-- A product of forms at the image of a map of coalgebras. -/
theorem mul_apply_map {M : Type u} [AddCommGroup M] [Module k M] (f : M →ₗ[k] K) (p q : Dual k K)
    (x : M) (t : M ⊗[k] M) (ht : Coalgebra.comul (R := k) (f x) = TensorProduct.map f f t) :
    Dual.linearEquiv k K (p * q) (f x) =
      LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k K p ∘ₗ f)
        (Dual.linearEquiv k K q ∘ₗ f) t) := by
  refine (Dual.mul_apply_eq_dualDistrib p q (f x)).trans ?_
  rw [ht]
  clear ht
  induction t with
  | zero => simp
  | tmul u v => rfl
  | add s t hs ht' => simp only [map_add, hs, ht']

/-- A decomposition of a tensor with exchanged legs. -/
theorem sum_tmul_swap {M : Type u} [AddCommGroup M] [Module k M] {ι : Type*} (s : Finset ι)
    (l r : ι → M) (w : M ⊗[k] M) (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = TensorProduct.comm k M M w) :
    ∑ i ∈ s, r i ⊗ₜ[k] l i = w := by
  rw [← (TensorProduct.comm k M M).symm_apply_apply w, ← h, map_sum]
  rfl

/-- A decomposition of the coproduct of a form, at a pair of elements. -/
theorem sum_apply_mul_apply {ι : Type*} (p : Dual k K) (s : Finset ι) (l r : ι → Dual k K)
    (hp : ∑ i ∈ s, l i ⊗ₜ[k] r i = Dual.comul k K p) (x y : K) :
    ∑ i ∈ s, l i x * r i y = p (x * y) := by
  rw [← Dual.dualDistrib_comul_tmul k K p x y, ← hp, map_sum, LinearMap.sum_apply]
  rfl

/-- The identity between the three pairings, for arbitrary decompositions of the coproducts. -/
theorem sum_pairings_eq (f₁ : Dual k H →ₗ[k] K) (f₂ : H →ₗ[k] K) {ι κ μ : Type*}
    (a : Dual k H) (I : Finset ι) (al ar : ι → Dual k H)
    (ha : ∑ i ∈ I, ar i ⊗ₜ[k] al i = Dual.comul k H a)
    (J : Finset κ) (bl br : κ → H)
    (hb : ∑ j ∈ J, f₂ (br j) * f₁ (translate k (bl j) 1 a) =
      ∑ j ∈ J, f₁ (translate k 1 (br j) a) * f₂ (bl j))
    (c : Dual k K) (L : Finset μ) (cl cr : μ → Dual k K)
    (hc : ∑ l ∈ L, cl l ⊗ₜ[k] cr l = Dual.comul k K c) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ L, ar i (bl j) * cl l (f₂ (br j)) * cr l (f₁ (al i))) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ L, al i (br j) * cr l (f₂ (bl j)) * cl l (f₁ (ar i)) := by
  have hq : ∀ x y : H, ∑ i ∈ I, ar i x * al i y = a (x * y) :=
    sum_apply_mul_apply (K := H) a I ar al ha
  have hw : ∀ x y : K, ∑ l ∈ L, cl l x * cr l y = c (x * y) :=
    sum_apply_mul_apply (K := K) c L cl cr hc
  have e₁ : ∀ x : H, ∑ i ∈ I, ar i x • al i = translate k x 1 a := fun x => Dual.ext fun y => by
    rw [translate_apply, mul_one, Dual.finsetSum_apply, ← hq x y]
    rfl
  have e₂ : ∀ x : H, ∑ i ∈ I, al i x • ar i = translate k 1 x a := fun x => Dual.ext fun y => by
    rw [translate_apply, one_mul, Dual.finsetSum_apply, ← hq y x]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key := congrArg (Dual.linearEquiv k K c) hb
  rw [map_sum, map_sum] at key
  simp only [← e₁, ← e₂, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, Dual.linearEquiv_apply, ← hw, Finset.smul_sum, smul_eq_mul] at key
  rw [Finset.sum_comm, Finset.sum_comm (s := I)]
  simp only [mul_assoc]
  refine key.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => congrArg _ (mul_comm _ _)

section Antipode

/-- The evaluation after the antipode, at a product of the first algebra. -/
theorem antipodeEval_mul_left (x y : H) (a : Dual k H) :
    Dual.linearEquiv k H a (HopfAlgebra.antipode k (x * y)) =
      LinearMap.mul' k k (TensorProduct.map
        ((LinearMap.applyₗ (HopfAlgebra.antipode k x)) ∘ₗ (Dual.linearEquiv k H).toLinearMap)
        ((LinearMap.applyₗ (HopfAlgebra.antipode k y)) ∘ₗ (Dual.linearEquiv k H).toLinearMap)
        (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H a))) := by
  rw [HopfAlgebra.antipode_mul_antidistrib, mul'_map_comm, mul'_map_dual_comul]
  rfl

/-- The evaluation after the antipode, at a product of forms. -/
theorem antipodeEval_mul_right [Coalgebra.IsCocomm k H] (x : H) (b c : Dual k H) :
    Dual.linearEquiv k H (c * b) (HopfAlgebra.antipode k x) =
      LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k H c ∘ₗ HopfAlgebra.antipode k)
        (Dual.linearEquiv k H b ∘ₗ HopfAlgebra.antipode k) (comul (R := k) x)) :=
  mul_apply_map (HopfAlgebra.antipode k) c b x _
    (by rw [Hopf.comul_antipode, Coalgebra.comm_comul])

end Antipode

end Hopf
