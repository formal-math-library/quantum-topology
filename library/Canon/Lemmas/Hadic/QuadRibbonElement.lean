/-
The functions on ℤ/2 × ℤ/2 over a power series ring: the Drinfeld element, the laws of a ribbon
element in coordinates, the characters, and the involution that exchanges the two coordinates.
-/
import Canon.Lemmas.Hadic.QuadBot
import Canon.Lemmas.Hadic.QuadRibbon
import Canon.Lemmas.Hadic.RibbonLaws

/-!
# The ribbon elements of the functions on `ℤ/2 × ℤ/2`

For the quasitriangular Hopf algebra `Hadic.QuadFun k` of functions on `ℤ/2 × ℤ/2` with values
in `k⟦X⟧`, with the universal R-matrix `R = 1 - 2 e ⊗̂ e'` of `Hadic.QuadFun.rMatrix`:

* `Hadic.QuadFun.drinfeldElement_rMatrix`: for any linear map `S` in place of the antipode the
  element `∑ S(R₂) R₁` is `S(1) - 2 S(e') e`; for the antipode, the identity, it is the function
  `a ↦ (-1)^(a₁ a₂)` (`Hadic.QuadFun.drinfeldElement_id_rMatrix`).
* `Hadic.QuadFun.comm_rMatrix_mul_rMatrix_mul_comul_eq_tmul_iff`: the law
  `R₂₁ R Δ(v) = v ⊗̂ v` says that `(-1)^(a₁ b₂ + a₂ b₁) v(a + b) = v(a) v(b)` for all `a`, `b`.
* `Hadic.QuadFun.chiSgn_mul_ribbon_add`: the function `a ↦ (-1)^(a₁ a₂)` satisfies this law, and
  so do its products with the characters `χ_c` (`Hadic.QuadFun.chi_add`).
* `Hadic.QuadFun.swapStarRing`: the involution `f ↦ f ∘ swap`, for which the functions on
  `ℤ/2 × ℤ/2` are a Hopf-∗-algebra with unitary R-matrix
  (`Hadic.QuadFun.comm_funLeft_swap_rMatrix`).
-/

open PowerSeries TensorProduct

namespace Hadic.QuadFun

open Quad

variable (k : Type*) [CommRing k]

attribute [local instance] isAdicComplete

/-- The tensor `f ⊗̂ g` of two functions is the combination of the tensors `δ_a ⊗̂ δ_b` with the
coefficients `f(a) g(b)`. -/
theorem tmul_eq_sum (f g : QuadFun k) :
    tmul k f g = ∑ a, ∑ b, (f a * g b) • tmul k (dirac k a) (dirac k b) := by
  conv_lhs => rw [← sum_smul_dirac k f, ← sum_smul_dirac k g]
  rw [sum_tmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_tmul, tmul_smul, smul_smul]

/-- The element `R₂₁ R Δ(v)` is the combination of the tensors `δ_a ⊗̂ δ_b` with the coefficients
`(-1)^(a₁ b₂ + a₂ b₁) v(a + b)`. -/
theorem comm_rMatrix_mul_rMatrix_mul_comul (v : QuadFun k) :
    completedTensorComm k (QuadFun k) (QuadFun k) (rMatrix k) * rMatrix k * comul k v =
      ∑ a, ∑ b, ((chiSgn a b : k⟦X⟧) * v (a + b)) • tmul k (dirac k a) (dirac k b) := by
  have h : completedTensorComm k (QuadFun k) (QuadFun k) (rMatrix k) * rMatrix k =
      ∑ a, ∑ b, (chiSgn a b : k⟦X⟧) • tmul k (dirac k a) (dirac k b) := by
    rw [comm_rMatrix_mul_rMatrix]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [← sum_smul_dirac k (chi k a), tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tmul_smul]
    rfl
  rw [h, comul_apply, sum_smul_tmul_mul]

/-- The law `R₂₁ R Δ(v) = v ⊗̂ v` of a ribbon element, in coordinates:
`(-1)^(a₁ b₂ + a₂ b₁) v(a + b) = v(a) v(b)` for all `a` and `b`. -/
theorem comm_rMatrix_mul_rMatrix_mul_comul_eq_tmul_iff (v : QuadFun k) :
    completedTensorComm k (QuadFun k) (QuadFun k) (rMatrix k) * rMatrix k * comul k v =
        tmul k v v ↔
      ∀ a b : Quad, (chiSgn a b : k⟦X⟧) * v (a + b) = v a * v b := by
  rw [comm_rMatrix_mul_rMatrix_mul_comul, tmul_eq_sum]
  constructor
  · intro h a b
    have h' := congrArg (completedTensorForm k (LinearMap.proj a) (LinearMap.proj b)) h
    rwa [completedTensorForm_proj_sum_smul_tmul, completedTensorForm_proj_sum_smul_tmul] at h'
  · intro h
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h a b]

/-- The coproduct `Δ(v)` equals `v ⊗̂ v` exactly when `v(a + b) = v(a) v(b)` for all `a` and
`b`. -/
theorem comul_eq_tmul_iff (v : QuadFun k) :
    comul k v = tmul k v v ↔ ∀ a b : Quad, v (a + b) = v a * v b := by
  rw [comul_apply, tmul_eq_sum]
  constructor
  · intro h a b
    have h' := congrArg (completedTensorForm k (LinearMap.proj a) (LinearMap.proj b)) h
    rwa [completedTensorForm_proj_sum_smul_tmul, completedTensorForm_proj_sum_smul_tmul] at h'
  · intro h
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h a b]

/-- For a linear map `S` in place of the antipode, the element `∑ S(R₂) R₁` of the universal
R-matrix `R = 1 - 2 e ⊗̂ e'` is `S(1) - 2 S(e') e`. -/
theorem drinfeldElement_rMatrix (S : QuadFun k →ₗ[k⟦X⟧] QuadFun k) :
    drinfeldElement k S (rMatrix k) = S 1 + (-2 : k⟦X⟧) • (S (sndOne k) * fstOne k) := by
  rw [rMatrix_eq, ← tmul_one_one]
  have h : ∀ z w : completedTensor k (QuadFun k) (QuadFun k),
      drinfeldElement k S (z + (-2 : k⟦X⟧) • w) =
        drinfeldElement k S z + (-2 : k⟦X⟧) • drinfeldElement k S w := fun z w => by
    unfold drinfeldElement
    rw [map_add, map_smul]
  rw [h, drinfeldElement_tmul, drinfeldElement_tmul, mul_one]

/-- The Drinfeld element of the functions on `ℤ/2 × ℤ/2`, whose antipode is the identity, is the
function `a ↦ (-1)^(a₁ a₂)`. -/
theorem drinfeldElement_id_rMatrix :
    drinfeldElement k LinearMap.id (rMatrix k) = ribbon k := by
  rw [drinfeldElement_rMatrix]
  funext a
  have h : ∀ a : Quad, sgn a a = 1 + (-2) * ((a.2.val : ℤ) * (a.1.val : ℤ)) := by decide
  change (1 : k⟦X⟧) + (-2 : k⟦X⟧) * (((a.2.val : ℤ) : k⟦X⟧) * ((a.1.val : ℤ) : k⟦X⟧)) =
    ((sgn a a : ℤ) : k⟦X⟧)
  rw [h a]
  push_cast
  ring

/-- The function `v : a ↦ (-1)^(a₁ a₂)` satisfies
`(-1)^(a₁ b₂ + a₂ b₁) v(a + b) = v(a) v(b)`. -/
theorem chiSgn_mul_ribbon_add (a b : Quad) :
    (chiSgn a b : k⟦X⟧) * ribbon k (a + b) = ribbon k a * ribbon k b := by
  have h : ∀ a b : Quad, chiSgn a b * sgn (a + b) (a + b) = sgn a a * sgn b b := by decide
  change ((chiSgn a b : ℤ) : k⟦X⟧) * ((sgn (a + b) (a + b) : ℤ) : k⟦X⟧) =
    ((sgn a a : ℤ) : k⟦X⟧) * ((sgn b b : ℤ) : k⟦X⟧)
  rw [← Int.cast_mul, h, Int.cast_mul]

/-- The characters `χ_c` are multiplicative: `χ_c(a + b) = χ_c(a) χ_c(b)`. -/
theorem chi_add (c a b : Quad) : chi k c (a + b) = chi k c a * chi k c b := by
  have h : ∀ c a b : Quad, chiSgn c (a + b) = chiSgn c a * chiSgn c b := by decide
  change ((chiSgn c (a + b) : ℤ) : k⟦X⟧) = ((chiSgn c a : ℤ) : k⟦X⟧) * ((chiSgn c b : ℤ) : k⟦X⟧)
  rw [h, Int.cast_mul]

/-- The characters `χ_c` take the value `1` at `0`. -/
theorem chi_zero (c : Quad) : chi k c 0 = 1 := by
  have h : ∀ c : Quad, chiSgn c 0 = 1 := by decide
  change ((chiSgn c 0 : ℤ) : k⟦X⟧) = 1
  rw [h, Int.cast_one]

/-- The characters `χ_c` are their own inverses. -/
theorem chi_mul_chi (c : Quad) : chi k c * chi k c = 1 := by
  funext a
  have h : ∀ c a : Quad, chiSgn c a * chiSgn c a = 1 := by decide
  change ((chiSgn c a : ℤ) : k⟦X⟧) * ((chiSgn c a : ℤ) : k⟦X⟧) = 1
  rw [← Int.cast_mul, h, Int.cast_one]

/-- The value of the character `χ_(0,1)` at `a` is `(-1)^(a₁)`: it is `-1` at `(1, 0)`. -/
theorem chi_zero_one_one_zero : chi k (0, 1) (1, 0) = -1 := by
  have h : chiSgn (0, 1) (1, 0) = -1 := by decide
  change ((chiSgn (0, 1) (1, 0) : ℤ) : k⟦X⟧) = -1
  rw [h, Int.cast_neg, Int.cast_one]

/-- The function `a ↦ (-1)^(a₁ a₂)` takes the value `1` at `(1, 0)`. -/
theorem ribbon_one_zero : ribbon k (1, 0) = 1 := by
  have h : sgn (1, 0) (1, 0) = 1 := by decide
  change ((sgn (1, 0) (1, 0) : ℤ) : k⟦X⟧) = 1
  rw [h, Int.cast_one]

/-- The function `a ↦ (-1)^(a₁ a₂)` takes the value `1` at `(0, 1)`. -/
theorem ribbon_zero_one : ribbon k (0, 1) = 1 := by
  have h : sgn (0, 1) (0, 1) = 1 := by decide
  change ((sgn (0, 1) (0, 1) : ℤ) : k⟦X⟧) = 1
  rw [h, Int.cast_one]

/-- The function `a ↦ (-1)^(a₁ a₂)` is unchanged when the two coordinates are exchanged. -/
theorem ribbon_swap (a : Quad) : ribbon k a.swap = ribbon k a := by
  have h : ∀ a : Quad, sgn a.swap a.swap = sgn a a := by decide
  change ((sgn a.swap a.swap : ℤ) : k⟦X⟧) = ((sgn a a : ℤ) : k⟦X⟧)
  rw [h]

/-- In the power series over a ring in which `2 ≠ 0`, `-1 ≠ 1`. -/
theorem neg_one_ne_one (h2 : (2 : k) ≠ 0) : (-1 : k⟦X⟧) ≠ 1 := by
  intro h
  have h1 := congrArg (constantCoeff (R := k)) h
  rw [map_neg, map_one] at h1
  exact h2 (by linear_combination -h1)

/-- The involution `f ↦ f ∘ swap` of the functions on `ℤ/2 × ℤ/2`, where `swap` exchanges the
two coordinates.  With it the functions on `ℤ/2 × ℤ/2` are a Hopf-∗-algebra over `k⟦X⟧` with the
trivial involution of the scalars. -/
@[reducible] noncomputable def swapStarRing : StarRing (QuadFun k) where
  star f := fun a => f a.swap
  star_involutive f := by
    funext a
    simp
  star_mul f g := by
    funext a
    simp [mul_comm]
  star_add f g := rfl

/-- The involution `f ↦ f ∘ swap` as a linear map. -/
theorem funLeft_swap_apply (f : QuadFun k) (a : Quad) :
    LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) f a = f a.swap :=
  rfl

/-- The universal R-matrix is unitary for the involution `f ↦ f ∘ swap`: the image `R*` of
`R = ∑ R₁ ⊗̂ R₂` under `ξ ⊗̂ η ↦ η* ⊗̂ ξ*` is `R`, which is its own inverse. -/
theorem comm_funLeft_swap_rMatrix :
    completedTensorComm k (QuadFun k) (QuadFun k)
        (completionLinearMap k (TensorProduct.map
          (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad))
          (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad))) (rMatrix k)) =
      rMatrix k := by
  have hf : LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) (fstOne k) = sndOne k := rfl
  have hs : LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) (sndOne k) = fstOne k := rfl
  have h1 : LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad) (1 : QuadFun k) = 1 := rfl
  rw [rMatrix_eq, ← tmul_one_one, map_add, map_smul, completionLinearMap_map_tmul,
    completionLinearMap_map_tmul, hf, hs, h1, map_add, map_smul, completedTensorComm_tmul,
    completedTensorComm_tmul]

end Hadic.QuadFun
