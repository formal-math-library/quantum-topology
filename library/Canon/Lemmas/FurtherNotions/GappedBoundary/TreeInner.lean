/-
Inner products of diagrams with two trivalent vertices.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.TensorCore
import Canon.Lemmas.TensorCat.CStar.Inner

/-!
# Inner products of diagrams with two vertices

A diagram with two trivalent vertices and an inner edge of any label is a family of tensors of pairs
of morphisms. Its inner product is that of the morphism which it stands for, up to a factor that
does not depend on the label of the inner edge.

* `FurtherNotions.GappedBoundary.weight_mul_weight`: the factors of the two vertices.
* `FurtherNotions.GappedBoundary.endScalar_comp_comp`: the scalar of one vertex taken out of the other.
* `FurtherNotions.GappedBoundary.inner_eq_of_tmul`: the inner product of two diagrams.
-/

noncomputable section

namespace FurtherNotions.GappedBoundary

open CategoryTheory TensorCat
open scoped TensorProduct

/-- The weights of the two vertices of a diagram with three outer edges: that of the edge in the
middle cancels. -/
theorem weight_mul_weight {k n p q : ℝ} (hk : 0 < k) (hp : 0 < p) :
    k / √(k * p) * (n / √(n * k * q)) = n / √(n * (p * q)) := by
  rw [div_mul_div_comm, ← Real.sqrt_mul (by positivity),
    show k * p * (n * k * q) = k ^ 2 * (n * (p * q)) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hk.le, mul_div_mul_left _ _ hk.ne']

variable {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]

/-- The scalar of an endomorphism through a scalar. -/
theorem endScalar_comp_comp {X n : D} [Simple n] (z : ℂ) (β : n ⟶ X) (β' : X ⟶ n) :
    endScalar ℂ (β ≫ (z • 𝟙 X) ≫ β') = z * endScalar ℂ (β ≫ β') := by
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    endScalar_smul (IsLocallyFinite.bijective_algebraMap_end ℂ n)]

/-- The inner product of sums of products is that of the morphisms that they give, up to a factor
`w`, if this holds for products of vectors with the same label and those with different labels give
orthogonal morphisms. -/
theorem inner_eq_of_tmul [DaggerCategory D] {n : D} [Simple n] {I : Type*} [Fintype I]
    {A B : I → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, Module ℂ (B k)] {c : ∀ k, InnerProductSpace.Core ℂ (A k)}
    {d : ∀ k, InnerProductSpace.Core ℂ (B k)} {T : D} {e : ∀ k, A k ⊗[ℂ] B k →ₗ[ℂ] (n ⟶ T)} {w : ℂ}
    (h : ∀ k α α' β β', (c k).inner α α' * (d k).inner β β' =
      w * daggerInner (e k (α' ⊗ₜ β')) (e k (α ⊗ₜ β)))
    (h' : ∀ k l, k ≠ l → ∀ α β γ δ, daggerInner (e k (α ⊗ₜ β)) (e l (γ ⊗ₜ δ)) = 0)
    (x y : ∀ k, A k ⊗[ℂ] B k) :
    (InnerProductSpace.Core.pi fun k => (c k).tensor (d k)).inner x y =
      w * daggerInner (∑ k, e k (y k)) (∑ k, e k (x k)) := by
  classical
  have h0 (u : n ⟶ T) : daggerInner u 0 = 0 := by
    rw [daggerInner, map_zero, Limits.comp_zero, endScalar_zero]
  have hne (k l) (hkl : k ≠ l) (s : A k ⊗[ℂ] B k) (t : A l ⊗[ℂ] B l) :
      daggerInner (e k s) (e l t) = 0 := by
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, daggerInner_zero_left]
    | tmul α β =>
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, h0]
      | tmul γ δ => exact h' k l hkl α β γ δ
      | add t t' ht ht' => rw [map_add, daggerInner_add_right, ht, ht', add_zero]
    | add s s' hs hs' => rw [map_add, daggerInner_add_left, hs, hs', add_zero]
  have heq (k) (s t : A k ⊗[ℂ] B k) :
      ((c k).tensor (d k)).inner s t = w * daggerInner (e k t) (e k s) := by
    induction s using TensorProduct.induction_on with
    | zero => rw [InnerProductSpace.Core.inner_zero_left', map_zero, h0, mul_zero]
    | tmul α β =>
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [InnerProductSpace.Core.inner_zero_right', map_zero, daggerInner_zero_left, mul_zero]
      | tmul γ δ => exact (InnerProductSpace.Core.tensor_tmul _ _ _ _ _ _).trans (h k α γ β δ)
      | add t t' ht ht' =>
        rw [InnerProductSpace.Core.inner_add_right', map_add, daggerInner_add_left, mul_add, ht,
          ht']
    | add s s' hs hs' =>
      rw [((c k).tensor (d k)).add_left, map_add, daggerInner_add_right, mul_add, hs, hs']
  have hsum (u : n ⟶ T) (v : I → (n ⟶ T)) :
      daggerInner u (∑ k, v k) = ∑ k, daggerInner u (v k) := by
    rw [← conj_daggerInner, daggerInner_sum_left, map_sum]
    exact Finset.sum_congr rfl fun _ _ => conj_daggerInner _ _
  rw [daggerInner_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => (heq k _ _).trans (congrArg _ ?_)
  rw [hsum, Finset.sum_eq_single k]
  · exact fun l _ hl => hne k l hl.symm _ _
  · exact fun hk => absurd (Finset.mem_univ _) hk

end FurtherNotions.GappedBoundary
