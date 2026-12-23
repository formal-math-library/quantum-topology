/-
Sums of the dimensions of multiplicity spaces over the simple objects of a modular category.
-/
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.SymbolProduct
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.SemisimpleSpherical

/-!
# Sums over the simple objects at a triple line

Along a triple line of a shadow three colours meet in the space of vectors in their tensor product.
The dimensions of these spaces are summed over one colour, weighted by its dimension and by a power
of its twist.

## Main results

* `FurtherTheory.finsum_ribbonScalarDim_mul_finrank`: without the twist.
* `FurtherTheory.finsum_twistScalar_mul_finrank`: with the twist, an entry of the S-matrix.
-/

open CategoryTheory
open MonoidalCategory TensorCat CategoryTheory.Semisimple

universe w v u

namespace FurtherTheory

/-- A sum over triples, the first entry in the inner sum. -/
theorem finsum_fin_three {M α : Type*} [AddCommMonoid M] [Finite α] (f : α → α → α → M) :
    ∑ᶠ a : Fin 3 → α, f (a 0) (a 1) (a 2) = ∑ᶠ (b) (c) (a), f a b c := by
  have := Fintype.ofFinite α
  let e : (Fin 3 → α) ≃ α × α × α :=
    ⟨fun a => (a 1, a 2, a 0), fun p => ![p.2.2, p.1, p.2.1], fun a => by
      ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  simp only [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv e _ (fun p => f p.2.2 p.1 p.2.1) fun _ => rfl).trans
    ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _))

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} [IsFusion k C]

/-- The vectors in the products of the simple objects with `W`, weighted by the dimensions, add up
to the dimension of `W`. -/
theorem finsum_ribbonScalarDim_mul_finrank (hC : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (W : C) :
    ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.out *
        (Module.finrank k (𝟙_ C ⟶ a.out ⊗ W) : k) = ribbonScalarDim k θ W := by
  obtain ⟨⟨hF, hθ⟩, _, -⟩ := hC
  obtain ⟨_, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  have := Fintype.ofFinite (SimpleClass C)
  rw [finsum_eq_sum_of_fintype]
  exact TetrahedralSymbol.sum_ribbonScalarDim_mul_finrank hθ SimpleClass.homOrthogonal_out
    (fun a => exists_eq_smul_id_of_surjective_algebraMap (hS a.out inferInstance).2)
    (nonempty_decomposition_out k) SimpleClass.id_out_ne_zero W

/-- The vectors in the products of the simple objects with `b` and `c`, weighted by the dimensions
and the twists, add up to the entry of the S-matrix at `b` and `c` times their twists. -/
theorem finsum_twistScalar_mul_finrank [IsAlgClosed k] (hC : IsModular k θ) (b c : SimpleClass C) :
    ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.out * twistScalar k θ a.out *
        (Module.finrank k (𝟙_ C ⟶ a.out ⊗ (b.out ⊗ c.out)) : k) =
      twistScalar k θ b.out * twistScalar k θ c.out * sMatrix k θ b c := by
  obtain ⟨⟨hF, hθ⟩, _, -⟩ := hC
  obtain ⟨_, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  have := Fintype.ofFinite (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, hθ.1.twistScalar_mul_twistScalar_mul_sMatrix k]
  refine Fintype.sum_equiv (SimpleClass.dual_involutive k).toPerm _ _ fun a => ?_
  have e := (SimpleClass.nonempty_dual_out_iso k a ((a.out)ᘁ : C)).some
  have h : Module.finrank k (𝟙_ C ⟶ a.out ⊗ (b.out ⊗ c.out)) =
      fusionCoeff k b.out c.out (SimpleClass.dual k a).out :=
    ((Linear.homCongr k (e ≪≫ (ρ_ _).symm) (Iso.refl _)).trans
      (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) a.out ((a.out)ᘁ : C) _)).finrank_eq.symm
  rw [h, ← hθ.twistScalar_dual_out k, ← hθ.ribbonScalarDim_dual_out k, mul_comm,
    mul_comm (ribbonScalarDim ..)]
  rfl

end FurtherTheory
