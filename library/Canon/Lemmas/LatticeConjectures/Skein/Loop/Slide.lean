import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.Modular.FusionVertexWeight
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Splittings
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Trees of splittings

A splitting vertex is a splitting and a fusion vertex a fusion times `fusionWeight`. The end of a
string that slides round a corner of a splitting vertex changes the tree by the F-symbols, and
morphisms out of products of labels are determined on the trees.

## Main results

* `LatticeConjectures.Skein.Splittings.assoc_inv`: a right tree by left trees.
* `LatticeConjectures.Skein.Splittings.hom_ext`, `LatticeConjectures.Skein.Splittings.hom_ext_tree`:
  morphisms agree when they agree on the trees.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace LatticeConjectures.Skein

/-- The weight of a fusion vertex as a scalar. -/
def fusionWeight {M : Type w} [Fintype M] [DecidableEq M] (T : FusionTheory M) (a b c : M) : ℂ :=
  ((Modular.fusionVertexWeight T (a, b, c) : ℝ) : ℂ)

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

namespace Splittings

variable (σ : Splittings B θ S)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A right tree is the sum of the left trees with the conjugate F-symbols. -/
theorem assoc_inv (a b c u : M) (r : Σ q, T.V a q u × T.V b c q) :
    σ.split a r.1 u r.2.1 ≫ S a ◁ σ.split b c r.1 r.2.2 =
      ∑ l : Σ p, T.V a b p × T.V p c u, star (T.F a b c u l r) •
        (σ.split l.1 c u l.2.2 ≫ σ.split a b l.1 l.2.1 ▷ S c ≫ (α_ (S a) (S b) (S c)).hom) := by
  simp only [σ.assoc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, T.star_F_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A morphism out of a product of two labels is determined on the splittings. -/
theorem hom_ext {a b : M} {Z : C} {f g : S a ⊗ S b ⟶ Z}
    (h : ∀ c (ψ : T.V a b c), σ.split a b c ψ ≫ f = σ.split a b c ψ ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← σ.sum_fuse_split a b]
  simp only [Preadditive.sum_comp, Category.assoc, h]

omit [MonoidalLinear ℂ C] in
/-- A morphism out of a product of three labels is determined on the trees of splittings. -/
theorem hom_ext_tree {a b c : M} {Z : C} {f g : S a ⊗ S b ⊗ S c ⟶ Z}
    (h : ∀ t u (ν : T.V a t u) (μ : T.V b c t),
      σ.split a t u ν ≫ S a ◁ σ.split b c t μ ≫ f =
        σ.split a t u ν ≫ S a ◁ σ.split b c t μ ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← MonoidalCategory.whiskerLeft_id,
    ← σ.sum_fuse_split b c]
  simp only [whiskerLeft_sum, MonoidalCategory.whiskerLeft_comp, Preadditive.sum_comp,
    Category.assoc]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ =>
    congrArg _ (σ.hom_ext fun u ν => h t u ν μ)

end Splittings

end LatticeConjectures.Skein
