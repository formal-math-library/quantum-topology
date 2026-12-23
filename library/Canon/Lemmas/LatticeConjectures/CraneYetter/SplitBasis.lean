/-
The basis of the space of a coupon with four legs that is split by an inner edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Splittings

/-!
# The split basis of a coupon

The morphisms `S a ⊗ S b ⟶ S c ⊗ S d` have as basis the fusions of the source to a label followed
by the splittings of the same label into the target.

## Main definitions

* `LatticeConjectures.Skein.Splittings.couponBasis`: the basis.

## Main results

* `LatticeConjectures.Skein.Splittings.couponBasis_apply`: its vectors.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace LatticeConjectures.Skein.Splittings

universe u v w

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

variable (σ : Splittings B θ S) (a b c d : M)

/-- A fusion to a label followed by a splitting of it. -/
def couponVector (i : Σ x, T.V a b x × T.V c d x) : S a ⊗ S b ⟶ S c ⊗ S d :=
  σ.fuse i.2.1 ≫ σ.split c d i.1 i.2.2

omit [RightRigidCategory C] in
/-- The fusions followed by splittings are linearly independent. -/
theorem linearIndependent_couponVector : LinearIndependent ℂ (σ.couponVector a b c d) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun k hk i => ?_
  obtain ⟨x, φ, ψ⟩ := i
  have h := congrArg (fun f => σ.split a b x φ ≫ f) hk
  simp only [Preadditive.comp_sum, Linear.comp_smul, Limits.comp_zero, couponVector] at h
  rw [Fintype.sum_sigma, Fintype.sum_eq_single x (fun y hy => Finset.sum_eq_zero fun j _ => by
    rw [← Category.assoc, σ.hom_eq_zero (Ne.symm hy) (σ.split a b x φ ≫ σ.fuse j.1),
      Limits.zero_comp, smul_zero])] at h
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single φ (fun φ' hφ => Finset.sum_eq_zero fun j _ => by
    rw [← Category.assoc, σ.split_fuse, if_neg (Ne.symm hφ), Limits.zero_comp, smul_zero])] at h
  simp only [← Category.assoc, σ.split_fuse, if_true, Category.id_comp] at h
  exact Fintype.linearIndependent_iff.1 (σ.split c d x).linearIndependent _ h ψ

omit [RightRigidCategory C] in
/-- The fusions followed by splittings span. -/
theorem span_couponVector : ⊤ ≤ Submodule.span ℂ (Set.range (σ.couponVector a b c d)) := by
  intro f _
  rw [← Category.id_comp f, ← σ.sum_fuse_split a b, Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun φ _ => ?_
  rw [Category.assoc, ← (σ.split c d x).sum_repr (σ.split a b x φ ≫ f), Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun ψ _ => ?_
  rw [Linear.comp_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, φ, ψ⟩, rfl⟩)

/-- The basis of a coupon that is split by an inner edge. -/
def couponBasis : Module.Basis (Σ x, T.V a b x × T.V c d x) ℂ (S a ⊗ S b ⟶ S c ⊗ S d) :=
  Module.Basis.mk (σ.linearIndependent_couponVector a b c d) (σ.span_couponVector a b c d)

omit [RightRigidCategory C] in
/-- The vectors of the basis. -/
theorem couponBasis_apply (i : Σ x, T.V a b x × T.V c d x) :
    σ.couponBasis a b c d i = σ.fuse i.2.1 ≫ σ.split c d i.1 i.2.2 :=
  Module.Basis.mk_apply _ _ i

end LatticeConjectures.Skein.Splittings
