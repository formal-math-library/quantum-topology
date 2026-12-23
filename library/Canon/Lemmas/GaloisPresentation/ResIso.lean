import Canon.Lemmas.GaloisPresentation.ResCore
import Canon.Lemmas.TensorCat.GradingOnePart

/-!
# The tensorator of the part of degree `1` of a bimodule is an isomorphism

Let `γ` be a grading of a linear monoidal category by a finite group, `𝔅` an algebra whose part
of degree `1` is the unit object, with a central copairing `b` all of whose homogeneous parts
have the same product `c η`, `c ≠ 0`. For bimodules `N`, `N'` the comparison morphism from the
tensor product of the parts of degree `1` to the part of degree `1` of `N ⊗_𝔅 N'` is an
isomorphism, with inverse `c⁻¹` times the section `n ⊗ n' ↦ ∑ n b' ⊗ b'' n'` cut down to the
parts of degree `1`.

* `BimodCatB.coactRight_proj_actRight`: `∑ P₁(n b') b'' = c n`.
* `BimodCatB.res_tensorator_comp_inv`, `BimodCatB.res_tensorator_inv_comp`: the two composites.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section Res

variable {k : Type w} [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsIdempotentComplete 𝔇]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] (γ : Grading G 𝔇) (𝔅 : Mon 𝔇)

omit [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsIdempotentComplete 𝔇] in
/-- The key identity: `∑ P₁(n b') b'' = c n` for every bimodule, when all the
homogeneous parts of the copairing have product `c`. -/
theorem BimodCatB.coactRight_proj_actRight (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X) (c : k)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) (N : BimodCatB 𝔅) :
    BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X ≫ N.actRight = c • 𝟙 N.X := by
  have h1 : N.X ◁ η[𝔅.X] ≫ N.actRight = (ρ_ N.X).hom := BimodCatB.actRight_one N
  have key : ∀ a : G, γ.proj a N.X ≫ BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X ≫
      N.actRight = c • γ.proj a N.X := by
    intro a
    have h3 := BimodCatB.proj_coactRight_proj γ b N a 1
    calc γ.proj a N.X ≫ BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X ≫ N.actRight
        = (γ.proj a N.X ≫ BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X) ≫ N.actRight := by
          simp only [Category.assoc]
      _ = γ.proj a N.X ≫
            (BimodCatB.coactRight (b ≫ γ.proj (a⁻¹ * 1) 𝔅.X ▷ 𝔅.X) N ≫ N.actRight) := by
          rw [h3, Category.assoc]
      _ = c • γ.proj a N.X := by
          rw [BimodCatB.coactRight_actRight', Category.assoc, hGS,
            MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, h1, Iso.inv_hom_id, Category.comp_id]
  calc BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X ≫ N.actRight
      = (∑ a, γ.proj a N.X) ≫ BimodCatB.coactRight b N ≫ γ.proj 1 N.X ▷ 𝔅.X ≫ N.actRight := by
        rw [γ.sum_proj, Category.id_comp]
    _ = c • 𝟙 N.X := by
        rw [Preadditive.sum_comp, Finset.sum_congr rfl fun a _ => key a, ← Finset.smul_sum,
          γ.sum_proj]

omit [Fintype G] in
/-- The tensorator of `Res` has a right inverse. -/
theorem BimodCatB.res_tensorator_comp_inv (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (ε₀ : 𝔅.X ⟶ 𝟙_ 𝔇) (h1 : η[𝔅.X] ≫ ε₀ = 𝟙 (𝟙_ 𝔇)) (h2 : ε₀ ≫ η[𝔅.X] = γ.proj 1 𝔅.X)
    (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) (N N' : BimodCatB 𝔅) :
    ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X) ≫
      (c⁻¹ • (γ.onePartι (N ⊗ N').X ≫ BimodCatB.splitting b hc N N' ≫
        (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X))) = 𝟙 _ := by
  have hb₁ := γ.copairing_proj_one_of_mul_eq_smul h1 h2.symm b (hGS 1)
  have hcore := BimodCatB.tensorHom_proj_one_π_splitting γ b hc hb₁ N N'
  have hι : (γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) =
      (γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ (γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X) := by
    rw [tensorHom_comp_tensorHom, γ.onePartι_proj, γ.onePartι_proj]
  have hπ : (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X) =
      (γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X) ≫ (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X) := by
    rw [tensorHom_comp_tensorHom, γ.proj_onePartπ, γ.proj_onePartπ]
  calc ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X) ≫
        (c⁻¹ • (γ.onePartι (N ⊗ N').X ≫ BimodCatB.splitting b hc N N' ≫
          (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X)))
      = c⁻¹ • ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫
          ((γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X) ≫ BimodCatB.π N N' ≫ γ.proj 1 (N ⊗ N').X ≫
            BimodCatB.splitting b hc N N' ≫ (γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X)) ≫
          (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X)) := by
        rw [Linear.comp_smul]
        congr 1
        conv_lhs => rw [hι, hπ]
        simp only [Category.assoc]
        rw [γ.onePartπ_ι_assoc]
    _ = 𝟙 _ := by
        rw [hcore, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          ← hπ, tensorHom_comp_tensorHom, γ.onePartι_π, γ.onePartι_π, tensorHom_id,
          id_whiskerRight]

/-- The tensorator of `Res` has a left inverse. -/
theorem BimodCatB.res_tensorator_inv_comp (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) (N N' : BimodCatB 𝔅) :
    (c⁻¹ • (γ.onePartι (N ⊗ N').X ≫ BimodCatB.splitting b hc N N' ≫
        (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X))) ≫
      ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X) =
      𝟙 _ := by
  have hcore := BimodCatB.proj_one_splitting_π γ b hc hGS N N'
  have hmid : (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X) ≫ (γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) =
      γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X := by
    rw [tensorHom_comp_tensorHom, γ.onePartπ_ι, γ.onePartπ_ι]
  calc (c⁻¹ • (γ.onePartι (N ⊗ N').X ≫ BimodCatB.splitting b hc N N' ≫
        (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X))) ≫
        ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X)
      = c⁻¹ • (γ.onePartι (N ⊗ N').X ≫
          (γ.proj 1 (N ⊗ N').X ≫ BimodCatB.splitting b hc N N' ≫
            (γ.proj 1 N.X ⊗ₘ γ.proj 1 N'.X) ≫ BimodCatB.π N N' ≫ γ.proj 1 (N ⊗ N').X) ≫
          γ.onePartπ (N ⊗ N').X) := by
        rw [Linear.smul_comp]
        congr 1
        simp only [Category.assoc]
        rw [reassoc_of% hmid, γ.onePartι_proj_assoc, γ.proj_onePartπ]
    _ = 𝟙 _ := by
        rw [hcore, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          γ.onePartι_proj_assoc, γ.onePartι_π]

omit [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsIdempotentComplete 𝔇] in
/-- Two morphisms of bimodules that agree on the parts of degree `1` are equal, when all the
homogeneous parts of the copairing have the same product `c η`, `c ≠ 0`. -/
theorem BimodCatB.hom_ext_of_proj_one_comp (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X) (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) {N N' : BimodCatB 𝔅}
    (f g : N ⟶ N') (h : γ.proj 1 N.X ≫ f.hom = γ.proj 1 N.X ≫ g.hom) : f = g := by
  have key : ∀ u : N ⟶ N', c • u.hom =
      BimodCatB.coactRight b N ≫ (γ.proj 1 N.X ≫ u.hom) ▷ 𝔅.X ≫ N'.actRight := by
    intro u
    rw [comp_whiskerRight, Category.assoc, ← BimodCatB.right_act_hom, ← Category.assoc,
      ← Category.assoc, Category.assoc (BimodCatB.coactRight b N),
      BimodCatB.coactRight_proj_actRight γ 𝔅 b c hGS N, Linear.smul_comp, Category.id_comp]
  have h2 : c • f.hom = c • g.hom := by rw [key f, key g, h]
  apply Bimod.hom_ext
  exact smul_right_injective _ hc0 h2

end Res

end TensorCat
