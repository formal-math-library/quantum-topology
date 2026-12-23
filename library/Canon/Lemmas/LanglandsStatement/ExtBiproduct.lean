import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Ext out of finite biproducts through additive functors

A property of `Ext` out of the image of an object under an additive functor that holds for the
summands of a finite biproduct holds for the biproduct: vanishing, and bijectivity of a natural
comparison with maps out of the image under another additive functor.
-/

universe w v v' v'' u u' u''

open CategoryTheory Abelian Limits

namespace LanglandsStatement

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasFiniteBiproducts 𝒞]
  {𝒟 : Type u'} [Category.{v'} 𝒟] [Abelian 𝒟] [HasExt.{w} 𝒟]
  (Ψ : 𝒞 ⥤ 𝒟) [Ψ.Additive] {m : ℕ} (G : Fin m → 𝒞) (O : 𝒟) (q : ℕ)

/-- A class out of the image of a biproduct is the sum of its components. -/
theorem ext_biproduct_eq_sum (x : Ext (Ψ.obj (⨁ G)) O q) :
    x = ∑ i, (Ext.mk₀ (Ψ.map (biproduct.π G i))).comp
      ((Ext.mk₀ (Ψ.map (biproduct.ι G i))).comp x (zero_add q)) (zero_add q) := by
  conv_lhs => rw [← Ext.mk₀_id_comp x, ← Ψ.map_id, ← biproduct.total, Ψ.map_sum, Ext.mk₀_sum,
    Ext.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ext.mk₀_comp_mk₀_assoc, Ψ.map_comp]

/-- Vanishing passes to finite biproducts. -/
theorem subsingleton_ext_biproduct (h : ∀ i, Subsingleton (Ext (Ψ.obj (G i)) O q)) :
    Subsingleton (Ext (Ψ.obj (⨁ G)) O q) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [ext_biproduct_eq_sum Ψ G O q x]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(h i).elim ((Ext.mk₀ _).comp x _) 0, Ext.comp_zero]

variable {𝒜 : Type u''} [Category.{v''} 𝒜] [Preadditive 𝒜] (Γ : 𝒞 ⥤ 𝒜) [Γ.Additive] (N : 𝒜)
  (θ : ∀ M, Ext (Ψ.obj M) O q →+ (Γ.obj M ⟶ N))
  (hθ : ∀ {M M' : 𝒞} (f : M ⟶ M') (x : Ext (Ψ.obj M') O q),
    θ M ((Ext.mk₀ (Ψ.map f)).comp x (zero_add q)) = Γ.map f ≫ θ M' x)

include hθ in
/-- Bijectivity of a natural comparison passes to finite biproducts. -/
theorem bijective_theta_biproduct (h : ∀ i, Function.Bijective (θ (G i))) :
    Function.Bijective (θ (⨁ G)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ => ?_⟩
  · rw [ext_biproduct_eq_sum Ψ G O q x]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(h i).1 (((hθ _ x).trans (by rw [hx, comp_zero])).trans (map_zero _).symm), Ext.comp_zero]
  · choose y hy using fun i => (h i).2 (Γ.map (biproduct.ι G i) ≫ φ)
    refine ⟨∑ i, (Ext.mk₀ (Ψ.map (biproduct.π G i))).comp (y i) (zero_add q), ?_⟩
    rw [map_sum]
    simp only [hθ, hy, ← Category.assoc, ← Γ.map_comp]
    rw [← Preadditive.sum_comp, ← Γ.map_sum, biproduct.total, Γ.map_id, Category.id_comp]

end LanglandsStatement
