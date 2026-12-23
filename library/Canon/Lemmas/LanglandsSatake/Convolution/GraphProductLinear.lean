import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryLinear
import Canon.Lemmas.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact

/-!
# The product of the windows on the graphs is bilinear

The lifts of the windows to the graphs, the inverse images along smooth maps and the external
products are linear over the constants, so the product of universal classes of the windows on the
graphs is additive and linear in each factor.

## Main results

* `LanglandsSatake.Internal.bilinear_graphClassCategory`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

section Kinds

universe v'' u''

variable {k : Type u} [Field k] [CharZero k]

instance linear_smoothExternalSystem_obj {Q R : SmoothSpace k} (A : Q.Modules) :
    ((((smoothExternalSystem k).ext Q R).obj A)).Linear k :=
  linear_externalProduct_obj A

instance linear_smoothExternalSystem_flip {Q R : SmoothSpace k} (B : R.Modules) :
    (((smoothExternalSystem k).ext Q R).flip.obj B).Linear k :=
  linear_externalProduct_flip B

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] [∀ a b, Preadditive (S a b)]
  [∀ a b, Linear k (S a b)] {O : ℕ → ℕ → SmoothSpace k} {L : ∀ a b, S a b ⥤ (O a b).Modules}
  [∀ a b, (L a b).Additive] [∀ a b, (L a b).Linear k]
  {μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c} {d : ℕ → ℕ}
  {N : AssociatorSystem (smoothExternalSystem k)} {hpent : N.IsPentagon}
  {hpre : AssociatorSystem.IsPreStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d)}
  {hpost : AssociatorSystem.IsPostStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d)}

/-- **The product of lifted windows by families graded by codimension is bilinear**: a functor equal
to it is linear over the constants in each variable. -/
private theorem bilinear_of_tensor_eq
    (U : (N.classCategory O L μ (codimensionKinds O L μ d) hpent hpre hpost).pairing.Universal)
    (a b c : ℕ) {G : S b c ⥤ S a b ⥤ S a c} (h : U.product.tensor a b c = G) :
    G.Additive ∧ G.Linear k ∧ (∀ Y, (G.obj Y).Additive) ∧ ∀ Y, (G.obj Y).Linear k := by
  subst h
  exact ⟨AssociatorSystem.tensor_additive U a b c, AssociatorSystem.tensor_linear U a b c,
    fun Y => AssociatorSystem.tensor_obj_additive U a b c Y,
    fun Y => AssociatorSystem.tensor_obj_linear U a b c Y⟩

end Kinds

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)

instance additive_moduleWindowLift (a b : ℕ) : (moduleWindowLift ρ P a b).Additive := by
  infer_instance

instance linear_moduleWindowLift (a b : ℕ) : (moduleWindowLift ρ P a b).Linear k := by
  have := smooth_graphLattice ρ a b
  have := linear_graphLift ρ a b
  infer_instance

variable {ρ P} {N : AssociatorSystem (smoothExternalSystem k)}
  {hpent : ∀ X Y Z T : (smoothPullbackSystem k).Classes,
    (smoothExternalSystem k).prodHom (𝟙 X) (N.assoc Y Z T) ≫
        N.assoc X ((smoothExternalSystem k).prodObj Y Z) T ≫
          (smoothExternalSystem k).prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y ((smoothExternalSystem k).prodObj Z T) ≫
        N.assoc ((smoothExternalSystem k).prodObj X Y) Z T}
  (U : (graphClassCategory ρ P N hpent).pairing.Universal) (a b c : ℕ)

/-- **The product on the graphs is bilinear.** -/
theorem Internal.bilinear_graphClassCategory :
    (U.product.tensor a b c).Additive ∧ (U.product.tensor a b c).Linear k ∧
      (∀ Y, ((U.product.tensor a b c).obj Y).Additive) ∧
        ∀ Y, ((U.product.tensor a b c).obj Y).Linear k :=
  bilinear_of_tensor_eq (show (N.classCategory (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b)) hpent
      (gradedPre_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b))
      (gradedPost_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b))).pairing.Universal from U) a b c
    (G := U.product.tensor a b c) rfl

end LanglandsSatake

end
