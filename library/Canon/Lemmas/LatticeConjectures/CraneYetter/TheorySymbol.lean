import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalSymbol
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolTrace

/-!
# The symbol of a 4-simplex on arbitrary coupons of the theory

In the split basis the symbol of a 4-simplex is a quantum trace in the category of the fusion
theory. On arbitrary pairs of a coupon and a reversed coupon at its five tetrahedra it is linear
in the coupon where the tetrahedron carries a vector of the basis and in the reversed one where
it carries a dual vector, and sees nothing else of the pair.

## Main definitions

* `LatticeConjectures.theorySymbol`: the symbol on pairs.
* `LatticeConjectures.couponPair`: the pair of an index of the split basis.

## Main results

* `LatticeConjectures.simplexSymbol_couponBasis`.
* `LatticeConjectures.exists_linearMap_theorySymbol₄` and its four companions.
-/

universe w v u

open CategoryTheory MonoidalCategory FusionTheory TensorCat
open LatticeConjectures.Skein.Splittings (theoryCoupon theoryCouponDual)

namespace LatticeConjectures

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A coupon and a reversed coupon at four labels. -/
abbrev CouponPair (T : FusionTheory M) (a b c d : M) : Type w :=
  (simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T c ⊗ simpleObj T d) ×
    (simpleObj T c ⊗ simpleObj T d ⟶ simpleObj T a ⊗ simpleObj T b)

/-- The coupon of an index of the split basis with its dual vector. -/
noncomputable def couponPair {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    CouponPair T a b c d :=
  (theoryCoupon i, (T.qdim i.1 : ℂ)⁻¹ • theoryCouponDual i)

variable (B : T.Braiding)
  {f₀₁₂ f₀₂₃ f₀₁₃ f₁₂₃ f₀₃₄ f₀₁₄ f₁₃₄ f₁₂₄ f₂₃₄ f₀₂₄ : M}

open Classical in
/-- The symbol of a 4-simplex, positive when `positive` holds, with a pair at each tetrahedron,
numbered by the vertex that it omits. -/
noncomputable def theorySymbol (positive : Prop) (p₄ : CouponPair T f₀₁₂ f₀₂₃ f₀₁₃ f₁₂₃)
    (p₂ : CouponPair T f₀₁₃ f₀₃₄ f₀₁₄ f₁₃₄) (p₀ : CouponPair T f₁₂₃ f₁₃₄ f₁₂₄ f₂₃₄)
    (p₃ : CouponPair T f₀₁₂ f₀₂₄ f₀₁₄ f₁₂₄) (p₁ : CouponPair T f₀₂₃ f₀₃₄ f₀₂₄ f₂₃₄) : ℂ :=
  letI := B.braidedCategory
  if positive then
    Modular.qtrace (networkComposite p₄.1 p₂.1 p₀.1 p₃.2 p₁.2)
  else
    Modular.qtrace (networkMirrorComposite p₁.1 p₃.1 p₀.2 p₂.2 p₄.2)

/-- The quantum trace of a sum of two endomorphisms. -/
theorem qtrace_add {X : T.Obj} (f g : X ⟶ X) :
    Modular.qtrace (f + g) = Modular.qtrace f + Modular.qtrace g := by
  simpa using Modular.qtrace_sum Finset.univ ![f, g]

variable (positive : Prop) (p₄ : CouponPair T f₀₁₂ f₀₂₃ f₀₁₃ f₁₂₃)
  (p₂ : CouponPair T f₀₁₃ f₀₃₄ f₀₁₄ f₁₃₄) (p₀ : CouponPair T f₁₂₃ f₁₃₄ f₁₂₄ f₂₃₄)
  (p₃ : CouponPair T f₀₁₂ f₀₂₄ f₀₁₄ f₁₂₄) (p₁ : CouponPair T f₀₂₃ f₀₃₄ f₀₂₄ f₂₃₄)

open Classical in
/-- The tetrahedron without the last vertex: linear in the coupon at a positive simplex, in the
reversed one at a negative. -/
theorem exists_linearMap_theorySymbol₄ :
    (positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₂ f₀₂₃ f₀₁₃ f₁₂₃,
      theorySymbol B positive p p₂ p₀ p₃ p₁ = f p.1) ∧
    (¬positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₂ f₀₂₃ f₀₁₃ f₁₂₃,
      theorySymbol B positive p p₂ p₀ p₃ p₁ = f p.2) := by
  refine ⟨fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive (x, 0) p₂ p₀ p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩,
    fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive (0, x) p₂ p₀ p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩⟩ <;>
  constructor <;> intros <;> simp [theorySymbol, networkComposite, networkMirrorComposite, *,
    Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

open Classical in
/-- The tetrahedron without the third vertex, as that without the last. -/
theorem exists_linearMap_theorySymbol₂ :
    (positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₃ f₀₃₄ f₀₁₄ f₁₃₄,
      theorySymbol B positive p₄ p p₀ p₃ p₁ = f p.1) ∧
    (¬positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₃ f₀₃₄ f₀₁₄ f₁₃₄,
      theorySymbol B positive p₄ p p₀ p₃ p₁ = f p.2) := by
  refine ⟨fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ (x, 0) p₀ p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩,
    fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ (0, x) p₀ p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩⟩ <;>
  constructor <;> intros <;> simp [theorySymbol, networkComposite, networkMirrorComposite, *,
    Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

open Classical in
/-- The tetrahedron without the first vertex, as that without the last. -/
theorem exists_linearMap_theorySymbol₀ :
    (positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₁₂₃ f₁₃₄ f₁₂₄ f₂₃₄,
      theorySymbol B positive p₄ p₂ p p₃ p₁ = f p.1) ∧
    (¬positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₁₂₃ f₁₃₄ f₁₂₄ f₂₃₄,
      theorySymbol B positive p₄ p₂ p p₃ p₁ = f p.2) := by
  refine ⟨fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ (x, 0) p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩,
    fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ (0, x) p₃ p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩⟩ <;>
  constructor <;> intros <;> simp [theorySymbol, networkComposite, networkMirrorComposite, *,
    Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

open Classical in
/-- The tetrahedron without the fourth vertex: linear in the reversed coupon at a positive
simplex, in the coupon at a negative. -/
theorem exists_linearMap_theorySymbol₃ :
    (positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₂ f₀₂₄ f₀₁₄ f₁₂₄,
      theorySymbol B positive p₄ p₂ p₀ p p₁ = f p.2) ∧
    (¬positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₁₂ f₀₂₄ f₀₁₄ f₁₂₄,
      theorySymbol B positive p₄ p₂ p₀ p p₁ = f p.1) := by
  refine ⟨fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ p₀ (0, x) p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩,
    fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ p₀ (x, 0) p₁) ?_,
    fun p => by simp [theorySymbol, h]⟩⟩ <;>
  constructor <;> intros <;> simp [theorySymbol, networkComposite, networkMirrorComposite, *,
    Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

open Classical in
/-- The tetrahedron without the second vertex, as that without the fourth. -/
theorem exists_linearMap_theorySymbol₁ :
    (positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₂₃ f₀₃₄ f₀₂₄ f₂₃₄,
      theorySymbol B positive p₄ p₂ p₀ p₃ p = f p.2) ∧
    (¬positive → ∃ f : _ →ₗ[ℂ] ℂ, ∀ p : CouponPair T f₀₂₃ f₀₃₄ f₀₂₄ f₂₃₄,
      theorySymbol B positive p₄ p₂ p₀ p₃ p = f p.1) := by
  refine ⟨fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ p₀ p₃ (0, x)) ?_,
    fun p => by simp [theorySymbol, h]⟩,
    fun h => ⟨IsLinearMap.mk' (fun x => theorySymbol B positive p₄ p₂ p₀ p₃ (x, 0)) ?_,
    fun p => by simp [theorySymbol, h]⟩⟩ <;>
  constructor <;> intros <;> simp [theorySymbol, networkComposite, networkMirrorComposite, *,
    Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

section Basis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {B} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Skein.Splittings B θ S)

/-- **The symbol in the split basis** is the symbol at the pairs of its indices. -/
theorem simplexSymbol_couponBasis (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hend : ∀ (X : C) [Simple X], Module.finrank ℂ (X ⟶ X) = 1)
    (i₄ : Σ e, T.V f₀₁₂ f₀₂₃ e × T.V f₀₁₃ f₁₂₃ e) (i₂ : Σ e, T.V f₀₁₃ f₀₃₄ e × T.V f₀₁₄ f₁₃₄ e)
    (i₀ : Σ e, T.V f₁₂₃ f₁₃₄ e × T.V f₁₂₄ f₂₃₄ e) (i₃ : Σ e, T.V f₀₁₂ f₀₂₄ e × T.V f₀₁₄ f₁₂₄ e)
    (i₁ : Σ e, T.V f₀₂₃ f₀₃₄ e × T.V f₀₂₄ f₂₃₄ e) :
    simplexSymbol ℂ θ S σ.couponBasis positive i₄ i₂ i₀ i₃ i₁ =
      theorySymbol B positive (couponPair i₄) (couponPair i₂) (couponPair i₀) (couponPair i₃)
        (couponPair i₁) := by
  unfold simplexSymbol theorySymbol couponPair
  split_ifs
  · rw [σ.endScalar_network_couponBasis hC hS hend]
    simp [networkComposite, Linear.smul_comp, Linear.comp_smul, Modular.qtrace_smul]
    ring
  · rw [σ.endScalar_networkMirror_couponBasis hC hS hend]
    simp [networkMirrorComposite, Linear.smul_comp, Linear.comp_smul, Modular.qtrace_smul]
    ring

end Basis

end LatticeConjectures
