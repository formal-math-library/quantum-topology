/-
The intersection form of a compact four-manifold on the classes with a relative lift.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.Forget
import Canon.Lemmas.FurtherTheory.DefiniteForm.Radical
import Canon.Lemmas.FurtherTheory.DefiniteForm.Square
import Canon.Lemmas.RelativeCohomology.CupComm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The intersection form on the image of the relative classes

On a compact oriented four-manifold `X` the cup product of relative cocycles descends to a
symmetric nondegenerate bilinear form on the image `V` of `H²(X, ∂X; ℚ)` in `H²(X; ℚ)`.  If its
squares are never positive, those of the classes other than zero are negative.

## Main results

* `FurtherTheory.exists_bilinForm`.
* `FurtherTheory.exists_isCupSquare_neg_of_forall_nonpos`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X]

/-- The values of the cup products of relative cocycles on a chain. -/
def cocyclePairing (S : Set X) (z : singularChain X (2 + 2)) :
    relativeCocycles ℚ X ℚ S 2 →ₗ[ℚ] relativeCocycles ℚ X ℚ S 2 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun φ ψ => Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z)
    (fun φ φ' ψ => by
      rw [Submodule.coe_add, map_add, LinearMap.add_apply, linearCombination_add_cochain])
    (fun r φ ψ => by
      rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, linearCombination_smul_cochain])
    (fun φ ψ ψ' => by rw [Submodule.coe_add, map_add, linearCombination_add_cochain])
    (fun r φ ψ => by rw [Submodule.coe_smul, map_smul, linearCombination_smul_cochain])

/-- The pairing is that of the cup product. -/
theorem cocyclePairing_apply {S : Set X} {z : singularChain X (2 + 2)}
    (φ ψ : relativeCocycles ℚ X ℚ S 2) : cocyclePairing S z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z :=
  rfl

/-- The pairing is symmetric on a chain with boundary in the subspace. -/
theorem cocyclePairing_comm {S : Set X} {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S (2 + 2 - 1))
    (φ ψ : relativeCocycles ℚ X ℚ S 2) : cocyclePairing S z φ ψ = cocyclePairing S z ψ φ := by
  have h := cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℚ ℚ) φ.2 ψ.2
  rw [show (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ from
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a,
    show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_smul] at h
  obtain ⟨η, hη, e⟩ := mem_relativeCoboundaries_iff.1 h
  rw [cocyclePairing_apply, cocyclePairing_apply, ← sub_eq_zero, ← linearCombination_sub_cochain,
    ← e, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hη hz

/-- The image of the classes relative to a subspace, as a subspace of `H²(X; ℚ)`. -/
def imageSubmodule (S : Set X) : Submodule ℚ (relativeCohomology ℚ X ℚ (∅ : Set X) 2) :=
  LinearMap.range ((isLinearMap_relativeToAbsolute ℚ ℚ S 2).mk' _)

/-- The image in `H²(X; ℚ)` of the class of a relative cocycle. -/
def imageClass (S : Set X) : relativeCocycles ℚ X ℚ S 2 →ₗ[ℚ] imageSubmodule S :=
  ((isLinearMap_relativeToAbsolute ℚ ℚ S 2).mk' _).rangeRestrict ∘ₗ
    ((relativeCoboundaries ℚ X ℚ S 2).submoduleOf (relativeCocycles ℚ X ℚ S 2)).mkQ

/-- Every class of the image is that of a relative cocycle. -/
theorem imageClass_surjective (S : Set X) : Function.Surjective (imageClass S) :=
  (LinearMap.surjective_rangeRestrict _).comp (Submodule.mkQ_surjective _)

/-- The pairing vanishes when the image of the first class does. -/
theorem cocyclePairing_eq_zero {S : Set X} {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S (2 + 2 - 1))
    {φ : relativeCocycles ℚ X ℚ S 2} (hφ : imageClass S φ = 0)
    (ψ : relativeCocycles ℚ X ℚ S 2) : cocyclePairing S z φ ψ = 0 := by
  have h : relativeToAbsolute ℚ X ℚ S 2 (Submodule.Quotient.mk φ) = 0 := congrArg Subtype.val hφ
  exact linearCombination_cup_eq_zero hz
    (.inr ⟨(relativeToAbsolute_mk_eq_zero_iff ℚ ℚ S 2 φ).1 h, ψ.2⟩)

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- **The intersection form** of a compact oriented four-manifold on the image of the relative
classes: the cup product of relative cocycles on the fundamental class is a symmetric
nondegenerate bilinear form of their images. -/
theorem exists_bilinForm (oX : Manifold.Orientation (𝓡∂ 4) X) :
    ∃ Q : LinearMap.BilinForm ℚ (imageSubmodule ((𝓡∂ 4).boundary X)),
      Q.IsSymm ∧ Q.Nondegenerate ∧
        ∀ z, Manifold.IsFundamentalCycle oX z → ∀ φ ψ,
          Q (imageClass _ φ) (imageClass _ ψ) = cocyclePairing ((𝓡∂ 4).boundary X) z φ ψ := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oX
  let S := (𝓡∂ 4).boundary X
  let e := (imageClass S).quotKerEquivOfSurjective (imageClass_surjective S)
  have h₁ : LinearMap.ker (imageClass S) ≤ LinearMap.ker (cocyclePairing S z) := fun φ hφ =>
    LinearMap.ext fun ψ => cocyclePairing_eq_zero hz.2.1 hφ ψ
  have h₂ : LinearMap.ker (imageClass S) ≤ LinearMap.ker (cocyclePairing S z).flip := fun φ hφ =>
    LinearMap.ext fun ψ => (cocyclePairing_comm hz.2.1 ψ φ).trans
      (cocyclePairing_eq_zero hz.2.1 hφ ψ)
  let Q : LinearMap.BilinForm ℚ (imageSubmodule S) :=
    (LinearMap.liftQ₂ _ _ (cocyclePairing S z) h₁ h₂).compl₁₂ e.symm.toLinearMap
      e.symm.toLinearMap
  have hQ : ∀ φ ψ, Q (imageClass S φ) (imageClass S ψ) = cocyclePairing S z φ ψ := fun φ ψ => by
    show LinearMap.liftQ₂ _ _ (cocyclePairing S z) h₁ h₂ (e.symm (imageClass S φ))
      (e.symm (imageClass S ψ)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.liftQ₂_mk]
  have hsymm : Q.IsSymm := ⟨fun x y => by
    obtain ⟨φ, rfl⟩ := imageClass_surjective S x
    obtain ⟨ψ, rfl⟩ := imageClass_surjective S y
    exact (hQ φ ψ).trans ((cocyclePairing_comm hz.2.1 φ ψ).trans (hQ ψ φ).symm)⟩
  refine ⟨Q, hsymm, ?_, fun z' hz' φ ψ => (hQ φ ψ).trans ?_⟩
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).2 fun x hx => ?_
    obtain ⟨φ, rfl⟩ := imageClass_surjective S x
    exact Subtype.ext (relativeToAbsolute_mk_eq_zero_of_forall_cup hz φ fun ψ =>
      (hQ φ ψ).symm.trans (hx _))
  · exact hz.linearCombination_eq_of_boundary hz'
      ⟨_, cochainCup_mem_relativeCocycles (p := 2) (q := 2) (LinearMap.mul ℚ ℚ) φ.2 ψ.2⟩

/-- The square of a class of the image is its value in the form. -/
theorem isCupSquare_iff_of_bilinForm {oX : Manifold.Orientation (𝓡∂ 4) X}
    {Q : LinearMap.BilinForm ℚ (imageSubmodule ((𝓡∂ 4).boundary X))}
    (hQ : ∀ z, Manifold.IsFundamentalCycle oX z → ∀ φ ψ,
      Q (imageClass _ φ) (imageClass _ ψ) = cocyclePairing ((𝓡∂ 4).boundary X) z φ ψ)
    (x : imageSubmodule ((𝓡∂ 4).boundary X)) {q : ℚ} :
    IsCupSquare oX x.1 q ↔ Q x x = q := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oX
  obtain ⟨φ, rfl⟩ := imageClass_surjective _ x
  have h : IsCupSquare oX (imageClass ((𝓡∂ 4).boundary X) φ).1
      (Q (imageClass _ φ) (imageClass _ φ)) :=
    ⟨z, φ, hz, rfl, hQ z hz φ φ⟩
  exact ⟨fun h' => eq_of_isCupSquare h h', fun h' => h' ▸ h⟩

/-- **No positive square.**  If no class has a positive square, every class with a relative lift
that is not zero has a negative square. -/
theorem exists_isCupSquare_neg_of_forall_nonpos {oX : Manifold.Orientation (𝓡∂ 4) X}
    (h : ∀ c q, IsCupSquare oX c q → q ≤ 0) {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2}
    (hc : c ∈ range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2)) (h0 : c ≠ 0) :
    ∃ q < 0, IsCupSquare oX c q := by
  obtain ⟨Q, hsymm, hnd, hQ⟩ := exists_bilinForm oX
  have hle : ∀ x, 0 ≤ (-Q) x x := fun x =>
    neg_nonneg.2 (h x.1 _ ((isCupSquare_iff_of_bilinForm hQ x).2 rfl))
  refine ⟨Q ⟨c, hc⟩ ⟨c, hc⟩, lt_of_le_of_ne (neg_nonneg.1 (hle _)) fun h1 => h0 ?_,
    (isCupSquare_iff_of_bilinForm hQ ⟨c, hc⟩).2 rfl⟩
  refine congrArg Subtype.val (hnd.1 ⟨c, hc⟩ fun y => neg_eq_zero.1 ?_)
  exact LinearMap.congr_fun (((-Q).apply_apply_same_eq_zero_iff hle
    ⟨fun x y => congrArg Neg.neg (hsymm.eq x y)⟩).1 (neg_eq_zero.2 h1)) y

end FurtherTheory

end
