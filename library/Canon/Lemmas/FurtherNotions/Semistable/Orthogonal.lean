/-
Degrees of orthogonal subbundles.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.SelfDual
import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineDegree
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Degrees of orthogonal subbundles

The degrees of two bundles on a curve with a non-degenerate pairing have a sum of at most zero. So
the orthogonal complement of a subbundle of a bundle of degree zero with a non-degenerate form has
at least the degree of the subbundle.

## Main results

* `FurtherNotions.Semistable.bundleDegree_add_nonpos`
* `FurtherNotions.Semistable.bundleDegree_le_orthogonal`
-/

open AlgebraicSet CurveField Module
open LinearMap (BilinForm)

namespace FurtherNotions.Semistable

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **Bundles with a non-degenerate pairing** have degrees whose sum is at most zero. -/
theorem bundleDegree_add_nonpos {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [Module K V₁]
    [IsScalarTower k K V₁] [AddCommGroup V₂] [Module k V₂] [Module K V₂] [IsScalarTower k K V₂]
    {L₁ : Place k K → Submodule k V₁} {L₂ : Place k K → Submodule k V₂} (h₁ : IsLatticeFamily L₁)
    (h₂ : IsLatticeFamily L₂) {C : V₁ →ₗ[K] V₂ →ₗ[K] K} (hC : C.SeparatingLeft)
    (h : finrank K V₁ = finrank K V₂) (hL : ∀ x, ∀ v ∈ L₁ x, ∀ w ∈ L₂ x, C v w ∈ x.ring) :
    bundleDegree L₁ + bundleDegree L₂ ≤ 0 := by
  obtain ⟨b₁, hb₁⟩ := h₁.exists_generic
  obtain ⟨b₂, hb₂⟩ : ∃ b : Basis (Fin (finrank K V₁)) K V₂, {x | L₂ x ≠ basisLattice b x}.Finite :=
    h ▸ h₂.exists_generic
  choose c₁ hc₁ using h₁.exists_basis
  have h₂' : ∀ x, ∃ b : Basis (Fin (finrank K V₁)) K V₂, L₂ x = basisLattice b x :=
    h ▸ h₂.exists_basis
  choose c₂ hc₂ using h₂'
  obtain ⟨-, f₁, e₁⟩ := chi_eq b₁ c₁ hc₁ hb₁
  obtain ⟨-, f₂, e₂⟩ := chi_eq b₂ c₂ hc₂ hb₂
  let G : K := (LinearMap.toMatrix₂ b₁ b₂ C).det
  have hG : G ≠ 0 := Matrix.separatingLeft_iff_det_ne_zero.1 (hC.toMatrix₂ b₁ b₂)
  have hx (x : Place k K) : 0 ≤ ord x (b₁.det (c₁ x)) + ord x (b₂.det (c₂ x)) + ord x G := by
    have h1 := (b₁.isUnit_det (c₁ x)).ne_zero
    have h2 := (b₂.isUnit_det (c₂ x)).ne_zero
    have h3 : (LinearMap.toMatrix₂ (c₁ x) (c₂ x) C).det ∈ x.ring := det_mem_ring fun i j ↦ by
      rw [LinearMap.toMatrix₂_apply]
      exact hL x _ (hc₁ x ▸ self_mem_basisLattice _ x i) _ (hc₂ x ▸ self_mem_basisLattice _ x j)
    rw [← LinearMap.toMatrix₂_mul_basis_toMatrix b₁ b₂, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, ← b₁.det_apply, ← b₂.det_apply,
      mem_ring_iff x (mul_ne_zero (mul_ne_zero h1 hG) h2), ord_mul x (mul_ne_zero h1 hG) h2,
      ord_mul x h1 hG] at h3
    linarith
  have fG : (Function.support fun x : Place k K ↦ ord x G).Finite := finite_setOf_ord_ne_zero G
  have hs := finsum_nonneg hx
  rw [finsum_add_distrib (f₁.union f₂ |>.subset (Function.support_add _ _)) fG,
    finsum_add_distrib f₁ f₂, finsum_ord_eq_zero] at hs
  rw [bundleDegree, bundleDegree, e₁, e₂, ← h, Fintype.card_fin]
  linarith

variable {A : Type*} [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [FiniteDimensional K A] {M : Place k K → Submodule k A} {B : BilinForm K A}

/-- **The orthogonal complement** of a subbundle of a bundle of degree zero has at least its
degree. -/
theorem bundleDegree_le_orthogonal (hM : IsLatticeFamily M) (hdeg : bundleDegree M = 0)
    (hB : B.Nondegenerate)
    (h : ∀ x, ∀ a ∈ M x, ∀ b ∈ M x, B a b ∈ x.ring) (W : Submodule K A) :
    bundleDegree (restrict M W) ≤ bundleDegree (restrict M (B.orthogonal W)) := by
  let C : W →ₗ[K] (A ⧸ B.orthogonal W) →ₗ[K] K :=
    { toFun := fun w ↦ (B.orthogonal W).liftQ (B w) fun a ha ↦ ha w w.2
      map_add' := fun v w ↦ by ext a; exact LinearMap.congr_fun (map_add B v.1 w.1) a
      map_smul' := fun c w ↦ by ext a; exact LinearMap.congr_fun (map_smul B c w.1) a }
  have hC : C.SeparatingLeft := fun w hw ↦ Subtype.ext <| hB.1 _ fun a ↦ hw (Submodule.Quotient.mk a)
  have h1 := bundleDegree_add_nonpos (hM.restrict W) (hM.quotient (B.orthogonal W)) hC
    (by
      have h2 := (B.orthogonal W).finrank_quotient_add_finrank
      have h3 := BilinForm.finrank_orthogonal hB W
      have h4 := W.finrank_le
      omega)
    (by
      rintro x v hv _ ⟨a, ha, rfl⟩
      exact h x v hv a ha)
  have h2 := bundleDegree_restrict_add_quotient hM (B.orthogonal W)
  linarith

end FurtherNotions.Semistable
