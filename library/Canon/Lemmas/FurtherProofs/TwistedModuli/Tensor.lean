/-
Tensor products of representations with central holonomy.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor products of representations with central holonomy

The tensor product with a fixed representation, as a map of moduli spaces of flat connections.  The
pairs of indices of a tensor product of matrices are numbered by any bijection.

## Main definitions

* `TwistedModuli.kroneckerHom`: the tensor product of special unitary matrices.
* `TwistedModuli.combine`: the composition of two representations with a homomorphism.
* `TwistedModuli.combineModuli`: the same on conjugacy classes, the second representation fixed.
-/

open Matrix FlatConnection
open scoped Kronecker

namespace TwistedModuli

section Kronecker

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
  [DecidableEq c]

/-- The tensor product of special unitary matrices, with the pairs of indices numbered by `e`. -/
def kroneckerHom (e : a × b ≃ c) :
    specialUnitaryGroup a ℂ × specialUnitaryGroup b ℂ →* specialUnitaryGroup c ℂ where
  toFun p := ⟨reindex e e (p.1.1 ⊗ₖ p.2.1), mem_specialUnitaryGroup_iff.2 ⟨by
    have h := mem_unitaryGroup_iff.1 (kronecker_mem_unitary p.1.2.1 p.2.2.1)
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_reindex,
      ← star_eq_conjTranspose, reindex_apply, reindex_apply, submatrix_mul_equiv, h,
      submatrix_one_equiv], by
    rw [det_reindex_self, det_kronecker, (mem_specialUnitaryGroup_iff.1 p.1.2).2,
      (mem_specialUnitaryGroup_iff.1 p.2.2).2, one_pow, one_pow, mul_one]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp [mul_kronecker_mul, submatrix_mul_equiv])

theorem coe_kroneckerHom (e : a × b ≃ c)
    (p : specialUnitaryGroup a ℂ × specialUnitaryGroup b ℂ) :
    (kroneckerHom e p).1 = reindex e e (p.1.1 ⊗ₖ p.2.1) :=
  rfl

theorem continuous_kroneckerHom (e : a × b ≃ c) : Continuous (kroneckerHom e) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  exact ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _).mul
    ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _)

end Kronecker

variable {g : ℕ} {G H K : Type*} [Group G] [Group H] [Group K] {f : G × H →* K}
  {z : Subgroup.center G} {z' : Subgroup.center H} {w : Subgroup.center K}

/-- Two representations with central holonomy, composed with a homomorphism from the product. -/
def combine (hf : f (z, z') = w) (κ : centralHolonomyVariety g H z')
    (ρ : centralHolonomyVariety g G z) : centralHolonomyVariety g K w :=
  ⟨fun x => f (ρ.1 x, κ.1 x), fun r hr => by
    have h : FreeGroup.lift (fun x => f (ρ.1 x, κ.1 x)) =
        f.comp ((FreeGroup.lift ρ.1).prod (FreeGroup.lift κ.1)) :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rw [h, MonoidHom.comp_apply, MonoidHom.prod_apply, ρ.2.1 r hr, κ.2.1 r hr, Prod.mk_one_one,
      map_one], (congrArg₂ (fun s t => f (s, t)) ρ.2.2 κ.2.2).trans hf⟩

/-- The composition with a homomorphism from the product, on conjugacy classes. -/
def combineModuli (hf : f (z, z') = w) (κ : centralHolonomyVariety g H z') :
    MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G z) →
      MulAction.orbitRel.Quotient (ConjAct K) (centralHolonomyVariety g K w) :=
  Quotient.map' (combine hf κ) <| by
    rintro _ ρ ⟨k, rfl⟩
    refine ⟨ConjAct.toConjAct (f (ConjAct.ofConjAct k, 1)), Subtype.ext (funext fun x => ?_)⟩
    change f (ConjAct.ofConjAct k, 1) * f (ρ.1 x, κ.1 x) * (f (ConjAct.ofConjAct k, 1))⁻¹ =
      f (ConjAct.ofConjAct k * ρ.1 x * (ConjAct.ofConjAct k)⁻¹, κ.1 x)
    rw [← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, inv_one,
      mul_one, one_mul]

theorem combineModuli_mk (hf : f (z, z') = w) (κ : centralHolonomyVariety g H z')
    (ρ : centralHolonomyVariety g G z) :
    combineModuli hf κ (Quotient.mk'' ρ) = Quotient.mk'' (combine hf κ ρ) :=
  rfl

theorem continuous_combineModuli [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    (hc : Continuous f) (hf : f (z, z') = w) (κ : centralHolonomyVariety g H z') :
    Continuous (combineModuli hf κ) := by
  refine Continuous.quotient_map' (Continuous.subtype_mk (continuous_pi fun x => hc.comp ?_) _) _
  exact ((continuous_apply x).comp continuous_subtype_val).prodMk continuous_const

end TwistedModuli
