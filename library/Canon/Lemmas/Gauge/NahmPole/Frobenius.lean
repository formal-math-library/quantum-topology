/-
The inner product of the Frobenius norm and the adjoint action on the Lie algebra of a group.
-/
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.UnitaryApprox.Frobenius

/-!
# The Frobenius inner product on the Lie algebra

The Frobenius norm on complex matrices comes from the inner product `re tr (Xᴴ Y)`.  With it the
span of the Lie algebra of a compact group of unitary matrices is an inner product space on which
the adjoint action is skew, and the operators of a principal triple satisfy the hypotheses of the
algebra at a Nahm pole.

## Main definitions

* `Gauge.frobeniusInner n`: the inner product, to be used as a local instance.
* `Gauge.lieAd hcl X`: the commutator with `X` on the span of the Lie algebra.

## Main results

* `Gauge.isTriple_lieAd`, `Gauge.lieAd_skew`, `Gauge.two_mul_inner_le_casimir_lieAd`.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Gauge

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The inner product `re tr (Xᴴ Y)` of the Frobenius norm. -/
@[instance_reducible]
def frobeniusInner : InnerProductSpace ℝ (Matrix n n ℂ) where
  inner X Y := (Xᴴ * Y).trace.re
  norm_sq_eq_re_inner X := by
    rw [UnitaryApprox.frobenius_norm_sq, RCLike.re_to_real,
      ← UnitaryApprox.coe_sum_normSq_eq_trace, Complex.ofReal_re]
  conj_inner_symm X Y := by
    simp only [conj_trivial]
    rw [← Complex.conj_re, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
  add_left X Y Z := by simp [add_mul]
  smul_left X Y r := by simp

variable {n} {G : Submonoid (Matrix n n ℂ)}

/-- The commutator with an element on the span of the Lie algebra of a closed group. -/
def lieAd (hcl : IsClosed (G : Set (Matrix n n ℂ)))
    (X : Submodule.span ℝ (lieAlgebra G)) :
    Submodule.span ℝ (lieAlgebra G) →ₗ[ℝ] Submodule.span ℝ (lieAlgebra G) where
  toFun Y := ⟨(X : Matrix n n ℂ) * Y - Y * X, Submodule.subset_span (commutator_mem_lieAlgebra hcl
    ((mem_span_lieAlgebra_iff hcl).1 X.2) ((mem_span_lieAlgebra_iff hcl).1 Y.2))⟩
  map_add' Y Z := Subtype.ext <| by simp [mul_add, add_mul]; abel
  map_smul' r Y := Subtype.ext <| by simp [smul_sub]

/-- Its values. -/
@[simp]
theorem coe_lieAd_apply (hcl : IsClosed (G : Set (Matrix n n ℂ)))
    (X Y : Submodule.span ℝ (lieAlgebra G)) :
    (lieAd hcl X Y : Matrix n n ℂ) = X * Y - Y * X := rfl

/-- The operators of a triple satisfy the relations of `su(2)`. -/
theorem isTriple_lieAd (hcl : IsClosed (G : Set (Matrix n n ℂ))) {t : Fin 3 → Matrix n n ℂ}
    (hm : ∀ a, t a ∈ lieAlgebra G)
    (h : t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1) :
    let _ := frobeniusInner n
    NahmPole.IsTriple fun a => lieAd hcl ⟨t a, Submodule.subset_span (hm a)⟩ := by
  have key : ∀ a b c : Fin 3, t a * t b - t b * t a = t c →
      ∀ Y : Submodule.span ℝ (lieAlgebra G),
        (t a * (t b * (Y : Matrix n n ℂ) - Y * t b) - (t b * Y - Y * t b) * t a) -
          (t b * (t a * Y - Y * t a) - (t a * Y - Y * t a) * t b) = t c * Y - Y * t c :=
    fun a b c hc Y => by rw [← hc]; noncomm_ring
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun Y => Subtype.ext ?_ <;>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, AddSubgroupClass.coe_sub,
      coe_lieAd_apply]
  exacts [key 0 1 2 h.1 Y, key 1 2 0 h.2.1 Y, key 2 0 1 h.2.2 Y]

/-- The adjoint action of a group of unitary matrices is skew. -/
theorem lieAd_skew (hG : IsCompactSimpleUnitaryGroup G)
    (X P Q : Submodule.span ℝ (lieAlgebra G)) :
    let _ := frobeniusInner n
    ⟪lieAd hG.isClosed X P, Q⟫ = -⟪P, lieAd hG.isClosed X Q⟫ :=
  re_trace_commutator (conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
    ((mem_span_lieAlgebra_iff hG.isClosed).1 X.2))

/-- The Casimir of a principal triple is at least two in the Frobenius inner product. -/
theorem two_mul_inner_le_casimir_lieAd (hG : IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : IsPrincipalTriple G t)
    (p : Submodule.span ℝ (lieAlgebra G)) :
    let _ := frobeniusInner n
    2 * ⟪p, p⟫ ≤
      ⟪p, NahmPole.casimir (fun a => lieAd hG.isClosed ⟨t a, Submodule.subset_span (ht.1 a)⟩) p⟫ := by
  let _ := frobeniusInner n
  refine (two_mul_re_trace_le_casimir hG ht p.2).trans_eq ?_
  simp only [NahmPole.casimir, inner_neg_right, inner_sum]
  rfl

end Gauge
