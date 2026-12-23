/-
The clauses of the plethysm formula read over a field.
-/
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.SymmetricFunction.SchurIndependent

/-!
# Closed idempotents over a ring inside a field

For closed idempotents over a ring inside a field with transcendental `s` the images are the
normalised closures over the field, so they form a basis of the closed braids, the image of the
Schur functions.

## Main results

* `Homfly.TorusPlethysm.map_idempotentClosure_eq`: the images.
* `Homfly.TorusPlethysm.linearIndependent_and_span_eq`: the basis and the isomorphism.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open MvPolynomial Annulus

variable {R : Type*} [CommRing R] {K : Type} [Field K] [CharZero K] {σ : R →+* K} {x v s : Rˣ}
  {x' v' s' : Kˣ} (h : ParamMap σ x v ((s : R) - ↑s⁻¹) x' v' ((s' : K) - ↑s'⁻¹))
  (hs : σ s = s') (hst : Transcendental ℤ (s' : K))

include hs hst in
/-- The image of a closed idempotent is the normalised closure over the field. -/
theorem map_idempotentClosure_eq {ν : YoungDiagram} {Q}
    (hQ : IsIdempotentClosure x v s ν Q) {α : K}
    (hα : braidSkeinClass ((x'⁻¹ : Kˣ) : K) ((s' : K) - ↑s'⁻¹) ν.cells.card (aistonMortonSum x' s' ν) *
        braidSkeinClass ((x'⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum x' s' ν) =
      α • braidSkeinClass ((x'⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum x' s' ν)) :
    ClosedSkein.map h Q = α⁻¹ • closure x' v' _ _
      (braidSkeinClass ((x'⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum x' s' ν)) := by
  obtain ⟨β, hβ, hQ'⟩ := hQ.map h hs
  rw [aistonMortonElement, mkAlgHom_eq_skeinClass] at hβ hQ'
  have he : α = β := by
    by_contra hne
    refine (exists_smul_mul_self x' s' rfl hst ν).1 ?_
    refine (inv_smul_smul₀ (sub_ne_zero.2 hne) _).symm.trans ?_
    rw [sub_smul]
    refine (congrArg ((α - (β : K))⁻¹ • ·) ?_).trans (smul_zero _)
    exact sub_eq_zero.2 (hα.symm.trans hβ)
  rw [he]
  exact (eq_inv_smul_iff₀ (Units.ne_zero β)).2 hQ'

variable (hinj : Function.Injective σ)
  (hK : ∀ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x' v' ((s' : K) - ↑s'⁻¹),
    (∀ p q, f (p * q) = mul x' v' _ (f p) (f q)) →
    f 1 = ClosedSkein.mk x' v' _ (ClosedLink.empty region) →
    (∀ j, f (X j) = braidClosure x' v' _
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) →
    Function.Injective f)
  (htR : HeckeAlgebraB.ContentRep.Admissible (s * s))
  {Q : YoungDiagram → ClosedSkein region x v ((s : R) - ((s⁻¹ : Rˣ) : R))}
  (hQ : ∀ μ : YoungDiagram, IsIdempotentClosure x v s μ (Q μ))

include h hs hst hinj hK htR hQ in
/-- **The closed idempotents are a basis of the closed braids, the image of the Schur functions
under an isomorphism of algebras.** -/
theorem linearIndependent_and_span_eq :
    LinearIndependent R Q ∧
      Submodule.span R (Set.range Q) = ⨆ n, closureSpan x v ((s : R) - ((s⁻¹ : Rˣ) : R)) n ∧
      ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v ((s : R) - ((s⁻¹ : Rˣ) : R)),
        f 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
        (∀ p q, f (p * q) = mul x v _ (f p) (f q)) ∧ Function.Injective f ∧
        LinearMap.range f = ⨆ n, closureSpan x v _ n ∧
        ∀ μ, f (SymmetricFunction.schur R μ) = Q μ := by
  have hQ' : ∀ (ν : YoungDiagram) (α : K), _ → _ := fun ν α hα =>
    map_idempotentClosure_eq h hs hst (hQ ν) (α := α) hα
  obtain ⟨f, hf1, hmul, hfinj, hrange, hfQ⟩ :=
    exists_algebraMap_schur h hinj hK hs rfl hst htR (fun μ => (hQ μ).mem_closureSpan) hQ'
  refine ⟨?_, span_range_eq h hinj hK hs rfl hst htR (fun μ => (hQ μ).mem_closureSpan) hQ', f, hf1, hmul, hfinj,
    hrange, hfQ⟩
  rw [show Q = f ∘ fun μ => SymmetricFunction.schur R μ from funext fun μ => (hfQ μ).symm]
  exact (SymmetricFunction.linearIndependent_schur R).map' f (LinearMap.ker_eq_bot.2 hfinj)

end Homfly.TorusPlethysm
