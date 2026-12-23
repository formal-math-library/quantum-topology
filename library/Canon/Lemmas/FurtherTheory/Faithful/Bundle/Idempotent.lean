/-
Families of idempotent matrices over the space of representations with central holonomy.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Line

/-!
# Idempotents over the representations

The line of `FurtherTheory.Faithful.RelatorLine` is a power of the determinant of the image of a
family of idempotent matrices.  The trace of a product of derivatives of the idempotents is the
curvature of this determinant up to the derivative of a one-form.

## Main definitions

* `FurtherTheory.Faithful.RelatorIdempotent`: such a family.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The conjugates of the matrices with given entries. -/
def conjEntries (k : Matrix (Fin n) (Fin n) ℂ) (e : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    Fin g × Fin 2 → Fin n → Fin n → ℂ :=
  fun x => k * Matrix.of (e x) * star k

variable (g n d) in
/-- A family of idempotent matrices over the representations with central holonomy, carried by
the group `SU(n)` to its conjugates, with a one-form.  The curvature of the determinant of their
images, with the derivative of the one-form, is that of the prequantum line bundle of level
one. -/
structure RelatorIdempotent where
  /-- The coordinates. -/
  κ : Type
  /-- There are finitely many coordinates. -/
  [fintype : Fintype κ]
  /-- The coordinates have decidable equality. -/
  [decidableEq : DecidableEq κ]
  /-- The idempotents. -/
  idem : (Fin g × Fin 2 → Fin n → Fin n → ℂ) → Matrix κ κ ℂ
  contDiffAt_idem : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (i j : κ),
    ContDiffAt ℝ ∞ (fun e => idem e i j) (entries ρ)
  mul_self : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
    idem (entries ρ) * idem (entries ρ) = idem (entries ρ)
  /-- The rank of the idempotents. -/
  rank : ℕ
  trace_idem : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
    (idem (entries ρ)).trace = rank
  /-- The action of the matrices. -/
  ext : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix κ κ ℂ
  ext_mul_idem : ∀ (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)),
      ext (ConjAct.ofConjAct k).1 * idem (entries ρ) =
        idem (entries (k • ρ)) * ext (ConjAct.ofConjAct k).1
  /-- The traces on the images of the matrices that commute with a representation. -/
  exists_trace_ext_mul : ∃ N : ℤ, ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (X : Matrix (Fin n) (Fin n) ℂ), (∀ x, Commute X (ρ.1 (some x)).1) →
      ampleMultiple n d * (ext X * idem (entries ρ)).trace = N * X.trace
  /-- The one-form. -/
  form : (Fin g × Fin 2 → Fin n → Fin n → ℂ) → (Fin g × Fin 2 → Fin n → Fin n → ℂ) → ℝ
  isLinearMap_form : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
    IsLinearMap ℝ (form (entries ρ))
  contDiffAt_form : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (e),
    ContDiffAt ℝ ∞ (fun p : (Fin g × Fin 2 → Fin n → Fin n → ℂ) ×
      (Fin g × Fin 2 → Fin n → Fin n → ℂ) => form p.1 p.2) (entries ρ, e)
  form_conj : ∀ (k : specialUnitaryGroup (Fin n) ℂ)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (e),
      form (conjEntries k.1 (entries ρ)) (conjEntries k.1 e) = form (entries ρ) e
  /-- The orbits of `SU(n)` are horizontal. -/
  form_orbit : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (X : Matrix (Fin n) (Fin n) ℂ), star X = -X → X.trace = 0 →
      (ext X * idem (entries ρ)).trace.im +
        form (entries ρ) (fun x => X * Matrix.of (entries ρ x) - Matrix.of (entries ρ x) * X) = 0
  /-- The curvature. -/
  curvature : ∀ (F : ℝ × ℝ → IrreducibleRep g n d) (c c' : (F 0).tangentCocycles)
    (Q₁ Q₂ : Matrix κ κ ℂ),
    (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q) →
    (∀ i j, Q₁ i j = fderiv ℝ (fun q => idem (entries (F q).1) i j) 0 (1, 0)) →
    (∀ i j, Q₂ i j = fderiv ℝ (fun q => idem (entries (F q).1) i j) 0 (0, 1)) →
    (∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (1, 0) x) *
      star ((F 0).holonomy (FreeGroup.of x))) →
    (∀ x, c'.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (0, 1) x) *
      star ((F 0).holonomy (FreeGroup.of x))) →
    (idem (entries (F 0).1) * (Q₁ * Q₂ - Q₂ * Q₁)).trace.im +
      (fderiv ℝ (fun q => form (entries (F q).1) (fderiv ℝ (fun q => entries (F q).1) q (0, 1)))
          0 (1, 0) -
        fderiv ℝ (fun q => form (entries (F q).1) (fderiv ℝ (fun q => entries (F q).1) q (1, 0)))
          0 (0, 1)) =
      -(2 * π) * (2 * atiyahBottPairing c c')

end FurtherTheory.Faithful
