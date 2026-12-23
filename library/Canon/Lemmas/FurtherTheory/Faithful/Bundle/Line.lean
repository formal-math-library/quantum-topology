/-
Hermitian lines with a connection over the space of representations with central holonomy.
-/
import Canon.QuantumRep.SUn.Prequantum.LineBundle

/-!
# Hermitian lines over the representations

The prequantum line bundle of the moduli space of flat `SU(n)`-connections comes from a line
bundle over the space of representations on which `SU(n)` acts.  Here it is a family of lines in a
fixed Hermitian space, with a unitary representation that carries the line of a representation to
that of its conjugate, and with a connection, the one induced from the Hermitian space plus a
one-form.

## Main definitions

* `FurtherTheory.Faithful.entries`: the matrix entries of a representation at the generators.
* `FurtherTheory.Faithful.RelatorLine`: such a line with the curvature of the prequantum bundle.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The matrix entries of a representation at the generators. -/
def entries (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    Fin g × Fin 2 → Fin n → Fin n → ℂ :=
  fun x i j => (ρ.1 (some x)).1 i j

/-- The connection form at a unit vector `v` over a point `x`, on the velocity `v'` of the vector
over the velocity `x'` of the point, for a one-form `a`. -/
def connectionForm {V ι : Type*} [Fintype ι] (a : V → V → ℝ) (x x' : V) (v v' : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ v').im + a x x'

variable (g n d) in
/-- A family of lines in a Hermitian space over the representations with central holonomy, with an
action of `SU(n)` and an invariant connection that has the curvature of the prequantum line bundle
and for which the orbits of `SU(n)` are horizontal.  The stabilisers of the representations act
trivially on the lines. -/
structure RelatorLine where
  /-- The coordinates of the Hermitian space. -/
  ι : Type
  /-- There are finitely many coordinates. -/
  [fintype : Fintype ι]
  /-- The coordinates have decidable equality. -/
  [decidableEq : DecidableEq ι]
  /-- The orthogonal projection to the line over a point. -/
  proj : (Fin g × Fin 2 → Fin n → Fin n → ℂ) → Matrix ι ι ℂ
  contDiffAt_proj : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (i j : ι),
    ContDiffAt ℝ ∞ (fun e => proj e i j) (entries ρ)
  exists_unit : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), ∃ v : ι → ℂ,
    star v ⬝ᵥ v = 1 ∧ proj (entries ρ) = vecMulVec v (star v)
  /-- The action of the special unitary group. -/
  act : Matrix (Fin n) (Fin n) ℂ → Matrix ι ι ℂ
  contDiff_act : ∀ i j : ι, ContDiff ℝ ∞ fun e : Fin n → Fin n → ℂ => act (Matrix.of e) i j
  act_one : act 1 = 1
  act_mul : ∀ k k' : specialUnitaryGroup (Fin n) ℂ, act (k.1 * k'.1) = act k.1 * act k'.1
  act_mul_star : ∀ k : specialUnitaryGroup (Fin n) ℂ, act k.1 * star (act k.1) = 1
  act_proj : ∀ (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)),
      act (ConjAct.ofConjAct k).1 * proj (entries ρ) =
        proj (entries (k • ρ)) * act (ConjAct.ofConjAct k).1
  act_of_smul_eq : ∀ (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)), k • ρ = ρ →
      act (ConjAct.ofConjAct k).1 * proj (entries ρ) = proj (entries ρ)
  /-- The one-form of the connection. -/
  form : (Fin g × Fin 2 → Fin n → Fin n → ℂ) → (Fin g × Fin 2 → Fin n → Fin n → ℂ) → ℝ
  isLinearMap_form : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
    IsLinearMap ℝ (form (entries ρ))
  contDiffAt_form : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (e),
    ContDiffAt ℝ ∞ (fun p : (Fin g × Fin 2 → Fin n → Fin n → ℂ) ×
      (Fin g × Fin 2 → Fin n → Fin n → ℂ) => form p.1 p.2) (entries ρ, e)
  /-- The connection is invariant and the orbits are horizontal. -/
  basic : ∀ (k : ℝ → ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) (v : ℝ → ι → ℂ) (t : ℝ),
    (∀ i j, DifferentiableAt ℝ (fun s => (ConjAct.ofConjAct (k s)).1 i j) t) →
    DifferentiableAt ℝ (fun s => entries (γ s)) t → DifferentiableAt ℝ v t →
    (∀ᶠ s in 𝓝 t, star (v s) ⬝ᵥ v s = 1 ∧ proj (entries (γ s)) *ᵥ v s = v s) →
      connectionForm form (entries (k t • γ t)) (deriv (fun s => entries (k s • γ s)) t)
          (act (ConjAct.ofConjAct (k t)).1 *ᵥ v t)
          (deriv (fun s => act (ConjAct.ofConjAct (k s)).1 *ᵥ v s) t) =
        connectionForm form (entries (γ t)) (deriv (fun s => entries (γ s)) t) (v t) (deriv v t)
  /-- The curvature is that of the prequantum line bundle. -/
  curvature : ∀ (F : ℝ × ℝ → IrreducibleRep g n d) (v : ℝ × ℝ → ι → ℂ)
      (c c' : (F 0).tangentCocycles),
    (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q ∧ ContDiffAt ℝ ∞ v q ∧
      star (v q) ⬝ᵥ v q = 1 ∧ proj (entries (F q).1) *ᵥ v q = v q) →
    (∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (1, 0) x) *
      star ((F 0).holonomy (FreeGroup.of x))) →
    (∀ x, c'.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (0, 1) x) *
      star ((F 0).holonomy (FreeGroup.of x))) →
    fderiv ℝ (fun q => connectionForm form (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q (0, 1)) (v q) (fderiv ℝ v q (0, 1))) 0 (1, 0) -
      fderiv ℝ (fun q => connectionForm form (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q (1, 0)) (v q) (fderiv ℝ v q (1, 0))) 0 (0, 1) =
      -(2 * π) * (2 * ampleMultiple n d * atiyahBottPairing c c')

end FurtherTheory.Faithful
