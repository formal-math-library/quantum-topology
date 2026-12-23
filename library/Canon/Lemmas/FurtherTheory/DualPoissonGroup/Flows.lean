/-
Derivations of a generated algebra of functions from flows, and the Jacobi identity of a bivector.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Derivations along flows

If the generators of an algebra of functions on a type have derivatives along flows, and these
derivatives lie in the algebra, then the algebra has the derivatives as derivations. Three
commuting derivations with coordinates `a`, `b` give the Poisson bivectors
`k (a ∂₀∧∂₁ - b ∂₀∧∂₂) + w ∂₁∧∂₂`, for `w` killed by `∂₁` and `∂₂`.

* `FurtherTheory.FlowDerivations.exists_derivation`: the derivation of one flow.
* `FurtherTheory.FlowDerivations.commute_of_generators`: derivations commute if they do so on the
  generators.
* `FurtherTheory.FlowDerivations.jacobi`: the Jacobi identity of the bivector.
* `FurtherTheory.FlowDerivations.bracket_ext`: a Poisson bracket is fixed by its values on the
  generators.
-/

namespace FurtherTheory.FlowDerivations

variable {P κ : Type*} (g : κ → P → ℂ)

/-- The derivation of an algebra of functions along a flow, from the derivatives of its
generators. -/
theorem exists_derivation (ρ : ℂ → P → P) (hρ : ∀ p, ρ 0 p = p) (d : κ → P → ℂ)
    (hd : ∀ k p, HasDerivAt (fun t => g k (ρ t p)) (d k p) 0)
    (hmem : ∀ k, d k ∈ Algebra.adjoin ℂ (Set.range g)) :
    ∃ D : Derivation ℂ (Algebra.adjoin ℂ (Set.range g)) (Algebra.adjoin ℂ (Set.range g)),
      (∀ (f : Algebra.adjoin ℂ (Set.range g)) p,
          HasDerivAt (fun t => (f : P → ℂ) (ρ t p)) ((D f : P → ℂ) p) 0) ∧
        ∀ k, (D ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩ : P → ℂ) = d k := by
  have key : ∀ f ∈ Algebra.adjoin ℂ (Set.range g), ∃ f' ∈ Algebra.adjoin ℂ (Set.range g),
      ∀ p, HasDerivAt (fun t => f (ρ t p)) (f' p) 0 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨k, rfl⟩ := hf; exact ⟨d k, hmem k, hd k⟩
    | algebraMap r => exact ⟨0, zero_mem _, fun p => hasDerivAt_const 0 r⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', hA⟩ := ha
      obtain ⟨b', hb', hB⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', fun p => (hA p).add (hB p)⟩
    | mul a b hma hmb ha hb =>
      obtain ⟨a', ha', hA⟩ := ha
      obtain ⟨b', hb', hB⟩ := hb
      refine ⟨a' * b + a * b', add_mem (mul_mem ha' hmb) (mul_mem hma hb'), fun p => ?_⟩
      have h := (hA p).fun_mul (hB p)
      simp only [hρ] at h
      exact h
  choose F hF hderiv using fun f : Algebra.adjoin ℂ (Set.range g) => key f.1 f.2
  have huniq : ∀ (f : Algebra.adjoin ℂ (Set.range g)) (h : P → ℂ),
      (∀ p, HasDerivAt (fun t => (f : P → ℂ) (ρ t p)) (h p) 0) → F f = h :=
    fun f h hh => funext fun p => (hderiv f p).unique (hh p)
  refine ⟨Derivation.mk'
    { toFun := fun f => ⟨F f, hF f⟩
      map_add' := fun f f' => Subtype.ext <| huniq _ (F f + F f') fun p =>
        (hderiv f p).add (hderiv f' p)
      map_smul' := fun r f => Subtype.ext <| huniq _ (r • F f) fun p =>
        (hderiv f p).fun_const_smul r }
    fun f f' => Subtype.ext <| huniq _
      ((f : P → ℂ) * F f' + (f' : P → ℂ) * F f) fun p => by
        have h := (hderiv f p).fun_mul (hderiv f' p)
        simp only [hρ] at h
        exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring),
    hderiv, fun k => huniq _ _ (hd k)⟩

variable {g}

/-- Induction over a generated algebra of functions. -/
theorem adjoin_induction_subtype {Q : Algebra.adjoin ℂ (Set.range g) → Prop}
    (hc : ∀ k, Q ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩) (hr : ∀ r, Q (algebraMap ℂ _ r))
    (hadd : ∀ f h, Q f → Q h → Q (f + h)) (hmul : ∀ f h, Q f → Q h → Q (f * h))
    (f : Algebra.adjoin ℂ (Set.range g)) : Q f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hc k
  | algebraMap r => exact hr r
  | add a b _ _ ha hb => exact hadd _ _ ha hb
  | mul a b _ _ ha hb => exact hmul _ _ ha hb

/-- Two derivations commute if they do so on the generators. -/
theorem commute_of_generators
    {D D' : Derivation ℂ (Algebra.adjoin ℂ (Set.range g)) (Algebra.adjoin ℂ (Set.range g))}
    (h : ∀ k, D (D' ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩) =
      D' (D ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩))
    (f : Algebra.adjoin ℂ (Set.range g)) : D (D' f) = D' (D f) := by
  induction f using adjoin_induction_subtype with
  | hc k => exact h k
  | hr r => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmul a b ha hb => simp [ha, hb]; ring

/-- A Poisson bracket on a generated algebra of functions is fixed by its values on generators. -/
theorem bracket_ext {P Q : PoissonAlgebra ℂ (Algebra.adjoin ℂ (Set.range g))}
    (h : ∀ k l, P.bracket ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
        ⟨g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ =
      Q.bracket ⟨g k, Algebra.subset_adjoin ⟨k, rfl⟩⟩ ⟨g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) :
    P.bracket = Q.bracket := by
  have hskew : ∀ (P : PoissonAlgebra ℂ (Algebra.adjoin ℂ (Set.range g))) a b,
      P.bracket a b = -P.bracket b a := fun P a b => by
    have e := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self] at e
    linear_combination e
  have hconst : ∀ (P : PoissonAlgebra ℂ (Algebra.adjoin ℂ (Set.range g))) a r,
      P.bracket a (algebraMap ℂ _ r) = 0 := fun P a r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    have e := P.leibniz a 1 1
    simp only [mul_one, one_mul] at e
    rw [show P.bracket a 1 = 0 by linear_combination -e, smul_zero]
  have hext : ∀ a, (∀ l, P.bracket a ⟨g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ =
      Q.bracket a ⟨g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) → ∀ b, P.bracket a b = Q.bracket a b :=
    fun a ha b => by
      induction b using adjoin_induction_subtype with
      | hc k => exact ha k
      | hr r => rw [hconst, hconst]
      | hadd x y hx hy => rw [map_add, map_add, hx, hy]
      | hmul x y hx hy => rw [P.leibniz, Q.leibniz, hx, hy]
  refine LinearMap.ext fun a => LinearMap.ext fun b => hext a (fun l => ?_) b
  rw [hskew P, hskew Q, hext _ (fun k => h l k) a]

/-- The bivector `k (a D₀∧D₁ - b D₀∧D₂) + w D₁∧D₂`, as a biderivation. -/
def bivector {A : Type*} [CommRing A] [Algebra ℂ A] (D₀ D₁ D₂ : Derivation ℂ A A) (k : ℂ)
    (a b w : A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun f g => algebraMap ℂ A k * (a * (D₀ f * D₁ g - D₁ f * D₀ g)) -
      algebraMap ℂ A k * (b * (D₀ f * D₂ g - D₂ f * D₀ g)) + w * (D₁ f * D₂ g - D₂ f * D₁ g))
    (fun f f' g => by simp; ring)
    (fun r f g => by simp [Algebra.smul_def]; ring)
    (fun f g g' => by simp; ring)
    (fun r f g => by simp [Algebra.smul_def]; ring)

/-- The value of the bivector. -/
theorem bivector_apply {A : Type*} [CommRing A] [Algebra ℂ A] (D₀ D₁ D₂ : Derivation ℂ A A)
    (k : ℂ) (a b w f g : A) :
    bivector D₀ D₁ D₂ k a b w f g = algebraMap ℂ A k * (a * (D₀ f * D₁ g - D₁ f * D₀ g)) -
      algebraMap ℂ A k * (b * (D₀ f * D₂ g - D₂ f * D₀ g)) + w * (D₁ f * D₂ g - D₂ f * D₁ g) := rfl

/-- The bivector is a derivation in the second argument. -/
theorem bivector_mul {A : Type*} [CommRing A] [Algebra ℂ A] (D₀ D₁ D₂ : Derivation ℂ A A)
    (k : ℂ) (a b w f g h : A) :
    bivector D₀ D₁ D₂ k a b w f (g * h) =
      g * bivector D₀ D₁ D₂ k a b w f h + h * bivector D₀ D₁ D₂ k a b w f g := by
  simp [bivector_apply]
  ring

/-- The bivector satisfies the Jacobi identity. -/
theorem jacobi {A : Type*} [CommRing A] [Algebra ℂ A] {D₀ D₁ D₂ : Derivation ℂ A A} {k : ℂ}
    {a b w : A} (h10 : ∀ u, D₁ (D₀ u) = D₀ (D₁ u)) (h20 : ∀ u, D₂ (D₀ u) = D₀ (D₂ u))
    (h21 : ∀ u, D₂ (D₁ u) = D₁ (D₂ u)) (a0 : D₀ a = 0) (b0 : D₀ b = 0) (a1 : D₁ a = 1)
    (b1 : D₁ b = 0) (a2 : D₂ a = 0) (b2 : D₂ b = 1) (w1 : D₁ w = 0) (w2 : D₂ w = 0) (f g h : A) :
    bivector D₀ D₁ D₂ k a b w f (bivector D₀ D₁ D₂ k a b w g h) =
      bivector D₀ D₁ D₂ k a b w (bivector D₀ D₁ D₂ k a b w f g) h +
        bivector D₀ D₁ D₂ k a b w g (bivector D₀ D₁ D₂ k a b w f h) := by
  simp only [bivector, LinearMap.mk₂_apply]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    Derivation.map_algebraMap, a0, b0, a1, b1, a2, b2, w1, w2, h10, h20, h21]
  ring

end FurtherTheory.FlowDerivations
