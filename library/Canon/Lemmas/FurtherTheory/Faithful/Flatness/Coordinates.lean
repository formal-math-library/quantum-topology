/-
Holomorphic coordinates on a family of polarised symplectic manifolds, in terms of its functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Algebra
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Holomorphic coordinates and the half-density connection

Coordinates `z_a` that are holomorphic for a family of complex structures give the polarised bracket
of `FurtherTheory.Faithful.PolarisedBracket`: the vector fields of type `(1, 0)` are the
combinations of the `∂/∂z_a`.  Sections of a line bundle twisted by half-densities have a Lie
derivative along these fields.

## Main definitions

* `FurtherTheory.Faithful.HolomorphicCoordinates`: coordinates and a Poisson bracket of type
  `(1, 1)`.
* `FurtherTheory.Faithful.HolomorphicCoordinates.halfLie`: the Lie derivative.

## Main result

* `FurtherTheory.Faithful.HolomorphicCoordinates.commutator_order_le_one`.
-/

namespace FurtherTheory.Faithful

open Finset

/-- Holomorphic coordinates `z_a` on a family of polarised symplectic manifolds with the algebra `A`
of functions, with the derivations `∂/∂z_a` and `∂/∂z̄_a` and the Poisson bracket, of type
`(1, 1)`. -/
structure HolomorphicCoordinates (𝕜 A ι : Type*) [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A]
    [Fintype ι] [DecidableEq ι] where
  /-- The Poisson bracket. -/
  bracket : A →ₗ[𝕜] A →ₗ[𝕜] A
  /-- The coordinates. -/
  z : ι → A
  /-- The derivations `∂/∂z_a`. -/
  del : ι → Derivation 𝕜 A A
  /-- The derivations `∂/∂z̄_a`. -/
  delbar : ι → Derivation 𝕜 A A
  jacobi : ∀ f h l, bracket f (bracket h l) = bracket (bracket f h) l + bracket h (bracket f l)
  del_z : ∀ a b, del a (z b) = if a = b then 1 else 0
  delbar_z : ∀ a b, delbar a (z b) = 0
  del_comm : ∀ a b f, del a (del b f) = del b (del a f)
  delbar_del : ∀ a b f, delbar a (del b f) = del b (delbar a f)
  bracket_eq : ∀ f h, bracket f h =
    ∑ a, (bracket f (z a) * del a h - bracket h (z a) * del a f)
  bracket_z : ∀ f, (∀ a, delbar a f = 0) → ∀ a, bracket f (z a) = 0

namespace HolomorphicCoordinates

variable {𝕜 A ι : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A] [Fintype ι] [DecidableEq ι]
  (Z : HolomorphicCoordinates 𝕜 A ι)

/-- The vector field `∑ c_a ∂/∂z_a`. -/
def field : (ι → A) →ₗ[A] Derivation 𝕜 A A :=
  Fintype.linearCombination A Z.del

theorem field_apply (c : ι → A) (f : A) : Z.field c f = ∑ a, c a * Z.del a f := by
  rw [field, Fintype.linearCombination_apply, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
    Finset.sum_apply]
  rfl

theorem field_z (c : ι → A) (b : ι) : Z.field c (Z.z b) = c b := by
  simp [field_apply, Z.del_z]

theorem lie_field (c e : ι → A) :
    ⁅Z.field c, Z.field e⁆ = Z.field fun a => Z.field c (e a) - Z.field e (c a) := by
  ext f
  have h : ∀ c e : ι → A, Z.field c (Z.field e f) =
      ∑ a, Z.field c (e a) * Z.del a f + ∑ a, ∑ b, c a * e b * Z.del a (Z.del b f) := by
    intro c e
    rw [field_apply Z e, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · simp only [field_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h' : ∑ a, ∑ b, c a * e b * Z.del a (Z.del b f) =
      ∑ a, ∑ b, e a * c b * Z.del a (Z.del b f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Z.del_comm]
    ring
  rw [Derivation.commutator_apply, h, h, h', field_apply]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The polarised bracket of holomorphic coordinates. -/
def toPolarisedBracket : PolarisedBracket 𝕜 A where
  bracket := Z.bracket
  fields :=
    { carrier := Set.range Z.field
      add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨e, rfl⟩; exact ⟨c + e, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro r _ ⟨c, rfl⟩
        exact ⟨algebraMap 𝕜 A r • c, by rw [map_smul, algebraMap_smul]⟩
      lie_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨e, rfl⟩; exact ⟨_, (Z.lie_field c e).symm⟩ }
  hol := {f | ∀ a, Z.delbar a f = 0}
  ham f := Z.field fun a => Z.bracket f (Z.z a)
  jacobi := Z.jacobi
  ham_mem f := ⟨_, rfl⟩
  ham_hol f hf := by
    rw [show (fun a => Z.bracket f (Z.z a)) = 0 from funext (Z.bracket_z f hf), map_zero]
  bracket_eq f h := by rw [Z.bracket_eq, field_apply, field_apply, Finset.sum_sub_distrib]
  eq_zero_of_hol := by
    rintro _ ⟨c, rfl⟩ h
    have hc : c = 0 := funext fun a => by
      rw [← Z.field_z c a, h _ fun b => Z.delbar_z b a, Pi.zero_apply]
    rw [hc, map_zero]

/-- The Lie derivative along `X` of sections twisted by a power of the densities: for a one-form
`ψ` it is `X + ψ(X) + r div X`. -/
def halfLie (ψ : ι → A) (r : 𝕜) : Derivation 𝕜 A A →ₗ[𝕜] Module.End 𝕜 A where
  toFun X := (X : A →ₗ[𝕜] A) +
    Algebra.lmul 𝕜 A (∑ a, ψ a * X (Z.z a) + r • ∑ a, Z.del a (X (Z.z a)))
  map_add' X Y := by
    simp only [Derivation.add_apply, map_add, mul_add, Finset.sum_add_distrib, smul_add,
      Derivation.coe_add_linearMap]
    abel
  map_smul' c X := by
    simp only [Derivation.smul_apply, Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum,
      smul_comm r c, ← smul_add, map_smul, Derivation.coe_smul_linearMap, RingHom.id_apply]

theorem halfLie_apply (ψ : ι → A) (r : 𝕜) (X : Derivation 𝕜 A A) (F : A) :
    Z.halfLie ψ r X F =
      X F + (∑ a, ψ a * X (Z.z a) + r • ∑ a, Z.del a (X (Z.z a))) * F := rfl

theorem lie_halfLie_lmul (ψ : ι → A) (r : 𝕜) (X : Derivation 𝕜 A A) (f : A) :
    ⁅Z.halfLie ψ r X, Algebra.lmul 𝕜 A f⁆ = Algebra.lmul 𝕜 A (X f) := by
  ext F
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, halfLie_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Derivation.leibniz, smul_eq_mul]
  ring

/-- The divergence `∑ ∂c_a/∂z_a` is a cocycle. -/
theorem sum_del_lie (c e : ι → A) :
    ∑ a, Z.del a (Z.field c (e a) - Z.field e (c a)) =
      Z.field c (∑ a, Z.del a (e a)) - Z.field e (∑ a, Z.del a (c a)) := by
  have h : ∀ c e : ι → A, ∑ a, Z.del a (Z.field c (e a)) =
      Z.field c (∑ a, Z.del a (e a)) + ∑ a, ∑ b, Z.del a (c b) * Z.del b (e a) := by
    intro c e
    simp only [field_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [Z.del_comm]
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have h' : ∑ a, ∑ b, Z.del a (c b) * Z.del b (e a) = ∑ a, ∑ b, Z.del a (e b) * Z.del b (c a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [h, h, h']
  ring

/-- A closed one-form is a cocycle. -/
theorem sum_mul_lie {ψ : ι → A} (hψ : ∀ a b, Z.del a (ψ b) = Z.del b (ψ a)) (c e : ι → A) :
    ∑ a, ψ a * (Z.field c (e a) - Z.field e (c a)) =
      Z.field c (∑ a, ψ a * e a) - Z.field e (∑ a, ψ a * c a) := by
  have h : ∀ c e : ι → A, Z.field c (∑ a, ψ a * e a) =
      ∑ a, ψ a * Z.field c (e a) + ∑ a, ∑ b, e a * c b * Z.del b (ψ a) := by
    intro c e
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by
      rw [field_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  have h' : ∑ a, ∑ b, e a * c b * Z.del b (ψ a) = ∑ a, ∑ b, c a * e b * Z.del b (ψ a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hψ]
    ring
  rw [h, h, h']
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem lie_halfLie {ψ : ι → A} (hψ : ∀ a b, Z.del a (ψ b) = Z.del b (ψ a)) (r : 𝕜)
    (c e : ι → A) : ⁅Z.halfLie ψ r (Z.field c), Z.halfLie ψ r (Z.field e)⁆ =
      Z.halfLie ψ r ⁅Z.field c, Z.field e⁆ := by
  ext F
  have h1 := Z.sum_del_lie c e
  have h2 := Z.sum_mul_lie hψ c e
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, halfLie_apply,
    Derivation.leibniz, smul_eq_mul, field_z, map_add, Derivation.map_smul, lie_field, h1, h2]
  rw [← lie_field, Derivation.commutator_apply]
  simp only [smul_sub]
  ring

/-- The operator `∑ (∂_a + α_a) G_ab (∂_b + β_b)`. -/
def secondOrder (α β : ι → A) (G : ι → ι → A) : Module.End 𝕜 A :=
  ∑ a, ∑ b, ((Z.del a : A →ₗ[𝕜] A) + Algebra.lmul 𝕜 A (α a)) * Algebra.lmul 𝕜 A (G a b) *
    ((Z.del b : A →ₗ[𝕜] A) + Algebra.lmul 𝕜 A (β b))

theorem secondOrder_apply (α β : ι → A) (G : ι → ι → A) (F : A) :
    Z.secondOrder α β G F = ∑ a, ∑ b, (Z.del a (G a b * (Z.del b F + β b * F)) +
      α a * (G a b * (Z.del b F + β b * F))) := by
  simp only [secondOrder, LinearMap.sum_apply]
  rfl

/-- The commutator of a second order operator with a function. -/
theorem secondOrder_mul [Invertible (2 : 𝕜)] (α β : ι → A) {G : ι → ι → A}
    (hG : ∀ a b, G a b = G b a) (φ F : A) :
    Z.secondOrder α β G (φ * F) = φ * Z.secondOrder α β G F +
      (2 : 𝕜) • Z.halfLie (fun a => (⅟2 : 𝕜) • (α a + β a)) ⅟2
        (Z.field fun a => ∑ b, G a b * Z.del b φ) F := by
  have e1 : ∀ x : A, (2 : 𝕜) • ((⅟2 : 𝕜) • x) = x := fun x => by
    rw [smul_smul, mul_invOf_self, one_smul]
  rw [halfLie_apply, smul_add, ← smul_mul_assoc, smul_add, e1]
  simp only [field_z, smul_mul_assoc, ← Finset.smul_sum, e1]
  have e2 : ∑ a, ∑ b, G a b * Z.del a φ * Z.del b F = ∑ a, ∑ b, G a b * Z.del b φ * Z.del a F := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hG]
  have e3 : ∑ a, ∑ b, G a b * Z.del a φ * β b = ∑ a, ∑ b, G a b * Z.del b φ * β a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hG]
  simp only [secondOrder_apply, field_apply]
  have e4 : (2 : 𝕜) • ∑ a, (∑ b, G a b * Z.del b φ) * Z.del a F =
      ∑ a, ∑ b, G a b * Z.del a φ * Z.del b F + ∑ a, ∑ b, G a b * Z.del b φ * Z.del a F := by
    rw [e2, ← two_smul 𝕜]
    simp only [Finset.sum_mul]
  rw [e4]
  have e5 : ∀ a b, Z.del a (G a b * (Z.del b (φ * F) + β b * (φ * F))) +
      α a * (G a b * (Z.del b (φ * F) + β b * (φ * F))) =
      φ * (Z.del a (G a b * (Z.del b F + β b * F)) + α a * (G a b * (Z.del b F + β b * F))) +
      (G a b * Z.del a φ * Z.del b F + G a b * Z.del b φ * Z.del a F) +
      (G a b * Z.del a φ * β b * F + α a * (G a b * Z.del b φ) * F +
        Z.del a (G a b * Z.del b φ) * F) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  simp only [e5, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e3, add_mul, map_sum]
  simp only [Finset.mul_sum, mul_comm, mul_left_comm]
  ring

theorem bracket_swap (f h : A) : Z.bracket f h = -Z.bracket h f :=
  Z.toPolarisedBracket.bracket_swap f h

section Variation

variable {Z} {σ : Derivation 𝕜 A A}

/-- The bracket with the variation of a coordinate is symmetric. -/
theorem bracket_variation_symm
    (hσ : ∀ f h, σ (Z.bracket f h) = Z.bracket (σ f) h + Z.bracket f (σ h)) (a b : ι) :
    Z.bracket (σ (Z.z a)) (Z.z b) = Z.bracket (σ (Z.z b)) (Z.z a) := by
  have h := hσ (Z.z a) (Z.z b)
  rw [Z.bracket_z _ fun c => Z.delbar_z c a, map_zero,
    Z.bracket_swap (Z.z a) (σ (Z.z b))] at h
  exact (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h.symm))

/-- The variation of a holomorphic function in terms of those of the coordinates. -/
theorem bracket_variation
    (hσ : ∀ f h, σ (Z.bracket f h) = Z.bracket (σ f) h + Z.bracket f (σ h)) {φ : A}
    (hφ : ∀ a, Z.delbar a φ = 0) (a : ι) :
    Z.bracket (σ φ) (Z.z a) = ∑ b, Z.bracket (σ (Z.z a)) (Z.z b) * Z.del b φ := by
  have h := hσ φ (Z.z a)
  rw [Z.bracket_z _ hφ, map_zero, Z.bracket_swap φ (σ (Z.z a))] at h
  have h' := (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h.symm))
  refine h'.trans ((Z.bracket_eq _ _).trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [Z.bracket_z _ hφ, zero_mul, sub_zero]

/-- Variations of holomorphic functions have holomorphic brackets with holomorphic functions, if
those of the coordinates have. -/
theorem delbar_bracket_variation
    (hσ : ∀ f h, σ (Z.bracket f h) = Z.bracket (σ f) h + Z.bracket f (σ h))
    (hhol : ∀ a b c, Z.delbar c (Z.bracket (σ (Z.z a)) (Z.z b)) = 0) {φ χ : A}
    (hφ : ∀ a, Z.delbar a φ = 0) (hχ : ∀ a, Z.delbar a χ = 0) (c : ι) :
    Z.delbar c (Z.bracket (σ φ) χ) = 0 := by
  rw [Z.bracket_eq]
  simp only [Z.bracket_z _ hχ, zero_mul, sub_zero, bracket_variation hσ hφ, map_sum,
    Derivation.leibniz, smul_eq_mul, Z.delbar_del, hφ, hχ, hhol, map_zero, mul_zero, add_zero,
    Finset.sum_const_zero]

end Variation

/-- **The curvature has order at most one.**  Two operators that are covariant derivatives along
variations of the complex structure, corrected by the second order operators of these variations,
have a commutator of order at most one on holomorphic functions. -/
theorem commutator_order_le_one [Invertible (2 : 𝕜)] {σ τ : Derivation 𝕜 A A}
    (hστ : ∀ f, σ (τ f) = τ (σ f))
    (hσ : ∀ f h, σ (Z.bracket f h) = Z.bracket (σ f) h + Z.bracket f (σ h))
    (hτ : ∀ f h, τ (Z.bracket f h) = Z.bracket (τ f) h + Z.bracket f (τ h))
    (hσ_hol : ∀ a b c, Z.delbar c (Z.bracket (σ (Z.z a)) (Z.z b)) = 0)
    (hτ_hol : ∀ a b c, Z.delbar c (Z.bracket (τ (Z.z a)) (Z.z b)) = 0)
    {α β : ι → A} (hαβ : ∀ a b, Z.del a (α b + β b) = Z.del b (α a + β a))
    {Dσ Dτ : Module.End 𝕜 A} {μσ μτ : A} {c : 𝕜}
    (hDσ : ∀ F, Dσ F = σ F + μσ * F +
      c • Z.secondOrder α β (fun a b => Z.bracket (σ (Z.z a)) (Z.z b)) F)
    (hDτ : ∀ F, Dτ F = τ F + μτ * F +
      c • Z.secondOrder α β (fun a b => Z.bracket (τ (Z.z a)) (Z.z b)) F)
    {φ χ : A} (hφ : ∀ a, Z.delbar a φ = 0) (hχ : ∀ a, Z.delbar a χ = 0) (F : A) :
    ⁅Dσ, Dτ⁆ (φ * (χ * F)) - φ * ⁅Dσ, Dτ⁆ (χ * F) - χ * (⁅Dσ, Dτ⁆ (φ * F) - φ * ⁅Dσ, Dτ⁆ F) =
      0 := by
  set ψ : ι → A := fun a => (⅟2 : 𝕜) • (α a + β a) with hψ
  have hc : ∀ a b, Z.del a (ψ b) = Z.del b (ψ a) := fun a b => by
    simp only [hψ, Derivation.map_smul, hαβ a b]
  have key : ∀ {ρ : Derivation 𝕜 A A} {D : Module.End 𝕜 A} {μ : A},
      (∀ f h, ρ (Z.bracket f h) = Z.bracket (ρ f) h + Z.bracket f (ρ h)) →
      (∀ F, D F = ρ F + μ * F +
        c • Z.secondOrder α β (fun a b => Z.bracket (ρ (Z.z a)) (Z.z b)) F) →
      ∀ f ∈ Z.toPolarisedBracket.hol, ⁅D, Algebra.lmul 𝕜 A f⁆ = Algebra.lmul 𝕜 A (ρ f) -
        (-(2 * c)) • Z.halfLie ψ ⅟2 (Z.toPolarisedBracket.ham (ρ f)) := by
    intro ρ D μ hρ hD f hf
    ext G
    have e : Z.toPolarisedBracket.ham (ρ f) =
        Z.field fun a => ∑ b, Z.bracket (ρ (Z.z a)) (Z.z b) * Z.del b f :=
      congrArg Z.field (funext fun a => bracket_variation hρ hf a)
    rw [e]
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', hD, LinearMap.smul_apply]
    rw [Z.secondOrder_mul α β fun a b => bracket_variation_symm hρ a b, Derivation.leibniz,
      smul_add, smul_smul, neg_smul, mul_comm c 2, ← hψ]
    simp only [smul_eq_mul, mul_add, mul_smul_comm]
    ring
  have h := congrArg (fun T : Module.End 𝕜 A => T F)
    (Z.toPolarisedBracket.lie_lie_lie_eq_zero (R := Module.End 𝕜 A) (Algebra.lmul 𝕜 A)
    (Z.halfLie ψ ⅟2) (fun X _ f => Z.lie_halfLie_lmul ψ _ X f)
    (by rintro _ ⟨c, rfl⟩ _ ⟨e, rfl⟩; exact Z.lie_halfLie hc _ c e)
    (σ := (σ : A →ₗ[𝕜] A)) (τ := (τ : A →ₗ[𝕜] A)) hστ hσ hτ
    (fun f hf h hh c => delbar_bracket_variation hσ hσ_hol hf hh c)
    (fun f hf h hh c => delbar_bracket_variation hτ hτ_hol hf hh c)
    (key hσ hDσ) (key hτ hDτ) hφ hχ)
  generalize ⁅Dσ, Dτ⁆ = R at h ⊢
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', LinearMap.zero_apply] at h
  exact h

end HolomorphicCoordinates

end FurtherTheory.Faithful
