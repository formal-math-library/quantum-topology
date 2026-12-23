import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The relative determinant of two lattices

Let `A` be an algebra over `R` with an ideal `J`, and let two `A`-modules come with the pairs on
which they agree, as two lattices in one module do.  A stage is a set of agreeing pairs with both
quotients killed by a power of `J` and finite projective of one rank `n`; an element of the relative
determinant gives at each stage a map between the top exterior powers of the quotients, these maps
corresponding when the stage shrinks.  Stages exist only for lattices of one index, such as the
adjoint lattices of two bundles of a reductive group identified on the punctured disc.
All comparisons are stated for elements of the exterior powers of the lattices themselves.

## Main definitions

* `LanglandsStatement.rankedDetLine R J Γ`: the relative determinant.
* `LanglandsStatement.RankedDet.IsPushedBy`, `IsExtensionOf`, `IsComposite`: its functoriality in
  the lattices, its extension by the identity and its composition.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra

namespace LanglandsStatement

namespace RankedDet

variable {R : Type u} [CommRing R]

/-- Wedging with given vectors on the right. -/
def wedgeRight {M : Type u} [AddCommGroup M] [Module R M] (n : ℕ) {m : ℕ} (w : Fin m → M) :
    ⋀[R]^n M →ₗ[R] ⋀[R]^(n + m) M where
  toFun x := ⟨(x : ExteriorAlgebra R M) * exteriorPower.ιMulti R m w, by
    rw [show ⋀[R]^(n + m) M = ⋀[R]^n M * ⋀[R]^m M from pow_add _ n m]
    exact Submodule.mul_mem_mul x.2 (exteriorPower.ιMulti R m w).2⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' c x := Subtype.ext (smul_mul_assoc c _ _)

/-- The map of exterior powers of a semilinear map. -/
def semilinearMap {R' : Type u} [CommRing R'] (σ : R →+* R') {M M' : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R' M'] (n : ℕ) (f : M →ₛₗ[σ] M') :
    ⋀[R]^n M →ₛₗ[σ] ⋀[R']^n M' :=
  letI : Module R (⋀[R']^n M') := Module.compHom _ σ
  let g : M [⋀^Fin n]→ₗ[R] ⋀[R']^n M' :=
    { toFun := fun v => exteriorPower.ιMulti R' n (f ∘ v)
      map_update_add' := fun v i x y => by
        simp only [Function.comp_update, map_add]
        exact (exteriorPower.ιMulti R' n).map_update_add _ i _ _
      map_update_smul' := fun v i c x => by
        simp only [Function.comp_update, map_smulₛₗ]
        exact (exteriorPower.ιMulti R' n).map_update_smul _ i (σ c) _
      map_eq_zero_of_eq' := fun v i j h hij =>
        (exteriorPower.ιMulti R' n).map_eq_zero_of_eq _ (congrArg f h) hij }
  { toFun := exteriorPower.alternatingMapLinearEquiv g
    map_add' := map_add _
    map_smul' := fun c x => (exteriorPower.alternatingMapLinearEquiv g).map_smul c x }

variable {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁]

variable (R)

/-- A stage: agreeing pairs whose two quotients are finite projective of rank `n` and killed by a
power of the ideal `J`, as those by open sublattices are. -/
def IsStage (J : Ideal A) (Γ K : Submodule A (N₀ × N₁)) (n : ℕ) : Prop :=
  K ≤ Γ ∧
    (Module.Finite R (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) ∧
      Module.Projective R (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) ∧
        ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) p = n) ∧
    (Module.Finite R (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)) ∧
      Module.Projective R (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)) ∧
        ∀ p, Module.rankAtStalk (R := R) (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)) p = n) ∧
      ∃ N : ℕ, (J ^ N • ⊤ : Submodule A N₀) ≤ K.map (LinearMap.fst A N₀ N₁) ∧
        (J ^ N • ⊤ : Submodule A N₁) ≤ K.map (LinearMap.snd A N₀ N₁)

/-- The stages. -/
abbrev Stage (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) : Type u :=
  {p : Submodule A (N₀ × N₁) × ℕ // IsStage R J Γ p.1 p.2}

/-- A map of top exterior powers at every stage. -/
abbrev Family (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) : Type u :=
  ∀ s : Stage R J Γ,
    ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))

variable {R} {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

/-- Families are added at every stage. Its name keeps the types of what follows small. -/
abbrev Family.addCommMonoid : AddCommMonoid (Family R J Γ) :=
  inferInstance

/-- Families are multiplied by scalars at every stage. -/
abbrev Family.module : Module R (Family R J Γ) :=
  inferInstance

/-- At the stage `s` the family carries the image of `x` to the image of `y`. -/
def Relates (ω : Family R J Γ) (s : Stage R J Γ) (x : ⋀[R]^s.1.2 N₀) (y : ⋀[R]^s.1.2 N₁) : Prop :=
  ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x) =
    exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R) y

/-- At a smaller stage the family is the one at the larger wedged with the agreeing pairs between
them. -/
def IsCompatible (ω : Family R J Γ) : Prop :=
  ∀ (s : Stage R J Γ) (m : ℕ) (K' : Submodule A (N₀ × N₁)) (h : IsStage R J Γ K' (s.1.2 + m)),
    K' ≤ s.1.1 → ∀ w : Fin m → N₀ × N₁, (∀ i, w i ∈ s.1.1) → ∀ x : ⋀[R]^s.1.2 N₀,
      ∃ y : ⋀[R]^s.1.2 N₁, Relates ω s x y ∧
        Relates ω ⟨(K', s.1.2 + m), h⟩ (wedgeRight _ (fun i => (w i).1) x)
          (wedgeRight _ (fun i => (w i).2) y)

end RankedDet

open RankedDet

attribute [local instance] Family.addCommMonoid Family.module

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]

/-- **The relative determinant** of two lattices over `R` of one index, with their agreeing pairs
`Γ`: the line `Hom(det(Λ₁/K), det(Λ₂/K)) = det(Λ₂/K) ⊗ det(Λ₁/K)⁻¹` of a lattice `K` contained in
both, made independent of `K` by taking the compatible families over all of them.  The adjoint
lattices of two bundles of a reductive group have one index. -/
def rankedDetLine (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) :
    Submodule R (Family R J Γ) where
  carrier := {ω | IsCompatible ω}
  zero_mem' s m K' h _ w _ x := ⟨0, by simp [Relates], by simp [Relates]⟩
  add_mem' {ω ω'} hω hω' s m K' h hK w hw x := by
    obtain ⟨y, hy, hy'⟩ := hω s m K' h hK w hw x
    obtain ⟨z, hz, hz'⟩ := hω' s m K' h hK w hw x
    refine ⟨y + z, ?_, ?_⟩ <;> simp only [Relates, Pi.add_apply, LinearMap.add_apply, map_add] at *
    · rw [hy, hz]
    · rw [hy', hz']
  smul_mem' c ω hω s m K' h hK w hw x := by
    obtain ⟨y, hy, hy'⟩ := hω s m K' h hK w hw x
    refine ⟨c • y, ?_, ?_⟩ <;> simp only [Relates, Pi.smul_apply,
      LinearMap.smul_apply, map_smul] at *
    · rw [hy]
    · rw [hy']

namespace RankedDet

variable {R} {R' : Type u} [CommRing R'] {A' : Type u} [CommRing A'] [Algebra R' A']
  {N₀' N₁' : Type u} [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁']
  {J : Ideal A} {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}

/-- The element `ω'` of the relative determinant of the target lattices is the image of `ω` under
semilinear maps of the lattices, as the canonical isomorphisms of the lines for a change of algebra
and for an isomorphism of lattices send it: every stage has a stage of the same rank that receives
it at which `ω'` relates the images of what `ω` relates. -/
def IsPushedBy {σ : R →+* R'} (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁') (ω : Family R J Γ)
    (ω' : Family R' J' Γ') : Prop :=
  ∀ s : Stage R J Γ, ∃ (K' : Submodule A' (N₀' × N₁')) (h : IsStage R' J' Γ' K' s.1.2),
    (∀ p ∈ s.1.1, (f₀ p.1, f₁ p.2) ∈ K') ∧ ∀ x y, Relates ω s x y →
      Relates ω' ⟨(K', s.1.2), h⟩ (semilinearMap σ _ f₀ x) (semilinearMap σ _ f₁ y)

/-- The map of exterior powers on products of vectors. -/
theorem semilinearMap_ιMulti {σ : R →+* R'} {M M' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] {n : ℕ} (f : M →ₛₗ[σ] M') (v : Fin n → M) :
    semilinearMap σ n f (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti R' n (f ∘ v) := by
  let _ : Module R (⋀[R']^n M') := Module.compHom _ σ
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The map of exterior powers of a composite is the composite. -/
theorem semilinearMap_comp {R'' : Type u} [CommRing R''] {σ : R →+* R'} {τ : R' →+* R''}
    {ν : R →+* R''} (hν : ∀ r, ν r = τ (σ r)) {M M' M'' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] [AddCommGroup M''] [Module R'' M''] {n : ℕ}
    {f : M →ₛₗ[σ] M'} {g : M' →ₛₗ[τ] M''} {h : M →ₛₗ[ν] M''} (hh : ∀ v, h v = g (f v))
    (x : ⋀[R]^n M) :
    semilinearMap τ n g (semilinearMap σ n f x) = semilinearMap ν n h x := by
  induction (exteriorPower.ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti, semilinearMap_ιMulti, semilinearMap_ιMulti]
    exact congrArg _ (funext fun i => (hh (v i)).symm)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx, hν]

/-- The map of exterior powers of a map that changes nothing. -/
theorem semilinearMap_of_id {σ : R →+* R} {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
    {f : M →ₛₗ[σ] M} (hσ : ∀ r, σ r = r) (hf : ∀ v, f v = v) (x : ⋀[R]^n M) :
      semilinearMap σ n f x = x := by
  induction (exteriorPower.ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti]
    exact congrArg _ (funext fun i => hf (v i))
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx =>
    rw [map_smulₛₗ, hx, hσ]

/-- Pushing twice is pushing by the composite. -/
theorem IsPushedBy.comp {R'' : Type u} [CommRing R''] {A'' : Type u} [CommRing A'']
    [Algebra R'' A'']
    {N₀'' N₁'' : Type u} [AddCommGroup N₀''] [Module A'' N₀''] [Module R'' N₀'']
    [IsScalarTower R'' A'' N₀''] [AddCommGroup N₁''] [Module A'' N₁''] [Module R'' N₁'']
    [IsScalarTower R'' A'' N₁''] {J'' : Ideal A''} {Γ'' : Submodule A'' (N₀'' × N₁'')}
    {σ : R →+* R'} {τ : R' →+* R''} {ν : R →+* R''} (hν : ∀ r, ν r = τ (σ r))
    {f₀ : N₀ →ₛₗ[σ] N₀'} {f₁ : N₁ →ₛₗ[σ] N₁'} {g₀ : N₀' →ₛₗ[τ] N₀''} {g₁ : N₁' →ₛₗ[τ] N₁''}
    {h₀ : N₀ →ₛₗ[ν] N₀''} {h₁ : N₁ →ₛₗ[ν] N₁''} (e₀ : ∀ v, h₀ v = g₀ (f₀ v))
    (e₁ : ∀ v, h₁ v = g₁ (f₁ v)) {ω : Family R J Γ} {ω' : Family R' J' Γ'}
      {ω'' : Family R'' J'' Γ''}
    (hf : IsPushedBy f₀ f₁ ω ω') (hg : IsPushedBy g₀ g₁ ω' ω'') : IsPushedBy h₀ h₁ ω ω'' := by
  intro s
  obtain ⟨K', hK', hmaps, hrel⟩ := hf s
  obtain ⟨K'', hK'', hmaps', hrel'⟩ := hg ⟨(K', s.1.2), hK'⟩
  refine ⟨K'', hK'', fun p hp => ?_, fun x y hxy => ?_⟩
  · rw [e₀, e₁]
    exact hmaps' _ (hmaps p hp)
  · rw [← semilinearMap_comp hν e₀, ← semilinearMap_comp hν e₁]
    exact hrel' _ _ (hrel x y hxy)

/-- Maps that change nothing push each element to itself. -/
theorem IsPushedBy.refl {σ : R →+* R} (hσ : ∀ r, σ r = r) {f₀ : N₀ →ₛₗ[σ] N₀}
    {f₁ : N₁ →ₛₗ[σ] N₁} (h₀ : ∀ v, f₀ v = v) (h₁ : ∀ v, f₁ v = v) (ω : Family R J Γ) :
    IsPushedBy f₀ f₁ ω ω := fun s =>
  ⟨s.1.1, s.2, fun p hp => by rw [h₀, h₁]; exact hp, fun x y hxy => by
    rw [semilinearMap_of_id hσ h₀, semilinearMap_of_id hσ h₁]; exact hxy⟩

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u} [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  {JB : Ideal B}

/-- The element `ω` of the relative determinant of two lattices on a larger disc extends `ω'` on
a smaller one by the identity on the rest, as `det(M ⊕ M') = det M ⊗ det M'` gives it when the
second summand is common to both lattices: what `ω'` relates after restriction, `ω` relates after
wedging with agreeing pairs that restrict into the stage. -/
def IsExtensionOf {ΓB : Submodule B (P₀ × P₁)} (π₀ : P₀ →ₗ[R] N₀) (π₁ : P₁ →ₗ[R] N₁)
    (ω : Family R JB ΓB) (ω' : Family R J Γ) : Prop :=
  ∀ (s' : Stage R J Γ) (m : ℕ) (K : Submodule B (P₀ × P₁)) (h : IsStage R JB ΓB K (s'.1.2 + m)),
    (∀ p ∈ K, (π₀ p.1, π₁ p.2) ∈ s'.1.1) →
      ∀ w : Fin m → P₀ × P₁, (∀ i, w i ∈ ΓB ∧ (π₀ (w i).1, π₁ (w i).2) ∈ s'.1.1) →
        ∀ x y, Relates ω' s' (exteriorPower.map _ π₀ x) (exteriorPower.map _ π₁ y) →
          Relates ω ⟨(K, s'.1.2 + m), h⟩ (wedgeRight _ (fun i => (w i).1) x)
            (wedgeRight _ (fun i => (w i).2) y)

/-- The element `ω₀₂` is the composite of `ω₀₁` and `ω₁₂`, their image by the canonical isomorphism
`det(Λ₀|Λ₁) ⊗ det(Λ₁|Λ₂) ≅ det(Λ₀|Λ₂)` of three lattices: at stages with the same sublattices it
relates what their composite relates. -/
def IsComposite {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
    {Γ₀₂ : Submodule B (P₀ × P₂)} (ω₀₁ : Family R JB Γ₀₁) (ω₁₂ : Family R JB Γ₁₂)
    (ω₀₂ : Family R JB Γ₀₂) : Prop :=
  ∀ (n : ℕ) (K₀₁ : Submodule B (P₀ × P₁)) (K₁₂ : Submodule B (P₁ × P₂))
    (K₀₂ : Submodule B (P₀ × P₂)) (h₀₁ : IsStage R JB Γ₀₁ K₀₁ n) (h₁₂ : IsStage R JB Γ₁₂ K₁₂ n)
    (h₀₂ : IsStage R JB Γ₀₂ K₀₂ n),
    K₀₁.map (LinearMap.fst B P₀ P₁) = K₀₂.map (LinearMap.fst B P₀ P₂) →
    K₀₁.map (LinearMap.snd B P₀ P₁) = K₁₂.map (LinearMap.fst B P₁ P₂) →
    K₁₂.map (LinearMap.snd B P₁ P₂) = K₀₂.map (LinearMap.snd B P₀ P₂) →
      ∀ x y z, Relates ω₀₁ ⟨(K₀₁, n), h₀₁⟩ x y → Relates ω₁₂ ⟨(K₁₂, n), h₁₂⟩ y z →
        Relates ω₀₂ ⟨(K₀₂, n), h₀₂⟩ x z

end RankedDet

end LanglandsStatement
