/-
The descendant invariants of a toric Calabi-Yau threefold are determined by their values.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.ToricInvariant

/-!
# The descendant invariants as elements of `ℚ(s₁, s₂)`

An embedding of `ℚ(s₁, s₂)` in the complex numbers gives values to the two parameters of the torus,
which are linearly independent over `ℚ`, and it takes every element to its value there.  So the
descendant invariants of a toric Calabi–Yau threefold are the elements that have the values of the
virtual localisation formula.

## Main results

* `GromovWitten.ToricMaps.eq_descendantInvariant_iff`: **the invariants by their values.**
* `GromovWitten.ToricMaps.eq_descendantInvariant_iff_map`: the invariants by the embeddings.
* `GromovWitten.ToricMaps.eq_gwInvariant_iff`: the primary invariants.
-/

open FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.ToricMaps

/-- An embedding of `ℚ(s₁, s₂)` in `ℂ` takes an element to its value at the values of the two
parameters. -/
theorem hasValue_embedding (f : EquivariantField →+* ℂ) (x : EquivariantField) :
    HasValue (f ∘ equivariantParameter) x (f x) := by
  obtain ⟨p, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) x
  have key (p : MvPolynomial (Fin 2) ℚ) : MvPolynomial.aeval (f ∘ equivariantParameter) p =
      f (algebraMap _ EquivariantField p) := by
    have h1 : (MvPolynomial.aeval (R := ℚ) (f ∘ equivariantParameter)).toRingHom =
        f.comp (algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun i => by simp [equivariantParameter]
    exact RingHom.congr_fun h1 p
  have h0 : f (algebraMap _ EquivariantField h) ≠ 0 := (map_ne_zero f).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh)
  refine ⟨p, h, by rwa [key], div_mul_cancel₀ _ ((map_ne_zero f).1 h0), ?_⟩
  rw [key, key, map_div₀]
  exact div_mul_cancel₀ _ h0

/-- The values of the two parameters at an embedding are linearly independent over `ℚ`. -/
theorem linearIndependent_embedding (f : EquivariantField →+* ℂ) :
    LinearIndependent ℚ (f ∘ equivariantParameter) :=
  (MvPolynomial.linearIndependent_X (Fin 2) ℚ).map_injOn
    ((f.comp (algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField)).toAddMonoidHom.toRatLinearMap)
    (f.injective.comp (IsFractionRing.injective _ _)).injOn

variable (X : ToricTriangulation)

/-- The values of the two parameters at an embedding are generic. -/
theorem isGeneric_embedding (f : EquivariantField →+* ℂ) :
    X.IsGeneric ![f (equivariantParameter 0), f (equivariantParameter 1), 0] := by
  simpa only [Function.comp_apply] using
    X.isGeneric_of_linearIndependent (linearIndependent_embedding f)

variable (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
  (δ : Fin n → Fin X.numTriangles → EquivariantField) {x : EquivariantField}

/-- **The equivariant descendant invariant is the equivariant integral over the fixed stable maps**:
`⟨τ_(a₁)(δ₁) ⋯ τ_(aₙ)(δₙ)⟩_(g,β)` is the element of `ℚ(s₁, s₂)` that every embedding `f` of this
field in `ℂ` takes to the integral of `∏ ψ_k^(a_k) ev_k^* f(δ_k)` over the virtual class of the
space of the stable maps of genus `g` and class `β` that the torus fixes, over the Euler class of
the virtual normal bundle of this space, for the parameters `f(s₁)` and `f(s₂)`. -/
theorem eq_descendantInvariant_iff_map : x = X.descendantInvariant g β a δ ↔
    ∀ f : EquivariantField →+* ℂ, f x =
      FixedSpace.integral (FixedSpace.virtualClass g n β (isGeneric_embedding X f) *
        Ring.inverse (FixedSpace.normalClass g n β (isGeneric_embedding X f)) *
          (List.ofFn fun k => FixedSpace.psi X g β
            ![f (equivariantParameter 0), f (equivariantParameter 1), 0] k ^ a k *
              FixedSpace.ev g β k (f ∘ δ k)).prod) := by
  have key (f : EquivariantField →+* ℂ) := (hasValue_embedding f _).unique
    (hasValue_descendantInvariant X g β (linearIndependent_embedding f) a
      fun k σ => hasValue_embedding f (δ k σ))
  simp only [Function.comp_apply] at key
  refine ⟨fun h f => h ▸ key f, fun h => ?_⟩
  let f := Classical.arbitrary (EquivariantField →+* ℂ)
  exact f.injective ((h f).trans (key f).symm)

/-- **The equivariant descendant invariant is determined by its values**: it is the element of
`ℚ(s₁, s₂)` whose value at all parameters `s` that are linearly independent over `ℚ`, and at which
the insertions `δ` have values `γ`, is the integral of `∏ ψ_k^(a_k) ev_k^* γ_k` over the virtual
class of the space of the fixed stable maps, over the Euler class of its virtual normal bundle. -/
theorem eq_descendantInvariant_iff : x = X.descendantInvariant g β a δ ↔
    ∀ (s : Fin 2 → ℂ) (hs : LinearIndependent ℚ s) (γ : Fin n → Fin X.numTriangles → ℂ),
      (∀ k σ, HasValue s (δ k σ) (γ k σ)) → HasValue s x
        (FixedSpace.integral (FixedSpace.virtualClass g n β (X.isGeneric_of_linearIndependent hs) *
          Ring.inverse (FixedSpace.normalClass g n β (X.isGeneric_of_linearIndependent hs)) *
            (List.ofFn fun k => FixedSpace.psi X g β ![s 0, s 1, 0] k ^ a k *
              FixedSpace.ev g β k (γ k)).prod)) := by
  refine ⟨?_, fun h => (eq_descendantInvariant_iff_map X g β a δ).2 fun f =>
    (hasValue_embedding f x).unique (h _ (linearIndependent_embedding f) _
      fun k σ => hasValue_embedding f (δ k σ))⟩
  rintro rfl s hs γ hγ
  exact hasValue_descendantInvariant X g β hs a hγ

/-- **The primary equivariant invariant is determined by its values**: they are the integrals of
`∏ ev_k^* γ_k` over the virtual class of the space of the fixed stable maps, over the Euler class of
its virtual normal bundle.  Without marked points this is the invariant `N_(g,β)`. -/
theorem eq_gwInvariant_iff : x = X.gwInvariant g β n δ ↔
    ∀ (s : Fin 2 → ℂ) (hs : LinearIndependent ℚ s) (γ : Fin n → Fin X.numTriangles → ℂ),
      (∀ k σ, HasValue s (δ k σ) (γ k σ)) → HasValue s x
        (FixedSpace.integral (FixedSpace.virtualClass g n β (X.isGeneric_of_linearIndependent hs) *
          Ring.inverse (FixedSpace.normalClass g n β (X.isGeneric_of_linearIndependent hs)) *
            (List.ofFn fun k => FixedSpace.ev g β k (γ k)).prod)) := by
  simpa [ToricTriangulation.gwInvariant] using
    eq_descendantInvariant_iff X g β (fun _ => 0) δ (x := x)

end GromovWitten.ToricMaps

end
