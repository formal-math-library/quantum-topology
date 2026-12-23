import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Canon.Lemmas.KazhdanWenzl.PowerWhisker
import Canon.Lemmas.KazhdanWenzl.RetractSteps

/-!
# Isomorphic categories of tensor powers from matching endomorphism algebras

Let `X` and `X'` be objects of two linear monoidal categories over a field, with endomorphisms
`e` of `X ⊗ X` and `e'` of `X' ⊗ X'`, and let the unit objects be retracts of the `n`-th tensor
powers, through `ν`, `ν'` and `μ`, `μ'` (`n ≥ 1`), with no nonzero morphisms between tensor
powers whose exponents are not congruent modulo `n`. A matching of the endomorphism algebras of
the tensor powers (`KazhdanWenzl.EndMatch`) that sends the idempotent `ν' ≫ ν` to `μ' ≫ μ` and
the endomorphism `(X ⊗ ν') ≫ (ν ⊗ X)` of the `(n + 1)`-st power to its counterpart extends to an
isomorphism of the full subcategories on the tensor powers that respects tensoring with the
generating objects on either side (`KazhdanWenzl.PowerIso`).

* `KazhdanWenzl.EndHom.exists_powerHom`, `KazhdanWenzl.EndMatch.exists_powerIso`: the extension
  of a homomorphism, respectively of a matching.
* `KazhdanWenzl.EndMatch.exists_powerIso_of_smul`: the same, with the last hypothesis in the
  form: the morphisms `X ⊗ ν` and `ν ⊗ X` differ by corresponding endomorphisms, up to one
  nonzero scalar.
* `KazhdanWenzl.exists_powerIso_of_hecke`: the same for two families of surjections from the
  Hecke algebras with equal kernels, the idempotents `ν' ≫ ν`, `μ' ≫ μ` and the endomorphisms
  being the images of the same elements of the Hecke algebras.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {X : C} {e : X ⊗ X ⟶ X ⊗ X} {X' : C'} {e' : X' ⊗ X' ⟶ X' ⊗ X'}
  {n : ℕ} {ν : 𝟙_ C ⟶ lpow X n} {ν' : lpow X n ⟶ 𝟙_ C} {μ : 𝟙_ C' ⟶ lpow X' n}
  {μ' : lpow X' n ⟶ 𝟙_ C'}

/-- **Extension of homomorphisms of endomorphism algebras.** A homomorphism `Ψ` of the endomorphism
algebras of the tensor powers of `X` to those of `X'` extends to a functor between the categories
of tensor powers respecting tensoring with `X` and `X'` on either side, when: the unit objects are
retracts of the `n`-th powers through `ν`, `ν'` and `μ`, `μ'`, with `n ≥ 1`; tensor powers of `X`
with exponents not congruent modulo `n` have no nonzero morphisms between them; `Ψ` sends
`ν' ≫ ν` to `μ' ≫ μ`; and `Ψ` sends the endomorphism `(X ⊗ ν') ≫ (ν ⊗ X)` of `lpow X (n + 1)`
to `(X' ⊗ μ') ≫ (μ ⊗ X')`. The extension sends `ν ⊗ 𝟙` and `ν' ⊗ 𝟙` to `μ ⊗ 𝟙` and `μ' ⊗ 𝟙`, and
consists of bijections when `Ψ` does and powers of `X'` have the same vanishing. -/
theorem EndHom.exists_powerHom (Ψ : EndHom k e e') (hn : 0 < n)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hz : Ψ.hom n (ν' ≫ ν) = μ' ≫ μ)
    (h₁ : Ψ.hom (n + 1) (shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X) =
      shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X') :
    ∃ Φ : PowerHom k X X', (∀ m (a : lpow X m ⟶ lpow X m), Φ.hom m m a = Ψ.hom m a) ∧
      (∀ m, Φ.hom m (n + m) (insL ν m) = insL μ m) ∧
      (∀ m, Φ.hom (n + m) m (delL ν' m) = delL μ' m) ∧
      ((∀ m, Function.Bijective (Ψ.hom m)) →
        (∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0) →
        ∀ m m', Function.Bijective (Φ.hom m m')) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_linearMap_of_steps (k := k) (Q := lpow X)
    (Q' := lpow X') hn (insL ν) (delL ν') (insL_comp_delL ν ν' hν) (insL μ) (delL μ')
    (insL_comp_delL μ μ' hμ) hzero Ψ.hom fun a x => by
      rw [delL_comp_insL, delL_comp_insL]
      exact (Ψ.map_juxt (ν' ≫ ν) x).trans (by rw [hz])
  let G : FamilyHom k (lpow X) (lpow X') :=
    { hom := φ
      map_id := fun m => (h1 m (𝟙 (lpow X m))).trans (Ψ.map_id m)
      map_comp := fun f g => h2 f g }
  have hG : ∀ m (a : lpow X m ⟶ lpow X m), G.hom m m a = Ψ.hom m a := h1
  refine ⟨PowerHom.ofFamilyHom G hν hμ (fun {m m'} f h => hzero m m' h f) h3 h4
    (fun {m} a => ?_) (fun {m} a => ?_) ?_ ?_, hG, h3, h4, h5⟩
  · rw [hG, hG, Ψ.map_whiskerRight]
  · rw [hG, hG, Ψ.map_shiftL]
  · rw [hG, h₁]
  · rw [hG, Ψ.map_whiskerRight_comp_shiftL hν hμ hz h₁]

/-- **Extension of a matching of endomorphism algebras.** A matching `Ψ` of the endomorphism
algebras of the tensor powers of `X` and `X'` extends to an isomorphism of the categories of
tensor powers respecting tensoring with `X` and `X'` on either side, when: the unit objects are
retracts of the `n`-th powers through `ν`, `ν'` and `μ`, `μ'`, with `n ≥ 1`; tensor powers with
exponents not congruent modulo `n` have no nonzero morphisms between them; `Ψ` sends `ν' ≫ ν`
to `μ' ≫ μ`; and `Ψ` sends the endomorphism `(X ⊗ ν') ≫ (ν ⊗ X)` of `lpow X (n + 1)` to
`(X' ⊗ μ') ≫ (μ ⊗ X')`. The extension sends `ν ⊗ 𝟙` and `ν' ⊗ 𝟙` to `μ ⊗ 𝟙` and `μ' ⊗ 𝟙`. -/
theorem EndMatch.exists_powerIso (Ψ : EndMatch k e e') (hn : 0 < n)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (hz : Ψ.equiv n (ν' ≫ ν) = μ' ≫ μ)
    (h₁ : Ψ.equiv (n + 1) (shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X) =
      shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X') :
    ∃ Φ : PowerIso k X X', (∀ m (a : lpow X m ⟶ lpow X m), Φ.hom m m a = Ψ.equiv m a) ∧
      (∀ m, Φ.hom m (n + m) (insL ν m) = insL μ m) ∧
      ∀ m, Φ.hom (n + m) m (delL ν' m) = delL μ' m := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := Ψ.toEndHom.exists_powerHom hn hν hμ hzero hz h₁
  exact ⟨⟨Φ, h4 (fun m => (Ψ.equiv m).bijective) hzero'⟩, h1, h2, h3⟩

/-- **Extension of a matching, scalar form.** The extension of
`KazhdanWenzl.EndMatch.exists_powerIso` exists when, instead of its last hypothesis, the two
morphisms `X ⊗ ν` and `ν ⊗ X` from `X` to `lpow X (n + 1)` differ by an endomorphism `β` up to
a nonzero scalar `θ`, `(X ⊗ ν) ≫ β = θ (ν ⊗ X)`, and the same holds on the other side with
the endomorphism matched to `β` and the same scalar. -/
theorem EndMatch.exists_powerIso_of_smul (Ψ : EndMatch k e e') (hn : 0 < n)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (hz : Ψ.equiv n (ν' ≫ ν) = μ' ≫ μ) {θ : k} (hθ : θ ≠ 0)
    {β : lpow X (n + 1) ⟶ lpow X (n + 1)}
    (hβ : shiftL (b := 0) (b' := n) ν ≫ β = θ • ν ▷ X)
    (hβ' : shiftL (b := 0) (b' := n) μ ≫ Ψ.equiv (n + 1) β = θ • μ ▷ X') :
    ∃ Φ : PowerIso k X X', (∀ m (a : lpow X m ⟶ lpow X m), Φ.hom m m a = Ψ.equiv m a) ∧
      (∀ m, Φ.hom m (n + m) (insL ν m) = insL μ m) ∧
      ∀ m, Φ.hom (n + m) m (delL ν' m) = delL μ' m :=
  Ψ.exists_powerIso hn hν hμ hzero hzero' hz
    (Ψ.toEndHom.map_shiftL_comp_whiskerRight hz hθ hβ hβ')

/-- **Isomorphic categories of tensor powers from Hecke algebras.** Let `φ m` and `φ' m` be
surjective homomorphisms from the Hecke algebras `H_m(q)`, `1 + q ≠ 0`, onto the endomorphism
algebras of the tensor powers of `X` and of `X'`, with the same kernels, sending the generator
`T i` to `q - (1 + q) e` and `q - (1 + q) e'` with `e`, `e'` on the factors `i + 1`, `i + 2`.
Let the unit objects be retracts of the `n`-th powers (`n ≥ 1`) through `ν`, `ν'` and `μ`, `μ'`,
with `ν' ≫ ν` and `μ' ≫ μ` the images of one element `z` of `H_n(q)`, and let tensor powers with
exponents not congruent modulo `n` have no nonzero morphisms between them. If for one element
`b` of `H_(n+1)(q)` and one nonzero scalar `θ` both `(X ⊗ ν) ≫ φ b = θ (ν ⊗ X)` and
`(X' ⊗ μ) ≫ φ' b = θ (μ ⊗ X')` hold, then the full subcategories on the tensor powers of `X`
and of `X'` are isomorphic, compatibly with tensoring with `X` and `X'` on either side, by an
isomorphism that carries `φ m` to `φ' m`. -/
theorem exists_powerIso_of_hecke {q : k} (hq : 1 + q ≠ 0) (hn : 0 < n)
    (φ : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (lpow X m))
    (φ' : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (lpow X' m))
    (hφ : ∀ m, Function.Surjective (φ m)) (hφ' : ∀ m, Function.Surjective (φ' m))
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i)
    (hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X' m) - (1 + q) • ePlace e' m i)
    (hker : ∀ m x, φ m x = 0 ↔ φ' m x = 0)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (z : HeckeAlgebraB k (q - 1) q n) (hz : ν' ≫ ν = φ n z) (hz' : μ' ≫ μ = φ' n z)
    (b : HeckeAlgebraB k (q - 1) q (n + 1)) {θ : k} (hθ : θ ≠ 0)
    (hb : shiftL (b := 0) (b' := n) ν ≫ φ (n + 1) b = θ • ν ▷ X)
    (hb' : shiftL (b := 0) (b' := n) μ ≫ φ' (n + 1) b = θ • μ ▷ X') :
    ∃ Φ : PowerIso k X X', (∀ m x, Φ.hom m m (φ m x) = φ' m x) ∧
      (∀ m, Φ.hom m (n + m) (insL ν m) = insL μ m) ∧
      ∀ m, Φ.hom (n + m) m (delL ν' m) = delL μ' m := by
  obtain ⟨Ψ, hΨ⟩ := EndMatch.exists_of_hecke hq e e' φ φ' hφ hφ' hT hT' hker
  obtain ⟨Φ, h1, h2, h3⟩ := Ψ.exists_powerIso_of_smul hn hν hμ hzero hzero'
    (by rw [hz, hΨ, hz']) hθ hb (by rw [hΨ]; exact hb')
  exact ⟨Φ, fun m x => (h1 m (φ m x)).trans (hΨ m x), h2, h3⟩

end KazhdanWenzl
