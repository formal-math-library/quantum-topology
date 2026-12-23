/-
Matrices of bordisms which are determined up to a sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Homotopic

/-!
# Numbers of bordisms up to a sign

The matrix of a bordism is determined up to homotopy and a factor.  For the numbers of solutions
themselves this factor is a sign, and the numbers on a composite with one neck are the product of
those on its parts, up to signs.

## Main definition

* `FurtherProofs.InstantonKnot.SignedNumbers`: the numbers of solutions and these laws.

## Main result

* `FurtherProofs.InstantonKnot.SignedNumbers.exists_value_eq_mul`: isomorphic bordisms have the
  same values up to a sign.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The matrices of bordisms, and those among them which are numbers of solutions. -/
structure SignedNumbers extends Numbers where
  /-- The function `c` consists of numbers of solutions on a bordism. -/
  IsCount : ∀ {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}, Bordism N N' →
    (ι → ℕ) → (κ → ℕ) → Entries N N' → Prop
  isMatrix : ∀ {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c},
    IsCount X r r' c → IsMatrix X r r' c
  exists_isCount : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    (X : Bordism N N') {r r'}, Injective r → Injective r' → ∃ c, IsCount X r r' c
  /-- The numbers are determined up to homotopy and a sign. -/
  isHomotopic : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X X' : Bordism N N'} {j U},
    X.IsIsomorphism X' j U → ∀ {r r' c c'}, IsCount X r r' c → IsCount X' r r' c' →
    Entries.IsHomotopic r r' c c'
  isCount_reindex : ∀ {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {e : ι' ≃ ι} {e' : κ' ≃ κ} {r r' c},
    IsCount (X.reindex e e') (r ∘ e) (r' ∘ e') c →
      IsCount X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k)
  isHomotopic_of_isCylinder : ∀ {N : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} {r r' c}, X.IsCylinder →
    IsCount X r r' c → Entries.IsHomotopic r r'
      (fun x y => (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ())) c
  /-- The numbers on a composite with one neck are a product up to signs. -/
  exists_isCount_of_isComposite : ∀ {ι₁ ι₂ κ₁ κ₂ η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁]
    [Finite κ₂] [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
    {N₂' : κ₂ → FloerSlice} {K : Unit → FloerSlice} {K' : η' → FloerSlice}
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {left right c c'},
    X.IsComposite L R left right c c' → Nonempty L.Space → Nonempty R.Space →
    ∀ {r r' r₁ r₁' r₂ r₂'}, Injective r → Injective r' → Injective r₁' → Injective r₂ →
    (∀ k j, r₁' (.inl k) < r₁' (.inr j)) → (∀ i j, r₂ (.inl i) < r₂ (.inr j)) →
    ∀ {a b}, IsCount L r₁ r₁' a → IsCount R r₂ r₂' b →
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℤˣ,
      IsCount X r r' fun x y => ((σ (degrees x) (degrees y) : ℤ) : ℂ) *
        ∑ s : ∀ j, (K j).Generator,
          a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
            b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim)

namespace SignedNumbers

variable (D : SignedNumbers) (ρ : ∀ N : FloerSlice, N.Retraction) {ι κ : Type} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X X' : Bordism N N'} {r r'} {c c' : Entries N N'}

/-- Isomorphic bordisms have the same values up to a sign. -/
theorem exists_value_eq_mul {j U} (h : X.IsIsomorphism X' j U) (hc : D.IsCount X r r' c)
    (hc' : D.IsCount X' r r' c') : ∃ a : ℤˣ, ∀ x ξ, c'.value ρ x ξ = (a : ℤ) * c.value ρ x ξ :=
  (D.isHomotopic h hc hc').exists_isNullHomotopic_sub.imp fun _ h => D.value_eq_mul ρ h

end SignedNumbers

end FurtherProofs.InstantonKnot
