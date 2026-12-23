import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels

/-!
# Layers of strings at a vertex in their order

Finitely many layers of strings at a vertex make one, the later ones outside; matrices of layers
multiply in that order, the first one on the right.

## Main definitions

* `LatticeConjectures.towerObj`, `LatticeConjectures.towerFamily`: the layers as one.
* `LatticeConjectures.towerProduct`: the ordered product.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The strings of finitely many layers on an edge, the last one outside. -/
noncomputable def towerObj : ∀ {m : ℕ}, (Fin m → T.Obj) → T.Obj
  | 0, _ => 𝟙_ T.Obj
  | m + 1, Z => Z (Fin.last m) ⊗ towerObj fun i => Z i.castSucc

/-- Families in finitely many layers as one. -/
noncomputable def towerFamily : ∀ {m : ℕ} {Zr Z₁ Z₂ : Fin m → T.Obj},
    (∀ i, SplitFamily (Zr i) (Z₁ i) (Z₂ i)) →
      SplitFamily (towerObj Zr) (towerObj Z₁) (towerObj Z₂)
  | 0, _, _, _, _ => unitFamily
  | m + 1, _, _, _, F => (F (Fin.last m)).comp (towerFamily fun i => F i.castSucc)

/-- The product of the matrices of layers, the first one on the right. -/
noncomputable def towerProduct {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (A : Fin m → Matrix S S ℂ) : Matrix S S ℂ :=
  (List.ofFn A).reverse.prod

/-- The product of layers, the last one split off. -/
theorem towerProduct_succ {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (A : Fin (m + 1) → Matrix S S ℂ) :
    towerProduct A = A (Fin.last m) * towerProduct fun i => A i.castSucc := by
  rw [towerProduct, towerProduct, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons]

end LatticeConjectures
