/-
Independence of the signs, transposition and cyclic permutation as instances of the relation
`Grid.Diagram.MinusHatEquiv` between marked grid diagrams.
-/
import Canon.Lemmas.Grid.MinusHatEquiv
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.SymmetryHomology

/-!
# Signs and symmetries of the grid preserve the minus and hat homology

The relation `Grid.Diagram.MinusHatEquiv` between marked grid diagrams holds

* between a diagram and itself with two choices of signs
  (`Grid.Diagram.minusHatEquiv_of_isSignFunction`);
* between a diagram and its transpose, the column `c` of the diagram being matched with the
  column `G.O c` of the transpose (`Grid.Diagram.minusHatEquiv_transpose`);
* between a diagram and a cyclic permutation of it, the column `c` of the permuted diagram being
  the column `finCycle b c` of the diagram (`Grid.Diagram.minusHatEquiv_of_finCycle`).

Over a ring in which `2 = 0` the signs play no role; otherwise they are those of sign
assignments and the isomorphisms are those of `Grid.Diagram.exists_minusHomology_addEquiv_of_inv`
and `Grid.Diagram.exists_minusHomology_addEquiv_of_finCycle`.
-/

namespace Grid

namespace Diagram

open Equiv MvPolynomial

variable {n l : ℕ} {k : Type*} [CommRing k]

/-- Over a ring in which `2 = 0` any two choices of signs give the same minus and hat
homology. -/
theorem minusHatEquiv_of_two_eq_zero (h2 : (2 : k) = 0) (G : Diagram n) (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (S₁ S₂ : EmptyRectB n → ℤˣ) : G.MinusHatEquiv k G m m e e S₁ S₂ := by
  have h := MinusHatEquiv.refl (k := k) G m e S₂
  unfold MinusHatEquiv minusHomologyPiece minusHomology gridHomology at h ⊢
  rw [G.minusDifferential_eq_of_two_eq_zero h2 S₁ S₂,
    G.gridBoundary_eq_of_two_eq_zero h2 S₁ S₂ (Finset.univ.image m)]
  exact h

/-- Two sign assignments give the same minus and hat homology. -/
theorem minusHatEquiv_of_signAssignment (G : Diagram n) (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (T₁ T₂ : SignAssignment n) :
    G.MinusHatEquiv k G m m e e T₁.sign T₂.sign := by
  obtain ⟨ε, hε⟩ := G.exists_minusHomology_linearEquiv_of_signAssignment (k := k) T₁ T₂
  refine ⟨⟨ε.toAddEquiv, fun p h => map_smul ε _ h, fun d s => ?_⟩, fun d s => ?_⟩
  · ext x
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hε d _ y).2 hy
    · intro hx
      refine ⟨ε.symm x, (hε d _ _).1 ?_, ε.apply_symm_apply x⟩
      rw [ε.apply_symm_apply]
      exact hx
  · obtain ⟨f⟩ := G.nonempty_gridHomology_linearEquiv_of_signAssignment (k := k) T₁ T₂
      (Finset.univ.image m) d (fun c => s (e c))
    exact ⟨f.toAddEquiv⟩

/-- **Independence of the signs.**  Two sign functions that can serve over `k` give the same
minus and hat homology. -/
theorem minusHatEquiv_of_isSignFunction (G : Diagram n) (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) {S₁ S₂ : EmptyRectB n → ℤˣ} (hS₁ : IsSignFunction k S₁)
    (hS₂ : IsSignFunction k S₂) : G.MinusHatEquiv k G m m e e S₁ S₂ := by
  by_cases h2 : (2 : k) = 0
  · exact minusHatEquiv_of_two_eq_zero h2 G m e S₁ S₂
  · obtain ⟨T₁, rfl⟩ := hS₁.resolve_left h2
    obtain ⟨T₂, rfl⟩ := hS₂.resolve_left h2
    exact minusHatEquiv_of_signAssignment G m e T₁ T₂

/-- A relation `Grid.Diagram.MinusHatEquiv` that holds for all sign assignments holds for all
sign functions that can serve over `k`. -/
theorem minusHatEquiv_of_forall_signAssignment {n' : ℕ} {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l}
    {e' : G'.Component ≃ Fin l}
    (h : ∀ (T : SignAssignment n) (T' : SignAssignment n'),
      G.MinusHatEquiv k G' m m' e e' T.sign T'.sign)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} (hS : IsSignFunction k S)
    (hS' : IsSignFunction k S') : G.MinusHatEquiv k G' m m' e e' S S' := by
  obtain ⟨T⟩ := nonempty_signAssignment n
  obtain ⟨T'⟩ := nonempty_signAssignment n'
  exact ((minusHatEquiv_of_isSignFunction G m e hS (T.isSignFunction k)).trans (h T T')).trans
    (minusHatEquiv_of_isSignFunction G' m' e' (T'.isSignFunction k) hS')

/-- **Transposition**: a grid diagram and its transpose have the same minus and hat homology,
the `O` of the column `c` of `G` being the `O` of the column `G.O c` of the transposed
diagram. -/
theorem minusHatEquiv_transpose (G : Diagram n) (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (e' : G.transpose.Component ≃ Fin l)
    (hee' : ∀ c, e' (G.transpose.comp (G.O c)) = e (G.comp c))
    {S S' : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.MinusHatEquiv k G.transpose m (G.O ∘ m) e e' S S' := by
  refine minusHatEquiv_of_forall_signAssignment (fun T T' => ?_) hS hS'
  have hs : ∀ (s : Fin l → ℚ) (i : Fin n),
      (fun c => s (e' c)) (G.transpose.comp (G.O i)) = (fun c => s (e c)) (G.comp i) :=
    fun s i => congrArg s (hee' i)
  obtain ⟨Ψ, hΨ, hP⟩ := exists_minusHomology_addEquiv_of_inv (G := G) (G' := G.transpose) k
    rfl rfl T T'
  refine ⟨⟨Ψ, fun p ξ => ?_, fun d s => hP d _ _ (hs s)⟩, fun d s => ?_⟩
  · rw [hΨ, rename_rename]
  · obtain ⟨f⟩ := nonempty_gridHomology_linearEquiv_of_inv (G := G) (G' := G.transpose) k
      rfl rfl T T' (Finset.univ.image m) d (s := fun c => s (e c)) (s' := fun c => s (e' c))
      (hs s)
    rw [Finset.map_eq_image, Finset.image_image] at f
    exact ⟨f.toAddEquiv⟩

/-- **Cyclic permutation**: a grid diagram and a cyclic permutation of it have the same minus
and hat homology, the column `c` of `G'` being the column `finCycle b c` of `G`. -/
theorem minusHatEquiv_of_finCycle {G G' : Diagram n} (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (m : Fin l → Fin n) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp c) = e (G.comp (finCycle b c)))
    {S S' : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.MinusHatEquiv k G' m ((finCycle b).symm ∘ m) e e' S S' := by
  refine minusHatEquiv_of_forall_signAssignment (fun T T' => ?_) hS hS'
  have hs : ∀ (s : Fin l → ℚ) (i : Fin n),
      (fun c => s (e' c)) (G'.comp i) = (fun c => s (e c)) (G.comp (finCycle b i)) :=
    fun s i => congrArg s (hee' i)
  obtain ⟨Ψ, hΨ, hP⟩ := exists_minusHomology_addEquiv_of_finCycle k hO hX T T'
  refine ⟨⟨Ψ, fun p ξ => ?_, fun d s => hP d _ _ (hs s)⟩, fun d s => ?_⟩
  · rw [hΨ, rename_rename]
    rfl
  · obtain ⟨f⟩ := nonempty_gridHomology_linearEquiv_of_finCycle k hO hX T T'
      (Finset.univ.image m) d (s := fun c => s (e c)) (s' := fun c => s (e' c)) (hs s)
    rw [Finset.map_eq_image, Finset.image_image] at f
    exact ⟨f.toAddEquiv⟩

end Diagram

end Grid
