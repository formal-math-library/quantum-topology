import Canon.Lemmas.IntegralTransform.Surface.Pieces
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MapsOut

/-!
# Gluing of pieces of a cut family of bordisms

For cuts `i ≤ j ≤ j'` the singular simplicial set of the piece from `i` to `j'` is, up to weak
homotopy equivalence, the pushout of those of the pieces from `i` to `j` and from `j` to `j'`
along that of the piece of the interval `j`. Composition of bordisms is composition of cospans
of spaces, and maps out of the pieces into a fixed space form homotopy pullback squares.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_desc_piece`
* `IntegralTransform.Surface.isHomotopyPullback_pre_piece`
-/

open CategoryTheory Limits HigherBord

noncomputable section

namespace IntegralTransform.Surface

variable {n m l : ℕ} {K : Fin 1 → ℕ}

/-- **Gluing of pieces.** The singular simplicial set of a composite piece is a homotopy pushout
of those of its two parts along the piece of the common interval. -/
theorem isWeakEquivalence_desc_piece (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j j' : Fin (K 0 + 1)} (h : i ≤ j) (h' : j ≤ j') {P : SSet.{0}}
    {inl : TopCat.toSSet.obj (TopCat.of (piece p S i j)) ⟶ P}
    {inr : TopCat.toSSet.obj (TopCat.of (piece p S j j')) ⟶ P}
    (sq : IsPushout (singIncl (piece_mono p S h (le_refl j)))
      (singIncl (piece_mono p S (le_refl j) h')) inl inr)
    (q : P ⟶ TopCat.toSSet.obj (TopCat.of (piece p S i j')))
    (h₁ : inl ≫ q = singIncl (piece_mono p S (le_refl i) h'))
    (h₂ : inr ≫ q = singIncl (piece_mono p S h (le_refl j'))) :
    HigherCat.IsWeakEquivalence q := by
  have general : ∀ {A B C D : Set (TotalInf 1 l)} (_ : C = A ∩ B) (_ : D = A ∪ B) (hCA : C ⊆ A)
      (hCB : C ⊆ B) (hAD : A ⊆ D) (hBD : B ⊆ D) (_ : IsOpen (Subtype.val ⁻¹' A : Set D))
      (_ : IsOpen (Subtype.val ⁻¹' B : Set D)) {P : SSet.{0}}
      {inl : TopCat.toSSet.obj (TopCat.of A) ⟶ P} {inr : TopCat.toSSet.obj (TopCat.of B) ⟶ P}
      (_ : IsPushout (singIncl hCA) (singIncl hCB) inl inr)
      (q : P ⟶ TopCat.toSSet.obj (TopCat.of D)) (_ : inl ≫ q = singIncl hAD)
      (_ : inr ≫ q = singIncl hBD), HigherCat.IsWeakEquivalence q := by
    rintro A B C D rfl rfl hCA hCB hAD hBD hA hB P inl inr sq q h₁ h₂
    exact isWeakEquivalence_desc_union hA hB sq q h₁ h₂
  exact general (piece_inter p S h h').symm (piece_union p S h h').symm _ _ _ _
    (isOpen_piece_preimage p S Set.inter_subset_left i j)
    (isOpen_piece_preimage p S Set.inter_subset_left j j') sq q h₁ h₂

/-- **Maps out of pieces.** Into a Kan complex, the maps out of a composite piece are the
homotopy pullback of the maps out of its two parts over those out of the common interval. -/
theorem isHomotopyPullback_pre_piece (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j j' : Fin (K 0 + 1)} (h : i ≤ j) (h' : j ≤ j') (W : SSet.{0}) [SSet.KanComplex W] :
    HigherCat.IsHomotopyPullback
      ((MonoidalClosed.pre (singIncl (piece_mono p S (le_refl i) h'))).app W)
      ((MonoidalClosed.pre (singIncl (piece_mono p S h (le_refl j')))).app W)
      ((MonoidalClosed.pre (singIncl (piece_mono p S h (le_refl j)))).app W)
      ((MonoidalClosed.pre (singIncl (piece_mono p S (le_refl j) h'))).app W) := by
  have sq := IsPushout.of_hasPushout (singIncl (piece_mono p S h (le_refl j)))
    (singIncl (piece_mono p S (le_refl j) h'))
  let q := sq.desc (singIncl (piece_mono p S (le_refl i) h'))
    (singIncl (piece_mono p S h (le_refl j'))) rfl
  have := mono_singIncl (piece_mono p S h (le_refl j))
  exact isHomotopyPullback_pre_desc sq q
    (isWeakEquivalence_desc_piece p S h h' sq q (sq.inl_desc _ _ _) (sq.inr_desc _ _ _))
    (sq.inl_desc _ _ _) (sq.inr_desc _ _ _) W

end IntegralTransform.Surface
