import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The functor of a diagram keeps zero

The functors of crossings, cups and caps send the zero family to zero: the derived tensor
products keep zero objects and a right adjoint keeps terminal objects. So does the functor of
every diagram, and a constant functor at a family with a nonzero block belongs to no diagram.

## Main results

* `KhovanovStudies.WebsterDiagram.isZero_of_isDiagramFunctor`: zero goes to zero.
* `KhovanovStudies.WebsterDiagram.not_isDiagramFunctor_const`: no diagram has a nonzero constant
  functor.
-/

universe u v

open CategoryTheory Limits

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A family all of whose blocks are zero is a zero object. -/
theorem isZero_family {l : ℕ} {ls : Fin l → I → ℕ} {X : Cat C Q D ls}
    (h : ∀ ν, IsZero (X ν)) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨fun ν => (h ν).to_ (Y ν)⟩, fun _ => funext fun ν => (h ν).eq_of_src _ _⟩⟩,
    fun Y => ⟨⟨⟨fun ν => (h ν).from_ (Y ν)⟩, fun _ => funext fun ν => (h ν).eq_of_tgt _ _⟩⟩⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The blocks of a zero object are zero. -/
theorem isZero_block {l : ℕ} {ls : Fin l → I → ℕ} {X : Cat C Q D ls} (h : IsZero X)
    (ν : Multiset I) : IsZero (X ν) :=
  (isZero_zeroObj C Q D ls ν).of_iso
    ((Pi.eval _ ν).mapIso (h.iso (isZero_family (isZero_zeroObj C Q D ls))))

/-- The functor of a positive crossing keeps zero. -/
theorem isZero_of_positive {n : ℕ} {ls : Fin n → I → ℕ} {i : Fin (n - 1)}
    {Φ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q ls i Φ) {X : Cat C Q D ls} (hX : IsZero X) :
    IsZero (Φ.obj X) :=
  isZero_family fun ν => by
    obtain ⟨K, hK, ⟨e⟩⟩ := h ν
    exact (isZero_of_isDerivedTensor hK (isZero_block hX ν)).of_iso (e.app X)

/-- The functor of a negative crossing keeps zero. -/
theorem isZero_of_negative {n : ℕ} {ls : Fin n → I → ℕ} {i : Fin (n - 1)}
    {Ψ : Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D ls}
    (h : IsNegativeCrossing C D Q ls i Ψ) {X : Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    (hX : IsZero X) : IsZero (Ψ.obj X) := by
  obtain ⟨Φ, -, ⟨a⟩⟩ := h
  have hz := isZero_family (isZero_zeroObj C Q D ls)
  have ht : ∀ {A} (f g : A ⟶ Ψ.obj X), f = g := fun f g =>
    (a.homEquiv _ _).symm.injective (hX.eq_of_tgt _ _)
  exact hz.of_iso ⟨(hz.from_ _), a.homEquiv _ _ (hX.from_ _), ht _ _, hz.eq_of_src _ _⟩

omit [Fintype I] [NeZero D] in
/-- The functor of a cup keeps zero. -/
theorem isZero_of_cup {n : ℕ} {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {Φ : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ls} (h : IsCup C D Q w ls j Φ)
    {X : Cat C Q D (ls ∘ gapSkip j)} (hX : IsZero X) : IsZero (Φ.obj X) :=
  isZero_family fun μ => by
    by_cases hμ : capContent C w ls j ≤ μ
    · obtain ⟨K, hK, ⟨e⟩⟩ := h.1 (μ - capContent C w ls j)
      have := (isZero_shift C Q D _ _ (D * twoRho C w (ls j.castSucc))
        (-(twoRhoCheck C w (ls j.castSucc) : ℤ))
        (isZero_of_isDerivedTensor hK (isZero_block hX _))).of_iso (e.app X)
      change IsZero (Φ.obj X (μ - capContent C w ls j + capContent C w ls j)) at this
      rwa [tsub_add_cancel_of_le hμ] at this
    · exact h.2 μ hμ X

omit [Fintype I] [NeZero D] in
/-- The functor of a cap keeps zero. -/
theorem isZero_of_cap {n : ℕ} {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {Φ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip j)} (h : IsCap C D Q w ls j Φ)
    {X : Cat C Q D ls} (hX : IsZero X) : IsZero (Φ.obj X) :=
  isZero_family fun ν => by
    obtain ⟨K, hK, ⟨e⟩⟩ := h ν
    exact (isZero_of_isDerivedTensor hK (isZero_block hX _)).of_iso (e.app X)

/-- **The functor of a diagram keeps zero**, whatever crossings, cups and caps it has. -/
theorem isZero_of_isDiagramFunctor {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) {X : Cat C Q D (labels C w r)} (hX : IsZero X) :
    IsZero (Φ.obj X) := by
  induction h with
  | nil _ _ e => exact hX.of_iso (e.app X)
  | positive _ _ _ _ _ h₁ _ e ih => exact (ih (isZero_of_positive h₁ hX)).of_iso (e.app X)
  | negative _ _ _ _ _ h₁ _ e ih => exact (ih (isZero_of_negative h₁ hX)).of_iso (e.app X)
  | cup _ _ _ _ _ _ h₁ _ e ih => exact (ih (isZero_of_cup h₁ hX)).of_iso (e.app X)
  | cap _ _ _ _ _ _ h₁ _ e ih => exact (ih (isZero_of_cap h₁ hX)).of_iso (e.app X)

/-- No diagram has a constant functor at a family with a nonzero block. -/
theorem not_isDiagramFunctor_const {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s) {Y : Cat C Q D (labels C w s)}
    {ν : Multiset I} (hY : ¬ IsZero (Y ν)) :
    ¬ IsDiagramFunctor C D Q w T ((Functor.const _).obj Y) := fun h =>
  hY (isZero_block (X := Y) (isZero_of_isDiagramFunctor h
    (isZero_family (isZero_zeroObj C Q D _))) ν)

/-- In particular the constant functor at the ground field belongs to no diagram. -/
theorem not_isDiagramFunctor_const_unitObj {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s) :
    ¬ IsDiagramFunctor C D Q w T ((Functor.const _).obj (unitObj C Q D (labels C w s))) :=
  not_isDiagramFunctor_const T (not_isZero_unitObj C Q D _)

end KhovanovStudies.WebsterDiagram
