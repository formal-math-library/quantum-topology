import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualCones
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureLattices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject

/-!
# Uniqueness of weight filtrations on a quotient stack

A complex has at most one finite filtration with pure pieces of increasing weights that are perverse
after a common shift, if the sections of the pieces of one such filtration with support in closed
substacks are pure.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_isFiltration`
-/

open CategoryTheory Limits Pretriangulated Triangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson WebsterWilliamson.SpectralObject ZeroObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem hasPerverseDegrees_of_isZero {X : Weil.RationalComplex S F E} (hX : IsZero X) :
    Weil.HasLattice (HasPerverseDegrees ℓ) X :=
  ⟨_, ⟨(0 : (Weil.latticeComplex S F E).FullSubcategory), (HasPerverseDegrees ℓ).prop_of_isZero
    ((Weil.latticeComplex S F E).ι.map_isZero (isZero_zero _)), ⟨.refl _⟩⟩,
      ⟨.ofIso (hX.iso ((Weil.ofLattice S F E).map_isZero (isZero_zero _)))⟩⟩

theorem hasGenericBounds_of_isZero {X : Weil.RationalComplex S F E} (hX : IsZero X) (d v : ℤ) :
    HasGenericBounds S F E d v X := fun U m hU hm ↦ by
  obtain ⟨V, hV⟩ := exists_openPart_eq_top S
  have h {r : ℕ} {P : GeometricPoint S F} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (j : ℤ)
      {Y : Weil.RationalComplex S F E} (hY : IsZero Y) :
      IsZero ((largeCohomology φ j).obj ((toLarge S F E).obj Y)) :=
    (largeCohomology φ j).map_isZero ((toLarge S F E).map_isZero hY)
  exact ⟨V, fun h ↦ hU.1 (top_le_iff.1 (hV ▸ h)), fun P _ _ ↦ ⟨fun φ j _ ↦ h φ j hX,
    fun φ j _ ↦ h φ j ((shiftFunctor _ (1 : ℤ)).map_isZero hX), fun φ _ j ↦ .of_isZero (h φ j hX)⟩⟩

variable {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}
  (hx : IsAtlas x) (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
  (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
  (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)

include hx hS hd in
/-- The steps of two such filtrations have no maps to pieces of larger weights. -/
theorem eq_zero_of_graded {W W' : SpectralObject (Weil.RationalComplex S F E) EInt} {d : ℤ}
    (h : ∀ i, Weil.HasLattice (HasPerverseDegrees ℓ) ((W.graded i)⟦d⟧))
    (h' : ∀ i, Weil.HasLattice (HasPerverseDegrees ℓ) ((W'.graded i)⟦d⟧))
    (hP : ∀ i, Weil.HasWeightLE i (W.graded i)) (hu : ∀ i, HasPureLattice i (W'.graded i)) {i j : ℤ}
    (hij : i < j) : (∀ f : W.graded i ⟶ W'.graded j, f = 0) ∧
      ∀ f : (W.graded i)⟦(1 : ℤ)⟧ ⟶ W'.graded j, f = 0 :=
  ⟨eq_zero_of_hasPureLattice hx hS hd (h i) (h' j) (hP i) (hu j) hij,
    eq_zero_of_shift_lt hS hd (d := d - 1) (hasPerverseDegrees_shift (h i) (by omega)) (h' j)
      (by omega)⟩

variable [Fact S.HasSmoothSpace]

include hx hS hd hG

/-- **Uniqueness of weight filtrations**, if a shift makes all pieces perverse, and the sections of
the pieces of the second filtration with support in closed substacks are pure. -/
theorem nonempty_iso_of_isPure {W W' : SpectralObject (Weil.RationalComplex S F E) EInt} {d : ℤ}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (hW' : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W'.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W'.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h : ∀ i, Weil.HasLattice (HasPerverseDegrees ℓ) ((W.graded i)⟦d⟧))
    (h' : ∀ i, Weil.HasLattice (HasPerverseDegrees ℓ) ((W'.graded i)⟦d⟧))
    (hP : ∀ i, (Weil.HasWeightLE i ⊓ HasDualWeights i) (W.graded i))
    (hP' : ∀ i, Weil.HasWeightLE i (W'.graded i))
    (hu : ∀ i, HasPureLattice i (W'.graded i))
    (e : W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ W'.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) :
    Nonempty (W ≅ W') := by
  have key {W : SpectralObject (Weil.RationalComplex S F E) EInt}
      (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
      (h : ∀ i, Weil.HasLattice (HasPerverseDegrees ℓ) ((W.graded i)⟦d⟧))
      (hP : ∀ i, Weil.HasWeightLE i (W.graded i)) (l : ℤ) :
      HasGenericBounds S F E d l (W.quotient (bot_le : ⊥ ≤ (l : EInt))) := by
    obtain ⟨a, b, ha, hb⟩ := hW
    exact prop_quotient W ha hb (P := HasGenericBounds S F E d l)
      (fun _ hX ↦ hasGenericBounds_of_isZero hX d l) (fun _ hT h₁ h₃ ↦ .of_distTriang hT h₁ h₃) _
        fun j _ hj ↦ .of_hasPerverseDegrees (h j) (hP j) (WithBotTop.coe_le_coe.1 hj)
  have h₀ (i j : ℤ) (hij : i < j) := eq_zero_of_graded hx hS hd h h' (fun i ↦ (hP i).1) hu hij
  refine SpectralObject.nonempty_iso_of_isIso hW hW' (fun i j hij ↦ (h₀ i j hij).1)
    (fun i j hij ↦ (h₀ i j hij).2) (fun l f X _ _ _ _ _ _ hg hg' hf ↦ ?_) e
  obtain ⟨C, p, q, hT⟩ := distinguished_cocone_triangle f
  have h₁ : HasDualWeights (l - 1 + 1) (W.graded l) := by
    rw [sub_add_cancel]
    exact (hP l).2
  have h₂ : HasGenericDuals F E d (l - 1 + 1) (W'.graded l) := by
    rw [sub_add_cancel]
    exact (hu l).hasGenericDuals (h' l)
  have h₃ := isZero_of_hasGenericBounds hx hS hd hG hT hg hg' hf (key hW h (fun i ↦ (hP i).1) (l - 1))
    (key hW' h' hP' (l - 1)) (h l) (h' l) h₁ h₂
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 h₃

/-- **Uniqueness of weight filtrations**, if the sections of the pieces of the second filtration
with support in closed substacks are pure. -/
theorem nonempty_iso_of_isFiltration {K : Weil.RationalComplex S F E}
    {W W' : SpectralObject (Weil.RationalComplex S F E) EInt}
    (hW : IsFiltration (Weil.HasLattice (HasPerverseDegrees ℓ))
      (fun v ↦ Weil.HasWeightLE v ⊓ HasDualWeights v) K W)
    (hW' : IsFiltration (Weil.HasLattice (HasPerverseDegrees ℓ)) Weil.HasWeightLE K W')
    (hu : ∀ i, HasPureLattice i (W'.graded i)) : Nonempty (W ≅ W') := by
  obtain ⟨⟨e⟩, hb, ⟨d, hd₀, h⟩, hP⟩ := hW
  obtain ⟨⟨e'⟩, hb', ⟨d', hd₀', h'⟩, hP'⟩ := hW'
  refine nonempty_iso_of_isPure hx hS hd hG hb hb' h (fun i ↦ ?_) hP hP' hu (e ≪≫ e'.symm)
  by_cases hK : IsZero K
  · have h₀ (i j : ℤ) (hij : i < j) := eq_zero_of_graded hx hS hd h' h' hP' hu hij
    exact hasPerverseDegrees_of_isZero ((shiftFunctor _ d).map_isZero
      ((isOrthogonal_of_graded hb' hb' (fun i j hij ↦ (h₀ i j hij).1)
        fun i j hij ↦ (h₀ i j hij).2).isZero_quotient (hK.of_iso e') _))
  · have key {a b : ℤ} (ha : Weil.HasLattice (HasPerverseDegrees ℓ) (K⟦a⟧))
        (hb : Weil.HasLattice (HasPerverseDegrees ℓ) (K⟦b⟧)) : b ≤ a := by
      by_contra! hab
      exact hK ((IsZero.iff_id_eq_zero _).2 (eq_zero_of_shift_lt hS hd ha hb hab _))
    rw [(key hd₀' hd₀).antisymm (key hd₀ hd₀')]
    exact h' i

end FurtherNotions.WebsterWilliamson
