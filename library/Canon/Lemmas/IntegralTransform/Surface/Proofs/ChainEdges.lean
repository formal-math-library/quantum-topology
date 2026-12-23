import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainSquares

/-!
# Maps of a chain that fix the first cuts

A map of entries of a chain of simplices of bordisms whose intervals have the same first cuts and
whose entries are the same sets goes to an equivalence of mapping stacks.  So the correspondence
of an operator fixing first vertices has equivalences for legs.

## Main results

* `IntegralTransform.Surface.BordChain.isEquivalenceOver_chainStacks_map`
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface.BordChain

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) {n N : ℕ}
  {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)

/-- A space at an entry maps by a weak homotopy equivalence to a piece of an earlier simplex
that has the same cuts as its image. -/
theorem isWeakEquivalence_toPiece {x : ChainEntry V} {l : Fin (N + 1)} (h : l ≤ x.first)
    {T : Set (Fin (V.obj l).card)} (hT : T = {β | ∃ γ ∈ x.sel, V.map (homOfLE h) β = some γ})
    {i j : Fin ((C.cells.obj l).unop.len + 1)} (hij : i ≤ j)
    (e : piece (C.tuple l) T ((C.operator h).toOrderHom 0)
      ((C.operator (h.trans x.le)).toOrderHom 0) = piece (C.tuple l) T i j)
    {Z : Set (TotalInf 1 (C.cells.obj l).unop.len)} (hZ : Z = piece (C.tuple l) T i j)
    (φ : C(↥(C.subset x), ↥Z)) (hφ : ∀ z, (φ z).1 = TotalInf.map (C.operator h).toOrderHom z.1) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) := by
  have hY : C.subset x = piece ((C.tuple l).spatial (C.operator h).toOrderHom) T i j := by
    rw [C.subset_eq_spanSpace, C.spanSpace_eq_preimage h x.le, ← hT, e, piece_spatial]
  have general : ∀ {Y : Set (TotalInf 1 (C.cells.obj x.first).unop.len)}
      (_ : Y = piece ((C.tuple l).spatial (C.operator h).toOrderHom) T i j) (ψ : C(↥Y, ↥Z))
      (_ : ∀ z, (ψ z).1 = TotalInf.map (C.operator h).toOrderHom z.1),
      HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)) := by
    rintro Y rfl ψ hψ
    subst hZ
    exact isWeakEquivalence_pieceMap _ _ hij _ ψ hψ
  exact general hY φ hφ

/-- **Maps that keep the first cuts and the entries go to equivalences.** -/
theorem isEquivalenceOver_chainStacks_map {x y : ChainEntry V} (φ : x ⟶ y)
    (h₀ : (C.operator (leOfHom φ).1).toOrderHom 0 = 0)
    (h₁ : (C.operator ((leOfHom φ).1.trans x.le)).toOrderHom 0 =
      (C.operator y.le).toOrderHom 0)
    (hsel : y.sel = {β | ∃ γ ∈ x.sel, V.map (homOfLE (leOfHom φ).1) β = some γ}) :
    IsEquivalenceOver ((chainStacks f C).obj (op y)).left.obj.hom
      ((chainStacks f C).obj (op x)).left.obj.hom ((chainStacks f C).map φ.op).left.hom.left :=
  isEquivalenceOver_mappingMap f (isWeakEquivalence_singular_map
    (C.isWeakEquivalence_toPiece (leOfHom φ).1 hsel (Fin.zero_le _) (by rw [h₀, h₁])
      (C.subset_eq_spanSpace y) (C.pieces.map φ).hom fun _ => rfl))

end IntegralTransform.Surface.BordChain
