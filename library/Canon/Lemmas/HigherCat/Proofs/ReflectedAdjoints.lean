import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong

/-!
# Adjoints in a family of cells, along weak equivalences

## Main results

* `StandardForms.AnySize.IsAdjointIn.of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismGeneral.Algebras

noncomputable section

namespace StandardForms.AnySize

/-- A cell has an adjoint in the preimage of a family of cells under a weak equivalence when its
image has one in the family. -/
theorem IsAdjointIn.of_isWeakEquivalence {N k : ℕ} {Z Z' : NUpleSimplicialSpace.{u} N} (φ : Z ⟶ Z')
    (hZ : ∀ K, SSet.KanComplex (Z.obj K)) (hZ' : ∀ K, SSet.KanComplex (Z'.obj K))
    (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    {G : ∀ k, Set (SSet.π₀ (((Z'.cells k) _⦋1⦌) _⦋0⦌))} {p q p' q' : Fin 5}
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)} (h : IsAdjointIn G p q p' q' (mapCells φ k c)) :
    IsAdjointIn (fun k => mapCells φ k ⁻¹' G k) p q p' q' c := by
  obtain ⟨ω', η', ε', h, hc, hd, hη, hε⟩ := h
  have hw : ∀ a b, IsWeakEquivalence (((cellsMap k φ).app a).app b) := fun a b => hφ _
  obtain ⟨ω, hω⟩ : ∃ ω : levelPoint (Z.cells k) 4, SSet.π₀.mk ω' =
      SSet.π₀.mk (mapPoint (cellsMap k φ) ω) := by
    obtain ⟨w, hw⟩ := (hw (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
    obtain ⟨w, rfl⟩ := w.mk_surjective
    exact ⟨w, hw.symm⟩
  have rows : ∀ a, ReflectsArrows ((cellsMap k φ).app a) := fun a =>
    .of_isWeakEquivalence (fun _ => hZ _) (fun _ => hZ' _) (hw a)
  obtain ⟨η₁, ε₁, h₁, eη, eε⟩ := exists_unitCounitCellOf_of_π₀_eq (fun _ _ => hZ' _) hω h
  obtain ⟨η, ε, h₂, rfl, rfl⟩ := exists_unitCounitCellOf_of_map (cellsMap k φ) (rows _) (rows _) h₁
  have edges : ∀ i j, mapCells φ k (SSet.π₀.mk (edgeOf (Z.cells k) ω i j)) =
      SSet.π₀.mk (edgeOf (Z'.cells k) ω' i j) := fun i j =>
    (π₀_mk_edgeOf_map (cellsMap k φ) ω i j).symm.trans (IsMarked.π₀_levelMap_eq _ hω.symm)
  refine ⟨ω, η, ε, h₂, (hw _ _).bijective_mapπ₀.1 ((edges p q).trans hc), ?_, ?_, ?_⟩
  · exact (congrArg (· ∈ G k) (edges p' q')).mpr hd
  · exact (congrArg (· ∈ G (k + 1)) ((raise_map φ η).symm.trans (congrArg raise eη))).mpr hη
  · exact (congrArg (· ∈ G (k + 1)) ((raise_map φ ε).symm.trans (congrArg raise eε))).mpr hε

end StandardForms.AnySize

end
