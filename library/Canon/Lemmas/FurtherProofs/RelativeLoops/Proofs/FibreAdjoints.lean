import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.TerminalRows
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.FibreAdjointable

/-!
# Adjoints in homotopy fibres

The `k`-morphisms of a homotopy fibre of a map of fold Segal spaces have adjoints when those of the
source have.

## Main result

* `FurtherProofs.RelativeLoops.hasAdjointCells_hoPullback`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge CobordismGeneral.Values
open CobordismLurie.RecursiveAdjoints

namespace FurtherProofs.RelativeLoops

variable {N k : ℕ}

/-- The `k`-morphisms of a homotopy fibre of a map from a complete fold Segal space have adjoints
when those of the source have.  The base has to satisfy the Segal condition, and completeness in the
direction of the `(k + 1)`-morphisms. -/
theorem hasAdjointCells_hoPullback {A B : NUpleSimplicialSpace.{u} N} (hA : IsCompleteNFoldSegal A)
    (hB : IsNUpleSegal B) (φ : A ⟶ B) (t : (Functor.const _).obj Δ[0] ⟶ B) (hk : 0 < k)
    (hkN : k < N) (hc : SatisfiesCSS B ⟨k, hkN⟩) (h : AdmitsAdjoints k A) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells k (hoPullbackFunctor φ t)) := by
  intro f
  have e : cellsMap k t = pointRows (mapPoint (cellsMap k t) terminalPoint) ≫ 𝟙 (B.cells k) :=
    (terminalRows_hom_ext (mapPoint_pointRows _).symm).trans (Category.comp_id _).symm
  have hF : ∀ g : levelPoint (hoPullbackRows (cellsMap k φ) (cellsMap k t)) 1,
      HasAdjointCells _ g := by
    rw [e]
    intro g
    have hg := isAdjointable_pairFibre (s := cellsMap k φ) _
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hkN hc)
      (hB.isSegalSpace_cells_column hk hkN)
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hkN (hA.2.2 ⟨k, hkN⟩))
      (hA.1.1.isSegalSpace_cells_column hk hkN) (isAdjointable_cells hA hkN h) g
    obtain ⟨ω, hω, e, -⟩ := hg.exists_right
    obtain ⟨ω', hω', e', -⟩ := hg.exists_left
    exact ⟨⟨ω, hω, e⟩, ω', hω', e'⟩
  let c : hoPullbackRows (cellsMap k φ) (cellsMap k t) ⟶
      NUpleSimplicialSpace.cells k (hoPullbackFunctor φ t) :=
    { app := fun a =>
        { app := fun b => 𝟙 _
          naturality := fun b b' g => by
            refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
            rfl }
      naturality := fun a a' g => by
        ext b : 2
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rfl }
  exact (hF f).map (φ := c)

end FurtherProofs.RelativeLoops
