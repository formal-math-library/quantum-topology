import Canon.Lemmas.InfinityCat.Stable.CofiberSquares
import Canon.Lemmas.InfinityCat.Stable.CofibreMaps
import Canon.Lemmas.InfinityCat.Stable.Rotation

/-!
# Cofibre triangles of squares

In a stable ∞-category a pushout square with zero lower left corner extends to a cofibre diagram,
so its upper and right edges are the first two maps of a cofibre triangle.

See more: Lurie, *Higher algebra*, Definition 1.1.2.11.

## Main results

* `InfinityCat.exists_isCofiberTriangle_of_square`: the triangle.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.Pretriangulated
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [HasShift (hoFunctor.obj C) ℤ]

/-- A map moved along equalities and moved back at its target. -/
theorem comp_eqToHom_map_cancel {A B : Type*} [Category A] [Category B] (S : A ⥤ B) {x x' : B}
    {y y' : A} (p : x = x') (f : x' ⟶ S.obj y) (q : y = y') (q' : y' = y) :
    (eqToHom p ≫ f ≫ S.map (eqToHom q)) ≫ S.map (eqToHom q') = eqToHom p ≫ f := by
  subst p q
  simp

/-- **A pushout square with zero lower left corner gives a cofibre triangle** on its upper and
right edges. -/
theorem exists_isCofiberTriangle_of_square (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hz : IsZeroVertex C (s.app _ (unitSquareVertex 0 1)))
    (hs : IsPushoutDiagram s) {a b c : C _⦋0⦌} (e : Edge a b) (e' : Edge b c)
    (he : s.app _ (unitSquareEdge 0 0 1 0).edge = e.edge)
    (he' : s.app _ (unitSquareEdge 1 0 1 1).edge = e'.edge) :
    ∃ δ : hoObj c ⟶ (hoObj a)⟦(1 : ℤ)⟧,
      IsCofiberTriangle φ (Triangle.mk (HomotopyCategory.homMk e.toTruncated)
        (HomotopyCategory.homMk e'.toTruncated) δ) := by
  have := hC.quasicategory
  obtain ⟨r, hr, hz', hpo'⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map s)
  obtain ⟨D, h₂, h₀⟩ := exists_rectangle s (squareTransposition ≫ r) (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr.symm.trans ?_))
    · exact congrArg (s.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (r.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  have hcol : ∀ i j, D.app _ (cofiberShapeVertex (Fin.succAbove 2 i) j) =
      s.app _ (unitSquareVertex i j) := fun i j => by
    refine Eq.trans ?_ (congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      f.app _ (unitSquareVertex i j)) h₂)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hD : IsCofiberDiagram D := by
    refine isCofiberDiagram_of_isPushout ?_ (hcol 0 1 ▸ hz) ?_ ?_
    · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) hz'
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
        φ.app _ (unitSquareVertex 1 0)) h₀)
      exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    · rw [IsPushoutDiagram, cofiberShapeSquare, h₂]
      exact hs
    · rw [IsPushoutDiagram, cofiberShapeSquare, h₀, isPushoutSquare_transposition_iff]
      exact hpo'
  have hedge : ∀ {i j k l : Fin 2} (h₁ : i ≤ k) (h₂' : j ≤ l)
      (h₁' : Fin.succAbove 2 i ≤ Fin.succAbove 2 k),
      ((cofiberShapeEdge (Fin.succAbove 2 i) j (Fin.succAbove 2 k) l h₁' h₂').map D).edge =
        s.app _ (unitSquareEdge i j k l h₁ h₂').edge := fun {i j k l} h₁ h₂' h₁' => by
    refine Eq.trans ?_ (congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      f.app _ (unitSquareEdge i j k l h₁ h₂').edge) h₂)
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl))
  have e₀ : e.edge = ((cofiberShapeEdge 0 0 1 0).map D).edge :=
    he.symm.trans (hedge (i := 0) (j := 0) (k := 1) (l := 0) (by decide) (by decide) (by decide)).symm
  have e₁ : e'.edge = ((cofiberShapeEdge 1 0 1 1).map D).edge :=
    he'.symm.trans
      (hedge (i := 1) (j := 0) (k := 1) (l := 1) (by decide) (by decide) (by decide)).symm
  have pa : a = D.app _ (cofiberShapeVertex 0 0) :=
    e.src_eq.symm.trans ((congrArg (C.δ 1) e₀).trans ((cofiberShapeEdge 0 0 1 0).map D).src_eq)
  have pb : b = D.app _ (cofiberShapeVertex 1 0) :=
    e'.src_eq.symm.trans ((congrArg (C.δ 1) e₁).trans ((cofiberShapeEdge 1 0 1 1).map D).src_eq)
  have pc : c = D.app _ (cofiberShapeVertex 1 1) :=
    e'.tgt_eq.symm.trans ((congrArg (C.δ 0) e₁).trans ((cofiberShapeEdge 1 0 1 1).map D).tgt_eq)
  refine ⟨eqToHom (congrArg hoObj pc) ≫ (hD.triangle φ).mor₃ ≫
    (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom (congrArg hoObj pa).symm), D, hD, ⟨?_⟩⟩
  refine Triangle.isoMk _ _ (eqToIso (congrArg hoObj pa)) (eqToIso (congrArg hoObj pb))
    (eqToIso (congrArg hoObj pc)) ?_ ?_ ?_
  · change HomotopyCategory.homMk e.toTruncated ≫ eqToHom (congrArg hoObj pb) =
      eqToHom (congrArg hoObj pa) ≫ cofiberShapeHom D 0 0 1 0
    rw [homMk_eq_conj_of_edge_eq e ((cofiberShapeEdge 0 0 1 0).map D) e₀ pa pb]
    exact comp_eqToHom_map_cancel (𝟭 _) (congrArg hoObj pa) _ (congrArg hoObj pb).symm
      (congrArg hoObj pb)
  · change HomotopyCategory.homMk e'.toTruncated ≫ eqToHom (congrArg hoObj pc) =
      eqToHom (congrArg hoObj pb) ≫ cofiberShapeHom D 1 0 1 1
    rw [homMk_eq_conj_of_edge_eq e' ((cofiberShapeEdge 1 0 1 1).map D) e₁ pb pc]
    exact comp_eqToHom_map_cancel (𝟭 _) (congrArg hoObj pb) _ (congrArg hoObj pc).symm
      (congrArg hoObj pc)
  · exact comp_eqToHom_map_cancel _ (congrArg hoObj pc) _ _ (congrArg hoObj pa)

end InfinityCat
