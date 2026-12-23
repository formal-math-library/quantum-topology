import Canon.Lemmas.InfinityCat.Stable.CofibreTriangle
import Canon.Lemmas.InfinityCat.Stable.RotationSquare
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign
import Mathlib.CategoryTheory.Triangulated.Rotate

/-!
# Rotation of cofibre triangles

In a stable ∞-category the transpose of the right square of a cofibre diagram extends to a
cofibre diagram.  When transposition of suspension squares acts by `-1`, its triangle is the
rotation of the triangle of the first diagram.

## Main results

* `InfinityCat.isCofiberTriangle_rotate`: cofibre triangles are closed under rotation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.Pretriangulated
open InfinityFoundations

noncomputable section

namespace InfinityCat

/-- The last square of rotation, with the ends of the maps identified. -/
theorem rotate_comm_conj {A : Type*} [Category A] [Preadditive A] (S : A ⥤ A) [S.Additive]
    {x y xo xg xo' y' w w' wo wg wo' : A} (a : xo = x) (b : y = xg) (f : x ⟶ y) (m : w ⟶ w')
    (c : wo = w) (d : w' = wg) (φo : S.obj xo ⟶ wo) (φg : S.obj xg ⟶ wg) (φo' : S.obj xo' ⟶ wo')
    (ψ : wo' ⟶ S.obj xo') (p : xg = xo') (q : wo' = wg) (e : w' = wo') (g : xo' = y')
    (e₀ : y = y') (hψ : φo' ≫ ψ = 𝟙 _)
    (hnat : S.map (eqToHom a ≫ f ≫ eqToHom b) ≫ φg = φo ≫ eqToHom c ≫ m ≫ eqToHom d)
    (hsign : φg = S.map (eqToHom p) ≫ (-φo') ≫ eqToHom q) :
    (-S.map f) ≫ S.map (eqToHom e₀) =
      (S.map (eqToHom a.symm) ≫ φo ≫ eqToHom c) ≫ m ≫ eqToHom e ≫ ψ ≫ S.map (eqToHom g) := by
  subst a b c p g d q
  simp only [hsign, eqToHom_refl, Category.comp_id, Category.id_comp, S.map_id] at hnat ⊢
  rw [← Category.assoc φo, ← hnat]
  simp [hψ]

/-- The middle square of rotation, with the ends of the maps identified. -/
theorem rotate_cancel_conj {A : Type*} [Category A] (S : A ⥤ A) {xo x z z' w w' wo : A}
    (m : z ⟶ w) (e : w = wo) (φo : S.obj xo ⟶ wo) (ψ : wo ⟶ S.obj xo) (g : xo = x) (g' : x = xo)
    (c : wo = w') (p : z = z') (m' : z' ⟶ w') (hψ : ψ ≫ φo = 𝟙 _) (q : w = w')
    (hm : m = eqToHom p ≫ m' ≫ eqToHom q.symm) :
    (m ≫ eqToHom e ≫ ψ ≫ S.map (eqToHom g)) ≫ (S.map (eqToHom g') ≫ φo ≫ eqToHom c) =
      eqToHom p ≫ m' := by
  subst g p e c
  simp [hm, hψ]

variable {C : SSet.{u}}

/-- A rectangle with zero objects and pushout squares is a cofibre diagram. -/
theorem isCofiberDiagram_of_isPushout [Quasicategory C] {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h₂₀ : IsZeroVertex C (D.app _ (cofiberShapeVertex 2 0)))
    (h₀₁ : IsZeroVertex C (D.app _ (cofiberShapeVertex 0 1)))
    (hl : IsPushoutDiagram (cofiberShapeSquare D 2))
    (hr : IsPushoutDiagram (cofiberShapeSquare D 0)) : IsCofiberDiagram D := by
  refine ⟨h₂₀, h₀₁, hl, hr, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).2
      ⟨⟨?_, ?_⟩, ?_⟩⟩ <;> simp only [squareCorner, show ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      homOfVertex (diagramVertex s) = s from (homVertexEquiv _ C).symm_apply_apply]
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) h₀₁
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  · exact isPushoutSquare_outer hl hr
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) h₂₀
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The transposed right square of a cofibre diagram is the left square of a cofibre diagram. -/
theorem exists_nextDiagram [Quasicategory C] (hC : IsStableCategory C)
    {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    ∃ D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberDiagram D' ∧
      cofiberShapeSquare D' 2 = squareTransposition ≫ cofiberShapeSquare D 0 := by
  obtain ⟨r, hr, hz, hpo⟩ := exists_nullPushout hC
    ((unitSquareEdge 1 0 1 1).map (squareTransposition ≫ cofiberShapeSquare D 0))
  obtain ⟨D', h₂, h₀⟩ := exists_rectangle (squareTransposition ≫ cofiberShapeSquare D 0)
    (squareTransposition ≫ r) (by
      refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr.symm.trans ?_))
      · exact congrArg ((squareTransposition ≫ cofiberShapeSquare D 0).app _)
          (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
            (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      · exact congrArg (r.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  refine ⟨D', isCofiberDiagram_of_isPushout ?_ ?_ ?_ ?_, h₂⟩
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) hz
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 1 0)) h₀)
    exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) hD.isZero_upper
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 0 1)) h₂).trans ?_)
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  · rw [IsPushoutDiagram, cofiberShapeSquare, h₂, isPushoutSquare_transposition_iff]
    exact hD.isPushout_right
  · rw [IsPushoutDiagram, cofiberShapeSquare, h₀, isPushoutSquare_transposition_iff]
    exact hpo

/-- The transpose of a square of suspension squares is a suspension square. -/
theorem diagramVertex_transposition_mem [Quasicategory C] {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    diagramVertex (squareTransposition ≫ s) ∈ (suspensionDiagrams C).obj (op ⦋0⦌) := by
  rw [← show ((MonoidalClosed.pre squareTransposition).app C).app _ (diagramVertex s) =
    diagramVertex (squareTransposition ≫ s) from pre_app_homVertexEquiv _ _]
  exact ((suspensionTransposition C).app _ ⟨_, h⟩).2

variable [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]

/-- Transposition of suspension squares acts on the identification with suspension by `-1`. -/
def TransposeActsByNeg (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) : Prop :=
  ∀ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hs : diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (ht : diagramVertex (squareTransposition ≫ s) ∈ (suspensionDiagrams C).obj (op ⦋0⦌)),
    ∃ (p : (hoFunctor.map (suspensionSource C)).toFunctor.obj
          (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) =
        (hoFunctor.map (suspensionSource C)).toFunctor.obj
          (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hs⟩))
      (q : (hoFunctor.map (suspensionTarget C)).toFunctor.obj
          (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hs⟩) =
        (hoFunctor.map (suspensionTarget C)).toFunctor.obj
          (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩)),
      φ.hom.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) =
        (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom p) ≫
          (-φ.hom.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hs⟩)) ≫ eqToHom q

variable [Quasicategory C] [(shiftFunctor (hoFunctor.obj C) (1 : ℤ)).Additive]

/-- **Cofibre triangles are closed under rotation.** -/
theorem isCofiberTriangle_rotate (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hφ : TransposeActsByNeg φ)
    {T : Triangle (hoFunctor.obj C)} (hT : IsCofiberTriangle φ T) :
    IsCofiberTriangle φ T.rotate := by
  obtain ⟨D, hD, ⟨i⟩⟩ := hT
  obtain ⟨D', hD', hDD'⟩ := exists_nextDiagram hC hD
  have hg := diagramVertex_transposition_mem hD'.outer_mem
  obtain ⟨m, a, b, c, d, hsrc, htgt⟩ := exists_map_transposedOuter hD hDD' hg
  obtain ⟨p, q, hsign⟩ := hφ _ hD'.outer_mem hg
  have hpt : ∀ (i : Fin 2) (j : Fin 2) (i' : Fin 3) (j' : Fin 2),
      i' = Fin.succAbove 2 i → j' = j → D'.app _ (cofiberShapeVertex i' j') =
        D.app _ (cofiberShapeVertex (Fin.succAbove 0 j) i) := fun i j i' j' hi hj => by
    subst hi hj
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex i j')) hDD').trans ?_)
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hedge₁ : ((cofiberShapeEdge 1 0 1 1).map D).edge =
      ((cofiberShapeEdge 0 0 1 0).map D').edge := by
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareEdge 0 0 1 0).edge) hDD').symm.trans ?_)
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have hedge₂ : ((cofiberShapeEdge 1 1 2 1).map D).edge =
      ((cofiberShapeEdge 1 0 1 1).map D').edge := by
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareEdge 1 0 1 1).edge) hDD').symm.trans ?_)
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have e₀ : D.app _ (cofiberShapeVertex 1 0) = D'.app _ (cofiberShapeVertex 0 0) :=
    (hpt 0 0 0 0 rfl rfl).symm
  have e₁ : D.app _ (cofiberShapeVertex 1 1) = D'.app _ (cofiberShapeVertex 1 0) :=
    (hpt 1 0 1 0 rfl rfl).symm
  have e₂ : D.app _ (cofiberShapeVertex 2 1) = D'.app _ (cofiberShapeVertex 1 1) :=
    (hpt 1 1 1 1 rfl rfl).symm
  refine ⟨D', hD', ⟨(rotate (hoFunctor.obj C)).mapIso i ≪≫ ?_⟩⟩
  refine Triangle.isoMk _ _ (eqToIso (congrArg hoObj e₀)) (eqToIso (congrArg hoObj e₁))
    ((shiftFunctor (hoFunctor.obj C) (1 : ℤ)).mapIso (eqToIso a.symm) ≪≫ φ.app hD.outer ≪≫
      eqToIso c) ?_ ?_ ?_
  · change cofiberShapeHom D 1 0 1 1 ≫ eqToHom (congrArg hoObj e₁) =
      eqToHom (congrArg hoObj e₀) ≫ cofiberShapeHom D' 0 0 1 0
    rw [cofiberShapeHom, homMk_eq_conj_of_edge_eq _ ((cofiberShapeEdge 0 0 1 0).map D')
      hedge₁ e₀ e₁]
    exact conj_eqToHom_comp _ _ _ _
  · change (hD.triangle φ).mor₃ ≫ ((shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom a.symm) ≫
        φ.hom.app hD.outer ≫ eqToHom c) =
      eqToHom (congrArg hoObj e₁) ≫ cofiberShapeHom D' 1 0 1 1
    simp only [IsCofiberDiagram.triangle, Triangle.mk_mor₃]
    exact rotate_cancel_conj (shiftFunctor (hoFunctor.obj C) (1 : ℤ)) _ _ (φ.hom.app hD.outer)
      (φ.inv.app hD.outer) _ _ _ _ _ (φ.inv_hom_id_app _) (congrArg hoObj e₂)
      (homMk_eq_conj_of_edge_eq _ ((cofiberShapeEdge 1 0 1 1).map D')
        hedge₂ e₁ e₂)
  · change (-(shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (cofiberShapeHom D 0 0 1 0)) ≫
        (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom (congrArg hoObj e₀)) =
      ((shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom a.symm) ≫ φ.hom.app hD.outer ≫
        eqToHom c) ≫ (hD'.triangle φ).mor₃
    simp only [IsCofiberDiagram.triangle, Triangle.mk_mor₃]
    exact rotate_comm_conj (shiftFunctor (hoFunctor.obj C) (1 : ℤ)) a b _ _ c d
      (φ.hom.app hD.outer) _ (φ.hom.app hD'.outer) (φ.inv.app hD'.outer) p q _ _ _
      (φ.hom_inv_id_app _)
      ((congrArg (fun k => (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map k ≫ _) hsrc.symm).trans
        ((φ.hom.naturality m).trans (congrArg (_ ≫ ·) htgt)))
      hsign

end InfinityCat
