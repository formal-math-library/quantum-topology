import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.SquarePasting
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# The map to the transposed outer square

When the left square of a cofibre diagram `D'` is the transpose of the right square of a cofibre
diagram `D`, the outer square of `D` maps to the transpose of that of `D'`: by the first map of
`D` on the first corners and by the last map of `D'` on the last corners.  The map is the
composite of the two maps through the square that the diagrams share.

## Main results

* `InfinityCat.exists_map_transposedOuter`: the map of suspension squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The cylinder from the outer square of the rectangle to its right square. -/
def outerToRightCylinder : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
    mapOfPair ⟨fun p => ![![0, 1], ![2, 2]] p.1 p.2, fun p q h => by
      have key : ∀ a a' t t' : Fin 2, a ≤ a' → t ≤ t' →
          (![![0, 1], ![2, 2]] a t : Fin 3) ≤ ![![0, 1], ![2, 2]] a' t' := by decide
      exact key _ _ _ _ h.1 h.2⟩) (fst _ _ ≫ snd _ _)

/-- The value at a vertex of the edge of a homotopy is its component. -/
theorem evalAt_app_yonedaEquiv_curry {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ C) (k : K _⦋0⦌) :
    (SSet.evalAt C k).app _ (SSet.yonedaEquiv (MonoidalClosed.curry h)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  conv_rhs => rw [← MonoidalClosed.uncurry_curry h, MonoidalClosed.uncurry_eq,
    lift_whiskerLeft_assoc, Category.id_comp]
  rw [SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- A map followed by an identity, both along equalities of their ends. -/
theorem conj_comp_id {A : Type*} [Category A] {x x' y y' z w : A} (a : x = x') (f : x' ⟶ y')
    (b : y' = y) (a' : y = z) (b' : z = w) (p : x = x') (q : y' = w) :
    (eqToHom a ≫ f ≫ eqToHom b) ≫ (eqToHom a' ≫ 𝟙 z ≫ eqToHom b') =
      eqToHom p ≫ f ≫ eqToHom q := by
  subst a' b' b
  simp

/-- An identity followed by a map, both along equalities of their ends. -/
theorem id_comp_conj {A : Type*} [Category A] {x z y x' y' w : A} (a : x = z) (b : z = y)
    (a' : y = x') (f : x' ⟶ y') (b' : y' = w) (p : x = x') (q : y' = w) :
    (eqToHom a ≫ 𝟙 z ≫ eqToHom b) ≫ (eqToHom a' ≫ f ≫ eqToHom b') =
      eqToHom p ≫ f ≫ eqToHom q := by
  subst a b a'
  simp

/-- The edge of maps of a homotopy. -/
def curryHomotopyEdge {K : SSet.{u}} {f g : K ⟶ C} (h : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : Edge (X := (ihom K).obj C) (diagramVertex f) (diagramVertex g) :=
  Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry h))
    ((InfinityCat.δ_one_yonedaEquiv _).trans ((homVertexEquiv _ C).symm.injective
      (((Monadicity.homVertexEquiv_symm_curry_app h _).trans h₀).trans
        ((homVertexEquiv _ C).symm_apply_apply f).symm)))
    ((InfinityCat.δ_zero_yonedaEquiv _).trans ((homVertexEquiv _ C).symm.injective
      (((Monadicity.homVertexEquiv_symm_curry_app h _).trans h₁).trans
        ((homVertexEquiv _ C).symm_apply_apply g).symm)))

/-- The value of the edge of a homotopy read in a rectangle is an edge of the rectangle. -/
theorem homMk_curryHomotopyEdge_map [Quasicategory C] {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1]}
    {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ φ ≫ D = f) (h₁ : ι₁ ≫ φ ≫ D = g)
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) (i : Fin 3) (j : Fin 2) (k : Fin 3) (l : Fin 2)
    (hik : i ≤ k) (hjl : j ≤ l)
    (hφ : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ φ) = (cofiberShapeEdge i j k l hik hjl).edge) :
    ∃ (a : _ = _) (b : _ = _),
      HomotopyCategory.homMk
          ((curryHomotopyEdge (φ ≫ D) h₀ h₁).map (SSet.evalAt C x)).toTruncated =
        eqToHom a ≫ cofiberShapeHom D i j k l hik hjl ≫ eqToHom b := by
  have he : ((curryHomotopyEdge (φ ≫ D) h₀ h₁).map (SSet.evalAt C x)).edge =
      ((cofiberShapeEdge i j k l hik hjl).map D).edge := by
    refine (evalAt_app_yonedaEquiv_curry (φ ≫ D) x).trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hφ]
    rfl
  exact ⟨_, _, homMk_eq_conj_of_edge_eq _ _ he
    ((Edge.src_eq _).symm.trans ((congrArg (C.δ 1) he).trans (Edge.src_eq _)))
    ((Edge.tgt_eq _).symm.trans ((congrArg (C.δ 0) he).trans (Edge.tgt_eq _)))⟩

/-- A constant edge of the rectangle has the identity class. -/
theorem cofiberShapeHom_self (D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i : Fin 3) (j : Fin 2) :
    cofiberShapeHom D i j i j le_rfl le_rfl = 𝟙 _ := by
  refine (congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e)) (Edge.ext ?_)).trans
    (HomotopyCategory.homMk_id _)
  exact (congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))).trans
      (NatTrans.naturality_apply D _ (cofiberShapeVertex i j))

variable [Quasicategory C]

/-- **The map from the outer square to the transposed outer square.** -/
theorem exists_map_transposedOuter {D D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D)
    (hDD' : cofiberShapeSquare D' 2 = squareTransposition ≫ cofiberShapeSquare D 0)
    (hmem : diagramVertex (squareTransposition ≫ cofiberShapeSquare D' 1) ∈
      (suspensionDiagrams C).obj (op ⦋0⦌)) :
    ∃ m : hD.outer ⟶ hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hmem⟩,
      ∃ (a : _ = hoObj (D.app _ (cofiberShapeVertex 0 0)))
        (b : hoObj (D.app _ (cofiberShapeVertex 1 0)) = _)
        (c : _ = hoObj (D'.app _ (cofiberShapeVertex 1 1)))
        (d : hoObj (D'.app _ (cofiberShapeVertex 2 1)) = _),
      (hoFunctor.map (suspensionSource C)).toFunctor.map m =
          eqToHom a ≫ cofiberShapeHom D 0 0 1 0 ≫ eqToHom b ∧
        (hoFunctor.map (suspensionTarget C)).toFunctor.map m =
          eqToHom c ≫ cofiberShapeHom D' 1 1 2 1 ≫ eqToHom d := by
  let R := cofiberShapeSquare D 0
  let h₁ := outerToRightCylinder ≫ D
  let h₂ := (squareTransposition ▷ Δ[1] ≫ leftCylinder) ≫ D'
  have a₀ : ι₀ ≫ h₁ = cofiberShapeSquare D 1 := by
    ext d ⟨x, y⟩
    exact congrArg (D.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
      (![![0, 1], ![2, 2]] a 0 : Fin 3) = Fin.succAbove 1 a) _) rfl)
  have a₁ : ι₁ ≫ h₁ = R := by
    ext d ⟨x, y⟩
    exact congrArg (D.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
      (![![0, 1], ![2, 2]] a 1 : Fin 3) = Fin.succAbove 0 a) _) rfl)
  have b₀ : ι₀ ≫ h₂ = R := by
    have e : R = squareTransposition ≫ cofiberShapeSquare D' 2 := by
      rw [hDD']
      ext d ⟨x, y⟩
      rfl
    rw [e]
    ext d ⟨x, y⟩
    exact congrArg (D'.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
      (![![0, 0], ![1, 2]] a 0 : Fin 3) = Fin.succAbove 2 a) _) rfl)
  have b₁ : ι₁ ≫ h₂ = squareTransposition ≫ cofiberShapeSquare D' 1 := by
    ext d ⟨x, y⟩
    exact congrArg (D'.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
      (![![0, 0], ![1, 2]] a 1 : Fin 3) = Fin.succAbove 1 a) _) rfl)
  let ε₁ := curryHomotopyEdge h₁ a₀ a₁
  let ε₂ := curryHomotopyEdge h₂ b₀ b₁
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (E := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (HomotopyCategory.homMk ε₁.toTruncated ≫ HomotopyCategory.homMk ε₂.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff ε₁ ε₂ ε).2 hε.symm
  obtain ⟨e, he⟩ := exists_map_ι_eq (C := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)})
    (x := (⟨_, hD.outer_mem⟩ : (suspensionDiagrams C : SSet.{u}) _⦋0⦌)) (y := ⟨_, hmem⟩) ε
  have hev : ∀ k, HomotopyCategory.homMk ((e.map ((suspensionDiagrams C).ι ≫
      SSet.evalAt C k))).toTruncated =
        HomotopyCategory.homMk (ε₁.map (SSet.evalAt C k)).toTruncated ≫
          HomotopyCategory.homMk (ε₂.map (SSet.evalAt C k)).toTruncated := fun k => by
    refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s.map (SSet.evalAt C k)⟩).symm
    exact congrArg (fun x : Edge _ _ => HomotopyCategory.homMk x.toTruncated)
      (Edge.ext (congrArg ((SSet.evalAt C k).app _) (congrArg Edge.edge he)))
  have p₀₀ : D.app _ (cofiberShapeVertex 1 0) = D'.app _ (cofiberShapeVertex 0 0) := by
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 0 0)) hDD').symm.trans ?_)
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have p₁₁ : D.app _ (cofiberShapeVertex 2 1) = D'.app _ (cofiberShapeVertex 1 1) := by
    refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 1 1)) hDD').symm.trans ?_)
    · exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    · exact congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  refine ⟨HomotopyCategory.homMk e.toTruncated, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg hoObj (evalAt_app_diagramVertex (cofiberShapeSquare D 1) _ |>.trans
      (congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))))
  · exact congrArg hoObj (p₀₀.trans (evalAt_app_diagramVertex
      (squareTransposition ≫ cofiberShapeSquare D' 1) _ |>.trans
      (congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))).symm)
  · exact congrArg hoObj ((evalAt_app_diagramVertex (cofiberShapeSquare D 1) _ |>.trans
      (congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))).trans p₁₁)
  · exact congrArg hoObj (evalAt_app_diagramVertex
      (squareTransposition ≫ cofiberShapeSquare D' 1) _ |>.trans
      (congrArg (D'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))).symm
  · refine (hev (unitSquareVertex 0 0)).trans ?_
    obtain ⟨a, b, e₁⟩ := homMk_curryHomotopyEdge_map a₀ a₁ (unitSquareVertex 0 0) 0 0 1 0
      (by decide) (by decide) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    obtain ⟨a', b', e₂⟩ := homMk_curryHomotopyEdge_map (D := D')
      (φ := squareTransposition ▷ Δ[1] ≫ leftCylinder) b₀ b₁ (unitSquareVertex 0 0) 0 0 0 0
      le_rfl le_rfl (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    rw [e₁, e₂, cofiberShapeHom_self]
    exact conj_comp_id _ _ _ _ _ _ _
  · refine (hev (unitSquareVertex 1 1)).trans ?_
    obtain ⟨a, b, e₁⟩ := homMk_curryHomotopyEdge_map a₀ a₁ (unitSquareVertex 1 1) 2 1 2 1
      le_rfl le_rfl (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    obtain ⟨a', b', e₂⟩ := homMk_curryHomotopyEdge_map (D := D')
      (φ := squareTransposition ▷ Δ[1] ≫ leftCylinder) b₀ b₁ (unitSquareVertex 1 1) 1 1 2 1
      (by decide) (by decide) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    rw [e₁, e₂, cofiberShapeHom_self]
    exact id_comp_conj _ _ _ _ _ _ _

end InfinityCat
