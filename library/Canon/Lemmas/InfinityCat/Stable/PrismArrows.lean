import Canon.Lemmas.InfinityCat.Stable.PrismClasses

/-!
# Maps of arrows of the prism

Two arrows of the prism, the first below the second, span a map of arrows.  For a map `H` of the
prism to `C` its images compose, and their values at the ends are classes of `H`.

## Main definitions and results

* `InfinityCat.prismPair`: an arrow given by two points.
* `InfinityCat.arrowsMap`: the image of a map of arrows.
* `InfinityCat.isPrismClass_map_arrowsMap`: its ends are classes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The arrow between two comparable points of the prism. -/
def prismPair (P Q : Fin 3 × Fin 2 × Fin 2) (h : P ≤ Q := by decide) :
    Fin 2 →o Fin 3 × Fin 2 × Fin 2 where
  toFun := ![P, Q]
  monotone' a b hab := by
    fin_cases a <;> fin_cases b
    exacts [le_rfl, h, absurd hab (by decide), le_rfl]

/-- The edge between two comparable points of the prism. -/
def prismEdge {P Q : Fin 3 × Fin 2 × Fin 2} (h : P ≤ Q) :
    Edge (prismPoint.{u} P) (prismPoint Q) :=
  Edge.mk (prismSimplex (prismPair P Q h))
    (Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    (Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

variable {v w r : Fin 2 →o Fin 3 × Fin 2 × Fin 2}

/-- The square of two arrows of the prism, the second coordinate being the time. -/
def prismSquareFun (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    Fin 2 × Fin 2 →o Fin 3 × Fin 2 × Fin 2 where
  toFun p := ![v, w] p.2 p.1
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    fin_cases b <;> fin_cases b'
    · exact v.monotone ha
    · refine (v.monotone ha).trans ?_
      fin_cases a'
      exacts [h₀, h₁]
    · exact absurd (show (1 : Fin 2) ≤ 0 from hb) (by decide)
    · exact w.monotone ha

/-- The map of the square to the prism. -/
def prismSquare (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ rectanglePrism.{u} :=
  lift (lift (mapOfPair ⟨fun p => (prismSquareFun h₀ h₁ p).1,
      fun _ _ h => ((prismSquareFun h₀ h₁).monotone h).1⟩)
    (mapOfPair ⟨fun p => (prismSquareFun h₀ h₁ p).2.1,
      fun _ _ h => ((prismSquareFun h₀ h₁).monotone h).2.1⟩))
    (mapOfPair ⟨fun p => (prismSquareFun h₀ h₁ p).2.2,
      fun _ _ h => ((prismSquareFun h₀ h₁).monotone h).2.2⟩)

/-- A map from the interval to the prism given by two points is their arrow. -/
theorem eq_yonedaEquiv_symm_prismSimplex {f : (Δ[1] : SSet.{u}) ⟶ rectanglePrism.{u}}
    (v : Fin 2 →o Fin 3 × Fin 2 × Fin 2)
    (h : ∀ i : Fin 2, f.app _ (stdSimplex.obj₀Equiv.symm i) = prismPoint (v i)) :
    f = SSet.yonedaEquiv.symm (prismSimplex v) := by
  refine rectanglePrism_hom_ext fun x => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [h]
  exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The sides of the square at the two times. -/
theorem lift_const_prismSquare (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) (t : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ prismSquare.{u} h₀ h₁ =
      SSet.yonedaEquiv.symm (prismSimplex (![v, w] t)) :=
  eq_yonedaEquiv_symm_prismSimplex _ fun i =>
    Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The sides of the square at the two ends. -/
theorem lift_const_prismSquare_end (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) (i : Fin 2)
    (h : v i ≤ w i) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ prismSquare.{u} h₀ h₁ =
      SSet.yonedaEquiv.symm (prismEdge h).edge :=
  eq_yonedaEquiv_symm_prismSimplex _ fun t => by
    fin_cases t <;>
      exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The map of arrows between two arrows of the prism. -/
def prismArrowEdge (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    Edge (prismArrow.{u} v) (prismArrow w) :=
  curryHomotopyEdge (prismSquare h₀ h₁) (lift_const_prismSquare h₀ h₁ 0)
    (lift_const_prismSquare h₀ h₁ 1)

variable {C : SSet.{u}} (H : rectanglePrism.{u} ⟶ C)

/-- The image of an arrow of the prism. -/
def arrowsObj (v : Fin 2 →o Fin 3 × Fin 2 × Fin 2) : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  ((ihom (Δ[1] : SSet.{u})).map H).app _ (prismArrow v)

/-- The image of a map of arrows of the prism, as an edge. -/
def arrowsEdge (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) : Edge (arrowsObj H v) (arrowsObj H w) :=
  (prismArrowEdge h₀ h₁).map _

/-- The simplex of the image of a map of arrows. -/
theorem arrowsEdge_edge (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    (arrowsEdge H h₀ h₁).edge =
      SSet.yonedaEquiv (MonoidalClosed.curry (prismSquare h₀ h₁ ≫ H)) := by
  rw [MonoidalClosed.curry_natural_right, SSet.yonedaEquiv_comp]
  rfl

/-- The image of an arrow is the arrow followed by the map. -/
theorem homOfVertex_arrowsObj (v : Fin 2 →o Fin 3 × Fin 2 × Fin 2) :
    homOfVertex (arrowsObj H v) = SSet.yonedaEquiv.symm (prismSimplex v) ≫ H := by
  change (homVertexEquiv (Δ[1] : SSet.{u}) C).symm (arrowsObj H v) = _
  exact (Equiv.symm_apply_eq _).2 rfl

/-- The image of a map of arrows. -/
def arrowsMap (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    hoObj (arrowsObj H v) ⟶ hoObj (arrowsObj H w) :=
  HomotopyCategory.homMk (arrowsEdge H h₀ h₁).toTruncated

variable [Quasicategory C]

omit [Quasicategory C] in
/-- The images of maps of arrows compose. -/
theorem arrowsMap_comp (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) (k₀ : w 0 ≤ r 0) (k₁ : w 1 ≤ r 1) :
    arrowsMap H h₀ h₁ ≫ arrowsMap H k₀ k₁ = arrowsMap H (h₀.trans k₀) (h₁.trans k₁) := by
  refine ((hoFunctor.map ((ihom (Δ[1] : SSet.{u})).map H)).toFunctor.map_comp
    (HomotopyCategory.homMk (prismArrowEdge h₀ h₁).toTruncated)
    (HomotopyCategory.homMk (prismArrowEdge k₀ k₁).toTruncated)).symm.trans ?_
  exact congrArg (fun m => (hoFunctor.map ((ihom (Δ[1] : SSet.{u})).map H)).toFunctor.map m)
    (@Subsingleton.elim _ (subsingleton_hom_prismArrows _ _) _
      (HomotopyCategory.homMk (prismArrowEdge (h₀.trans k₀) (h₁.trans k₁)).toTruncated))

omit [Quasicategory C] in
/-- A map on arrows that reads an end sends maps of arrows to classes of the ends. -/
theorem isPrismClass_map_arrowsMap {R : (ihom (Δ[1] : SSet.{u})).obj C ⟶ C} {i : Fin 2}
    (hR : R = arrowEnd C i) (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    IsPrismClass H (prismPoint (v i)) (prismPoint (w i))
      (HomotopyCategory.homMk ((arrowsEdge H h₀ h₁).map R).toTruncated) := by
  have h : v i ≤ w i := by
    fin_cases i
    exacts [h₀, h₁]
  refine isPrismClass_of_edge _ (prismEdge h) ?_
  rw [Edge.map_edge, arrowsEdge_edge, hR]
  refine (evalAt_app_yonedaEquiv_curry _ _).trans ?_
  rw [← Category.assoc, lift_const_prismSquare_end h₀ h₁ i h, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

end InfinityCat
