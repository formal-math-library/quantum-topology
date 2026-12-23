import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Stable.CofibreMaps
import Canon.Lemmas.InfinityCat.Stable.RotationSquare
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Tower
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquarePasting
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Cofibres of arrows and pushout squares

A section `s` of the restriction of cofibre diagrams to their first arrows sends an arrow
`X ⟶ Y` to the arrow `0 ⟶ P` below it in its cofibre diagram, naturally, the comparison map
being the left square.  A map of arrows given by a pushout square is invertible on cofibres.

## Main definitions and results

* `InfinityCat.bottomArrow s`, `InfinityCat.arrowShift s`: the arrow below and the comparison.
* `InfinityCat.isInvertibleEdge_component_of_span`: maps of pushout squares on their corners.
* `InfinityCat.isInvertibleEdge_cofibre_of_isPushout`: pushout squares are invertible on cofibres.
* `InfinityCat.isPushoutDiagram_connectingSquare`: the square between arrow and cofibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The arrow below the first one in the rectangle. -/
def bottomEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.δ (2 : Fin 3)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- The homotopy of the first arrow of the rectangle to the one below it. -/
def leftSquareIncl : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  stdSimplex.δ (2 : Fin 3) ▷ Δ[1]

/-- The arrow below an arrow in its cofibre diagram. -/
def bottomArrow (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  s ≫ (cofibreDiagrams C).ι ≫ (MonoidalClosed.pre bottomEdge).app C

/-- The comparison of an arrow with the one below it, as a homotopy. -/
def arrowShift (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})) :
    (ihom (Δ[1] : SSet.{u})).obj C ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  MonoidalClosed.curry (lift (Δ[1] ◁ snd _ _ ≫ leftSquareIncl)
    (snd _ _ ≫ fst _ _ ≫ s ≫ (cofibreDiagrams C).ι) ≫ (ihom.ev _).app C)

variable {s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})}

/-- The section keeps the starts of arrows. -/
theorem section_corner_zero (hs : s ≫ firstArrow C = 𝟙 _) :
    s ≫ rectangleCorner C 0 0 = arrowEnd C 0 := by
  have h := congrArg (· ≫ arrowEnd C 0) hs
  simp only [Category.id_comp, firstArrow, Category.assoc] at h
  refine Eq.trans ?_ h
  refine congrArg (fun φ => s ≫ (cofibreDiagrams C).ι ≫ φ) ?_
  refine Eq.trans ?_ (pre_comp_evalAt topLeftEdge (stdSimplex.obj₀Equiv.symm 0)).symm
  exact congrArg (SSet.evalAt C) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The section keeps the ends of arrows. -/
theorem section_corner_one (hs : s ≫ firstArrow C = 𝟙 _) :
    s ≫ rectangleCorner C 1 0 = arrowEnd C 1 := by
  have h := congrArg (· ≫ arrowEnd C 1) hs
  simp only [Category.id_comp, firstArrow, Category.assoc] at h
  refine Eq.trans ?_ h
  refine congrArg (fun φ => s ≫ (cofibreDiagrams C).ι ≫ φ) ?_
  refine Eq.trans ?_ (pre_comp_evalAt topLeftEdge (stdSimplex.obj₀Equiv.symm 1)).symm
  exact congrArg (SSet.evalAt C) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The arrow below starts at the lower left corner. -/
theorem bottomArrow_start :
    bottomArrow s ≫ arrowEnd C 0 = s ≫ rectangleCorner C 0 1 := by
  rw [bottomArrow, Category.assoc, Category.assoc]
  refine congrArg (fun φ => s ≫ (cofibreDiagrams C).ι ≫ φ) ?_
  refine (pre_comp_evalAt bottomEdge (stdSimplex.obj₀Equiv.symm 0)).trans ?_
  exact congrArg (SSet.evalAt C) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The arrow below ends at the cofibre. -/
theorem bottomArrow_end :
    bottomArrow s ≫ arrowEnd C 1 = s ≫ rectangleCorner C 1 1 := by
  rw [bottomArrow, Category.assoc, Category.assoc]
  refine congrArg (fun φ => s ≫ (cofibreDiagrams C).ι ≫ φ) ?_
  refine (pre_comp_evalAt bottomEdge (stdSimplex.obj₀Equiv.symm 1)).trans ?_
  exact congrArg (SSet.evalAt C) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The comparison starts at the arrow. -/
theorem ι₀_arrowShift (hs : s ≫ firstArrow C = 𝟙 _) : ι₀ ≫ arrowShift s = 𝟙 _ := by
  rw [arrowShift, ← MonoidalClosed.curry_natural_left]
  refine (congrArg MonoidalClosed.curry ?_).trans ((MonoidalClosed.curry_uncurry _).trans hs)
  rw [firstArrow, ← Category.assoc s, uncurry_comp_pre, MonoidalClosed.uncurry_eq,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (ihom.ev _).app C) (CartesianMonoidalCategory.hom_ext _ _
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl))

/-- The comparison ends at the arrow below. -/
theorem ι₁_arrowShift : ι₁ ≫ arrowShift s = bottomArrow s := by
  rw [arrowShift, ← MonoidalClosed.curry_natural_left]
  refine (congrArg MonoidalClosed.curry ?_).trans (MonoidalClosed.curry_uncurry _)
  rw [bottomArrow, ← Category.assoc s, uncurry_comp_pre, MonoidalClosed.uncurry_eq,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (ihom.ev _).app C) (CartesianMonoidalCategory.hom_ext _ _
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl))

variable [Quasicategory C]

/-- A vertex is one of the corners of the square. -/
theorem eq_unitSquareVertex (k : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    k = unitSquareVertex (stdSimplex.asOrderHom k.1 0) (stdSimplex.asOrderHom k.2 0) :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

omit [Quasicategory C] in
/-- An edge whose simplex is invertible has an inverse structure. -/
theorem nonempty_invStruct_of_edge {x y : C _⦋0⦌} (e : Edge x y)
    (h : C.IsInvertibleEdge e.edge) : Nonempty e.InvStruct := by
  obtain ⟨I⟩ := h
  exact ⟨I.ofEq rfl⟩

/-- A map between initial extensions of a part is invertible at every vertex when it is at the
vertices of that part. -/
theorem isInvertibleEdge_component_of_isInitialExtension {K : SSet.{u}} (S : K.Subcomplex)
    (E : K ⊗ Δ[1] ⟶ C) (h₀ : IsInitialExtension S.ι (ι₀ ≫ E))
    (h₁ : IsInitialExtension S.ι (ι₁ ≫ E))
    (hE : ∀ k : (S : SSet.{u}) _⦋0⦌,
      C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k.1) (𝟙 _) ≫ E))) (k : K _⦋0⦌) :
    C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ E)) := by
  have hπ : ((ihom (S : SSet.{u})).obj C).IsInvertibleEdge
      ((curryHomotopyEdge E rfl rfl).map ((MonoidalClosed.pre S.ι).app C)).edge :=
    isInvertibleEdge_of_components _ fun l => by
      have hl : (SSet.evalAt C l).app _
          ((curryHomotopyEdge E rfl rfl).map ((MonoidalClosed.pre S.ι).app C)).edge =
            SSet.yonedaEquiv (lift (SSet.const l.1) (𝟙 _) ≫ E) := by
        rw [Edge.map_edge, ← NatTrans.comp_app_apply, pre_comp_evalAt]
        exact evalAt_app_yonedaEquiv_curry E l.1
      rw [hl]
      exact hE l
  obtain ⟨I⟩ := nonempty_invStruct_of_edge _ hπ
  obtain ⟨J⟩ := nonempty_invStruct_of_edge _
    (IsInitialOver.isInvertibleEdge h₀ h₁ (curryHomotopyEdge E rfl rfl) I)
  exact ⟨(J.map (SSet.evalAt C k)).ofEq (evalAt_app_yonedaEquiv_curry E k)⟩

/-- A map of pushout squares that is invertible on the span is invertible on the last corners. -/
theorem isInvertibleEdge_component_of_span (E : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (h₀ : IsPushoutDiagram (ι₀ ≫ E)) (h₁ : IsPushoutDiagram (ι₁ ≫ E))
    (hE : ∀ a b : Fin 2, ¬(a = 1 ∧ b = 1) →
      C.IsInvertibleEdge
        (SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex a b)) (𝟙 _) ≫ E))) :
    C.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _) ≫ E)) :=
  isInvertibleEdge_component_of_isInitialExtension squareSpan E
    (isInitialExtension_squareSpan_of_isPushoutSquare _ h₀)
    (isInitialExtension_squareSpan_of_isPushoutSquare _ h₁) (fun k => by
      rw [eq_unitSquareVertex k.1]
      refine hE _ _ fun h => ?_
      rcases k.2 with h' | h'
      · exact absurd ((h' 0).symm.trans h.1) (by decide)
      · exact absurd ((h' 0).symm.trans h.2) (by decide)) _

/-- An arrow between zero objects is invertible. -/
theorem isInvertibleEdge_of_isZeroVertex (h : (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : IsZeroVertex C (h.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : IsZeroVertex C (h.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    C.IsInvertibleEdge (SSet.yonedaEquiv h) := by
  obtain ⟨I⟩ := (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial h₀.1)
    (isStronglyInitial_of_isHomInitial h₁.1) (edgeOfHom h)).nonempty_invStruct
  exact ⟨I.ofEq rfl⟩

omit [Quasicategory C] in
/-- A constant arrow is invertible. -/
theorem isInvertibleEdge_const (v : C _⦋0⦌) :
    C.IsInvertibleEdge (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ C)) :=
  isInvertibleEdge_map_const v

omit [Quasicategory C] in
/-- The end of a family of cofibre diagrams is a cofibre diagram. -/
theorem isCofiberDiagram_uncurry (g : (Δ[1] : SSet.{u}) ⟶ (cofibreDiagrams C : SSet.{u}))
    (i : Fin 2) : IsCofiberDiagram (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)) := by
  have h := isCofiberDiagram_of_mem (g.app _ (stdSimplex.obj₀Equiv.symm i))
  rwa [show homOfVertex (g.app _ (stdSimplex.obj₀Equiv.symm i)).1 =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι) from
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (cofibreDiagrams C).ι) _] at h

/-- The cube with times `τ (a, b, t)` over the left square of the rectangle. -/
def leftCubeMap (τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1]) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (fst _ _ ≫ leftSquareIncl) τ

/-- The component at a corner of a cube over the left square, between zero objects when the
corner is the lower left one. -/
theorem isInvertibleEdge_lowerLeft {g : (Δ[1] : SSet.{u}) ⟶ (cofibreDiagrams C : SSet.{u})}
    (τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1]) :
    C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex 0 1)) (𝟙 _) ≫
      leftCubeMap τ ≫ MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι))) := by
  have hz : ∀ j : Fin 2, IsZeroVertex C ((MonoidalClosed.uncurry
      (g ≫ (cofibreDiagrams C).ι)).app _ (cofiberShapeVertex 0 1, stdSimplex.obj₀Equiv.symm j)) :=
    fun j => by
      refine Eq.mpr (congrArg (IsZeroVertex C) ?_) (isCofiberDiagram_uncurry g j).isZero_lower
      exact congrArg ((MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)).app _)
        (Prod.ext rfl
        (const_app_vertex (stdSimplex.obj₀Equiv.symm j) (cofiberShapeVertex.{u} 0 1)).symm)
  refine isInvertibleEdge_of_isZeroVertex _ ?_ ?_
  all_goals
    obtain ⟨j, hj⟩ : ∃ j, stdSimplex.obj₀Equiv.symm j = τ.app (op ⦋0⦌)
        (unitSquareVertex 0 1, _) := stdSimplex.obj₀Equiv.symm.surjective _
    refine Eq.mpr (congrArg (IsZeroVertex C) ?_) (hz j)
    refine congrArg ((MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)).app _)
      (Prod.ext ?_ ?_)
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    · refine Eq.trans ?_ hj.symm
      exact congrArg (τ.app _) (Prod.ext
        (const_app_vertex (X := (Δ[1] : SSet.{u})) (unitSquareVertex.{u} 0 1) _) rfl)

/-- **A pushout square of arrows is invertible on cofibres.** -/
theorem isInvertibleEdge_cofibre_of_isPushout
    (g : (Δ[1] : SSet.{u}) ⟶ (cofibreDiagrams C : SSet.{u}))
    (hS : IsPushoutDiagram
      (topLeftEdge ▷ Δ[1] ≫ MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι))) :
    C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const (cofiberShapeVertex 1 1)) (𝟙 _) ≫
      MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι))) := by
  let H := MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)
  let τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] :=
    lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ squareMin
  let R : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (lift (snd _ _ ≫ stdSimplex.δ (2 : Fin 3)) (fst _ _ ≫ stdSimplex.σ (0 : Fin 2)))
      (fst _ _ ≫ stdSimplex.σ (1 : Fin 2)) ≫ H
  have hcorner : lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _) ≫ leftCubeMap τ =
      lift (SSet.const (cofiberShapeVertex.{u} 1 1)) (𝟙 _) := by
    ext d t <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : (2 : Fin 3).succAbove (1 : Fin 2) = 1)
    · rfl
    · exact min_eq_right (Fin.le_last _)
  have hl : stdSimplex.δ 2 ▷ Δ[1] ≫ R = squareTransposition ≫ topLeftEdge ▷ Δ[1] ≫ H := by
    simp only [R, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · rfl
    · exact (by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((2 : Fin 3).succAbove a) = 0) _
    · exact (by decide : ∀ a : Fin 2, (1 : Fin 2).predAbove ((2 : Fin 3).succAbove a) = a) _
  have hr : stdSimplex.δ 0 ▷ Δ[1] ≫ R = squareTransposition ≫
      cofiberShapeSquare (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H) 2 := by
    simp only [R, cofiberShapeSquare, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · rfl
    · exact (by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((0 : Fin 3).succAbove a) = a) _
    · exact (by decide : ∀ a : Fin 2, (1 : Fin 2).predAbove ((0 : Fin 3).succAbove a) = 1) _
  have ho : stdSimplex.δ 1 ▷ Δ[1] ≫ R = squareTransposition ≫ ι₁ ≫ leftCubeMap τ ≫ H := by
    simp only [R, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · rfl
    · exact (by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((1 : Fin 3).succAbove a) = a) _
    · exact ((by decide : ∀ a : Fin 2, (1 : Fin 2).predAbove ((1 : Fin 3).succAbove a) = a) _).trans
        (min_eq_left (Fin.le_last _)).symm
  have h₁ : IsPushoutDiagram (ι₁ ≫ leftCubeMap τ ≫ H) := by
    have h := isPushoutSquare_outer (D := R) (by
      rw [hl, isPushoutSquare_transposition_iff]; exact hS) (by
      rw [hr, isPushoutSquare_transposition_iff]
      exact (isCofiberDiagram_uncurry g 1).isPushout_left)
    rwa [ho, isPushoutSquare_transposition_iff] at h
  have h₀ : IsPushoutDiagram (ι₀ ≫ leftCubeMap τ ≫ H) := by
    have e : ι₀ ≫ leftCubeMap τ ≫ H =
        cofiberShapeSquare (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H) 2 := by
      simp only [cofiberShapeSquare, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · rfl
      · rfl
      · exact min_eq_right (Fin.zero_le _)
    rw [e]
    exact (isCofiberDiagram_uncurry g 0).isPushout_left
  have h := isInvertibleEdge_component_of_span (leftCubeMap τ ≫ H) h₀ h₁ fun a b hab => by
    obtain rfl | rfl : b = 0 ∨ b = 1 := (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b
    · have e : lift (SSet.const (unitSquareVertex a 0)) (𝟙 _) ≫ leftCubeMap τ =
          SSet.const (((stdSimplex.δ.{u} (2 : Fin 3) ▷ Δ[1]).app _ (unitSquareVertex a 0),
            stdSimplex.obj₀Equiv.symm 0) :
              (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) _⦋0⦌) := by
        ext d t <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
        · rfl
        · rfl
        · exact min_eq_left (Fin.zero_le _)
      rw [reassoc_of% e]
      exact (congrArg (fun φ => C.IsInvertibleEdge (SSet.yonedaEquiv φ)) (const_comp _ H)).mpr
        (isInvertibleEdge_const _)
    · obtain rfl : a = 0 := (by decide : ∀ a : Fin 2, ¬(a = 1 ∧ (1 : Fin 2) = 1) → a = 0) a hab
      exact isInvertibleEdge_lowerLeft τ
  rwa [reassoc_of% hcorner] at h

/-- The square below a map of arrows with constant starts: the first arrow of the second diagram
to the cofibres. -/
def connectingSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd _ _)) (fst _ _)

/-- **The connecting square is a pushout** when the starts of the arrows are equivalent. -/
theorem isPushoutDiagram_connectingSquare
    (g : (Δ[1] : SSet.{u}) ⟶ (cofibreDiagrams C : SSet.{u}))
    (hdeg : C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const (cofiberShapeVertex 0 0)) (𝟙 _) ≫
      MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)))) :
    IsPushoutDiagram (connectingSquare ≫ MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)) := by
  let H := MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)
  let τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ squareMax
  let E := leftCubeMap τ ≫ H
  let R : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) (snd _ _))
      (fst _ _ ≫ stdSimplex.σ (0 : Fin 2)) ≫ H
  have hl : stdSimplex.δ 2 ▷ Δ[1] ≫ R =
      cofiberShapeSquare (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H) 2 := by
    simp only [R, cofiberShapeSquare, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact congrArg ((2 : Fin 3).succAbove ·) ((by decide : ∀ a : Fin 2,
        (1 : Fin 2).predAbove ((2 : Fin 3).succAbove a) = a) _)
    · exact Eq.trans (b := b) rfl rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((2 : Fin 3).succAbove a) = 0) _
  have hr : stdSimplex.δ 0 ▷ Δ[1] ≫ R = connectingSquare ≫ H := by
    simp only [R, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (by decide : ∀ a : Fin 2,
        (2 : Fin 3).succAbove ((1 : Fin 2).predAbove ((0 : Fin 3).succAbove a)) = 1) _
    · exact Eq.trans (b := b) rfl rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((0 : Fin 3).succAbove a) = a) _
  have ho : stdSimplex.δ 1 ▷ Δ[1] ≫ R = ι₀ ≫ E := by
    simp only [R, E, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext d ⟨a, b⟩
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact congrArg ((2 : Fin 3).succAbove ·) ((by decide : ∀ a : Fin 2,
        (1 : Fin 2).predAbove ((1 : Fin 3).succAbove a) = a) _)
    · exact Eq.trans (b := b) rfl rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact ((by decide : ∀ a : Fin 2, (0 : Fin 2).predAbove ((1 : Fin 3).succAbove a) = a) _).trans
        (max_eq_left (Fin.zero_le _)).symm
  have h₁ : IsPushoutDiagram (ι₁ ≫ E) := by
    have e : ι₁ ≫ E =
        cofiberShapeSquare (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H) 2 := by
      simp only [E, cofiberShapeSquare, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · rfl
      · rfl
      · exact max_eq_right (Fin.le_last _)
    rw [e]
    exact (isCofiberDiagram_uncurry g 1).isPushout_left
  have he : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge
      (curryHomotopyEdge E rfl rfl).edge :=
    isInvertibleEdge_of_components _ fun k => by
      rw [show (curryHomotopyEdge E rfl rfl).edge =
          SSet.yonedaEquiv (MonoidalClosed.curry E) from rfl,
        evalAt_app_yonedaEquiv_curry, eq_unitSquareVertex k]
      generalize stdSimplex.asOrderHom k.1 0 = a
      generalize stdSimplex.asOrderHom k.2 0 = b
      obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a
      · obtain rfl | rfl : b = 0 ∨ b = 1 := (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b
        · have e : lift (SSet.const (unitSquareVertex 0 0)) (𝟙 _) ≫ leftCubeMap τ =
              lift (SSet.const (cofiberShapeVertex.{u} 0 0)) (𝟙 _) := by
            ext d t <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
            · rfl
            · rfl
            · exact max_eq_right (Fin.zero_le _)
          simp only [E, reassoc_of% e]
          exact hdeg
        · exact isInvertibleEdge_lowerLeft τ
      · have e : lift (SSet.const (unitSquareVertex 1 b)) (𝟙 _) ≫ leftCubeMap τ =
            SSet.const (((stdSimplex.δ.{u} (2 : Fin 3) ▷ Δ[1]).app _ (unitSquareVertex 1 b),
              stdSimplex.obj₀Equiv.symm 1) :
                (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) _⦋0⦌) := by
          ext d t <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
          · rfl
          · rfl
          · exact max_eq_left (Fin.le_last _)
        simp only [E, reassoc_of% e]
        exact (congrArg (fun φ => C.IsInvertibleEdge (SSet.yonedaEquiv φ)) (const_comp _ H)).mpr
          (isInvertibleEdge_const _)
  have h₀ := isPushoutSquare_of_invertible (curryHomotopyEdge E rfl rfl) he h₁
  have h := isPushoutSquare_right (D := R) (by
    rw [hl]; exact (isCofiberDiagram_uncurry g 0).isPushout_left) (by rw [ho]; exact h₀)
  rwa [hr] at h

end InfinityCat
