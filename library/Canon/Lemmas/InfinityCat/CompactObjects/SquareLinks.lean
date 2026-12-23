import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles

/-!
# Squares with a given side and paths with a given end

Let `φ : a ⟶ y` be an edge of a quasicategory and `e` a family of edges into `y`.  Two kinds of
families of squares join them: squares with sides `φ` and `e` whose far side is constant at `y`
(maps `g ⟶ π k` in the slice over `y`), and squares with sides constant at `a` and `e` whose far
side is `φ` (paths of arrows out of `a` ending at `φ`).  They differ by a tetrahedron, and each
kind extends to the other, relative to a simplicial subset.

## Main definitions and results

* `InfinityCat.IsSliceSquare`, `InfinityCat.IsPathSquare`, `InfinityCat.AreLinked`.
* `InfinityCat.exists_pathSquare_of_sliceSquare`, `InfinityCat.exists_sliceSquare_of_pathSquare`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T C : SSet.{u}} (φ : Δ[1] ⟶ C) (e : T ⊗ Δ[1] ⟶ C)

/-- A family of squares with sides `φ` and `e` and constant far side; the second coordinate is
that of `φ` and `e`. -/
structure IsSliceSquare (S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : Prop where
  side₀ : ι₀ ▷ Δ[1] ≫ S = snd _ _ ≫ φ
  side₁ : ι₁ ▷ Δ[1] ≫ S = e
  far : ι₁ ≫ S = const (φ.app _ (stdSimplex.obj₀Equiv.symm 1))

/-- A family of squares with a constant side, the side `e` and far side `φ`; the first coordinate
is that of `e`. -/
structure IsPathSquare (W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : Prop where
  side₀ : ι₀ ≫ W = const (φ.app _ (stdSimplex.obj₀Equiv.symm 0))
  side₁ : ι₁ ≫ W = e
  far : ι₁ ▷ Δ[1] ≫ W = snd _ _ ≫ φ

/-- A slice square and a path square differ by a family of tetrahedra with two faces degenerate
on `φ`. -/
def AreLinked (S W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : Prop :=
  lowerTriangle T ≫ S = upperTriangle T ≫ W ∧
    ∃ τ : T ⊗ Δ[3] ⟶ C, T ◁ stdSimplex.δ 1 ≫ τ = upperTriangle T ≫ S ∧
      T ◁ stdSimplex.δ 2 ≫ τ = lowerTriangle T ≫ W ∧
      ∀ d t (w : (Δ[3] : SSet.{u}).obj d), w ∈ tetrahedronSides.obj d →
        τ.app d (t, w) = φ.app d (tetrahedronEdge.app d w)

variable {φ e}

/-- The two triangles of a square have the same diagonal. -/
theorem triangle_diag (T : SSet.{u}) :
    T ◁ stdSimplex.δ 1 ≫ lowerTriangle T = T ◁ stdSimplex.δ 1 ≫ upperTriangle T := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨t, x⟩
  have h₁ : ∀ a : Fin 2, Fin.predAbove (0 : Fin 2) (Fin.succAbove (1 : Fin 3) a) = a := by decide
  have h₂ : ∀ a : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove (1 : Fin 3) a) = a := by decide
  change (((t, (stdSimplex.map (SimplexCategory.σ 1)).app d ((stdSimplex.δ (1 : Fin 3)).app d x)),
      (stdSimplex.map (SimplexCategory.σ 0)).app d ((stdSimplex.δ (1 : Fin 3)).app d x)) :
        ((T ⊗ Δ[1]) ⊗ Δ[1]).obj d) =
    ((t, (stdSimplex.map (SimplexCategory.σ 0)).app d ((stdSimplex.δ (1 : Fin 3)).app d x)),
      (stdSimplex.map (SimplexCategory.σ 1)).app d ((stdSimplex.δ (1 : Fin 3)).app d x))
  exact Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
    (h₂ (SSet.stdSimplex.asOrderHom x i)).trans (h₁ (SSet.stdSimplex.asOrderHom x i)).symm))
    (SSet.stdSimplex.ext _ _ fun i =>
    (h₁ (SSet.stdSimplex.asOrderHom x i)).trans (h₂ (SSet.stdSimplex.asOrderHom x i)).symm)

/-- A map at a constant simplex of the interval. -/
theorem app_endSimplex (ψ : Δ[1] ⟶ C) (d : SimplexCategoryᵒᵖ) (i : Fin 2) (t : T.obj d) :
    ψ.app d (endSimplex d i) =
      (const (ψ.app _ (stdSimplex.obj₀Equiv.symm i)) : T ⟶ C).app d t :=
  NatTrans.naturality_apply ψ _ _

/-- The restriction of linked squares is linked. -/
theorem AreLinked.restrict {T' : SSet.{u}} {S W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h : AreLinked φ S W) (j : T' ⟶ T) :
    AreLinked φ ((j ▷ _) ▷ _ ≫ S) ((j ▷ _) ▷ _ ≫ W) := by
  obtain ⟨h₁, τ, h₂, h₃, h₄⟩ := h
  exact ⟨congrArg (j ▷ Δ[2] ≫ ·) h₁, j ▷ Δ[3] ≫ τ, congrArg (j ▷ Δ[2] ≫ ·) h₂,
    congrArg (j ▷ Δ[2] ≫ ·) h₃, fun d t w hw => h₄ d (j.app d t) w hw⟩

/-- The values of a slice square on its sides. -/
theorem IsSliceSquare.values {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hS : IsSliceSquare φ e S)
    (d : SimplexCategoryᵒᵖ) (t : T.obj d) (x : (Δ[1] : SSet.{u}).obj d) :
    S.app d ((t, endSimplex d 0), x) = φ.app d x ∧
      S.app d ((t, endSimplex d 1), x) = e.app d (t, x) ∧
      S.app d ((t, x), endSimplex d 1) = φ.app d (endSimplex d 1) :=
  ⟨congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hS.side₀,
    congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hS.side₁,
    (congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hS.far).trans
      (app_endSimplex φ d 1 (T := T ⊗ Δ[1]) (t, x)).symm⟩

/-- The values of a path square on its sides. -/
theorem IsPathSquare.values {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hW : IsPathSquare φ e W)
    (d : SimplexCategoryᵒᵖ) (t : T.obj d) (x : (Δ[1] : SSet.{u}).obj d) :
    W.app d ((t, x), endSimplex d 0) = φ.app d (endSimplex d 0) ∧
      W.app d ((t, x), endSimplex d 1) = e.app d (t, x) ∧
      W.app d ((t, endSimplex d 1), x) = φ.app d x :=
  ⟨(congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hW.side₀).trans
      (app_endSimplex φ d 0 (T := T ⊗ Δ[1]) (t, x)).symm,
    congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hW.side₁,
    congrArg (fun ψ : T ⊗ Δ[1] ⟶ C => ψ.app d (t, x)) hW.far⟩

/-- The upper triangle of a slice square fits a tetrahedron opposite to its vertex `1`. -/
theorem IsSliceSquare.triangle_sides {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hS : IsSliceSquare φ e S)
    (d : SimplexCategoryᵒᵖ) (t : T.obj d) (w : (Δ[3] : SSet.{u}).obj d)
    (hw : w ∈ tetrahedronSides.obj d) (hj : ∀ i, SSet.stdSimplex.asOrderHom w i ≠ 1) :
    (upperTriangle T ≫ S).app d (t, tetrahedronTriangle.app d w) =
      φ.app d (tetrahedronEdge.app d w) := by
  obtain h | h := hw
  · have key : ∀ a : Fin 4, a ∈ ({0, 1, 2} : Finset (Fin 4)) → a ≠ 1 →
        Fin.predAbove (0 : Fin 2) (Fin.predAbove (1 : Fin 3) a) = 0 ∧
          Fin.predAbove (1 : Fin 2) (Fin.predAbove (1 : Fin 3) a) =
            Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) a) := by decide
    refine Eq.trans (congrArg (S.app d) ?_) (hS.values d t (tetrahedronEdge.app d w)).1
    exact Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).1))
      (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).2)
  · have key : ∀ a : Fin 4, a ∈ ({1, 2, 3} : Finset (Fin 4)) → a ≠ 1 →
        Fin.predAbove (1 : Fin 2) (Fin.predAbove (1 : Fin 3) a) = 1 ∧
          Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) a) = 1 := by decide
    refine Eq.trans (congrArg (S.app d) ?_)
      ((hS.values d t ((stdSimplex.map (SimplexCategory.σ 0)).app d
        (tetrahedronTriangle.app d w))).2.2.trans (congrArg (φ.app d) ?_))
    · exact Prod.ext (Prod.ext rfl rfl) (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).1)
    · exact SSet.stdSimplex.ext _ _ fun i =>
        ((key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).2).symm

/-- The lower triangle of a path square fits a tetrahedron opposite to its vertex `2`. -/
theorem IsPathSquare.triangle_sides {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hW : IsPathSquare φ e W)
    (d : SimplexCategoryᵒᵖ) (t : T.obj d) (w : (Δ[3] : SSet.{u}).obj d)
    (hw : w ∈ tetrahedronSides.obj d) (hj : ∀ i, SSet.stdSimplex.asOrderHom w i ≠ 2) :
    (lowerTriangle T ≫ W).app d (t, tetrahedronTriangle.app d w) =
      φ.app d (tetrahedronEdge.app d w) := by
  obtain h | h := hw
  · have key : ∀ a : Fin 4, a ∈ ({0, 1, 2} : Finset (Fin 4)) → a ≠ 2 →
        Fin.predAbove (0 : Fin 2) (Fin.predAbove (1 : Fin 3) a) = 0 ∧
          Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) a) = 0 := by decide
    refine Eq.trans (congrArg (W.app d) ?_)
      ((hW.values d t ((stdSimplex.map (SimplexCategory.σ 1)).app d
        (tetrahedronTriangle.app d w))).1.trans (congrArg (φ.app d) ?_))
    · exact Prod.ext (Prod.ext rfl rfl) (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).1)
    · exact SSet.stdSimplex.ext _ _ fun i =>
        ((key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).2).symm
  · have key : ∀ a : Fin 4, a ∈ ({1, 2, 3} : Finset (Fin 4)) → a ≠ 2 →
        Fin.predAbove (1 : Fin 2) (Fin.predAbove (1 : Fin 3) a) = 1 ∧
          Fin.predAbove (0 : Fin 2) (Fin.predAbove (1 : Fin 3) a) =
            Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) a) := by decide
    refine Eq.trans (congrArg (W.app d) ?_) (hW.values d t (tetrahedronEdge.app d w)).2.2
    exact Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).1))
      (SSet.stdSimplex.ext _ _ fun i =>
        (key _ ((SSet.stdSimplex.mem_face_iff _ w).1 h i) (hj i)).2)

/-- The edge of a tetrahedron from its vertex `0` to its vertex `3`. -/
theorem tetrahedron_diag (T : SSet.{u}) :
    T ◁ stdSimplex.δ 1 ≫ T ◁ stdSimplex.δ (1 : Fin 4) =
      T ◁ stdSimplex.δ 1 ≫ T ◁ stdSimplex.δ (2 : Fin 4) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨t, x⟩
  have h : ∀ a : Fin 2, Fin.succAbove (1 : Fin 4) (Fin.succAbove (1 : Fin 3) a) =
      Fin.succAbove (2 : Fin 4) (Fin.succAbove (1 : Fin 3) a) := by decide
  exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => h (SSet.stdSimplex.asOrderHom x i))

/-- Every slice square has a linked path square, extending a given one on a simplicial subset. -/
theorem exists_pathSquare_of_sliceSquare [Quasicategory C] {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hS : IsSliceSquare φ e S) (A : T.Subcomplex) {W' : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h' : AreLinked φ ((A.ι ▷ _) ▷ _ ≫ S) W') :
    ∃ W, IsPathSquare φ e W ∧ (A.ι ▷ _) ▷ _ ≫ W = W' ∧ AreLinked φ S W := by
  obtain ⟨hl, τA, hτ₁, hτ₂, hτ⟩ := h'
  obtain ⟨τ, hτA, hτU, hτs⟩ := exists_tetrahedron φ 1 (Or.inl rfl) (upperTriangle T ≫ S) A τA
    hS.triangle_sides (fun d a w hw => hτ d a w hw) hτ₁
  obtain ⟨W, hWl, hWu⟩ := exists_square (T ◁ stdSimplex.δ 2 ≫ τ) (lowerTriangle T ≫ S) (by
    rw [← reassoc_of% tetrahedron_diag, hτU, reassoc_of% (triangle_diag T)])
  refine ⟨W, ⟨?_, ?_, ?_⟩, ?_, hWu.symm, τ, hτU, hWl.symm, hτs⟩
  · ext d ⟨t, x⟩
    refine ((congrArg (W.app d) (lowerTriangle_retraction t x (endSimplex d 0)
      fun i => Fin.zero_le _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (x, endSimplex d 0))) hWl)).trans ?_
    refine ((hτs d t _ (Or.inl ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_))).trans
      (congrArg (φ.app d) (SSet.stdSimplex.ext _ _ fun i => ?_))).trans
        (app_endSimplex φ d 0 (T := T ⊗ Δ[1]) (t, x))
    · change Fin.succAbove (2 : Fin 4)
        (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
          if (0 : Fin 2) = 0 then 1 else 2) ∈ ({0, 1, 2} : Finset (Fin 4))
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) (Fin.succAbove (2 : Fin 4)
        (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
          if (0 : Fin 2) = 0 then 1 else 2))) = 0
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · ext d ⟨t, x⟩
    refine (((congrArg (W.app d) (upperTriangle_retraction t x (endSimplex d 1)
      fun i => Fin.le_last _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (endSimplex d 1, x))) hWu)).trans
          (congrArg (S.app d) ?_)).trans (hS.values d t x).2.1
    refine Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
      (SSet.stdSimplex.ext _ _ fun i => ?_)
    · change Fin.predAbove (1 : Fin 2) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) = 1
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (0 : Fin 2) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) = SSet.stdSimplex.asOrderHom x i
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · ext d ⟨t, x⟩
    refine ((congrArg (W.app d) (lowerTriangle_retraction t (endSimplex d 1) x
      fun i => Fin.le_last _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (endSimplex d 1, x))) hWl)).trans ?_
    refine (hτs d t _ (Or.inr ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_))).trans
      (congrArg (φ.app d) (SSet.stdSimplex.ext _ _ fun i => ?_))
    · change Fin.succAbove (2 : Fin 4) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) ∈ ({1, 2, 3} : Finset (Fin 4))
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) (Fin.succAbove (2 : Fin 4)
        (if (1 : Fin 2) = 0 then (0 : Fin 3) else
          if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2))) =
            SSet.stdSimplex.asOrderHom x i
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · refine square_hom_ext ?_ ?_
    · refine (congrArg (A.ι ▷ Δ[2] ≫ ·) hWl).trans (Eq.trans ?_ hτ₂)
      exact congrArg ((A : SSet.{u}) ◁ stdSimplex.δ 2 ≫ ·) hτA
    · exact (congrArg (A.ι ▷ Δ[2] ≫ ·) hWu).trans hl

/-- Every path square has a linked slice square, extending a given one on a simplicial subset. -/
theorem exists_sliceSquare_of_pathSquare [Quasicategory C] {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hW : IsPathSquare φ e W) (A : T.Subcomplex) {S' : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h' : AreLinked φ S' ((A.ι ▷ _) ▷ _ ≫ W)) :
    ∃ S, IsSliceSquare φ e S ∧ (A.ι ▷ _) ▷ _ ≫ S = S' ∧ AreLinked φ S W := by
  obtain ⟨hl, τA, hτ₁, hτ₂, hτ⟩ := h'
  obtain ⟨τ, hτA, hτU, hτs⟩ := exists_tetrahedron φ 2 (Or.inr rfl) (lowerTriangle T ≫ W) A τA
    hW.triangle_sides (fun d a w hw => hτ d a w hw) hτ₂
  obtain ⟨S, hSl, hSu⟩ := exists_square (upperTriangle T ≫ W) (T ◁ stdSimplex.δ 1 ≫ τ) (by
    rw [reassoc_of% tetrahedron_diag, hτU, reassoc_of% (triangle_diag T)])
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_, hSl, τ, hSu.symm, hτU, hτs⟩
  · ext d ⟨t, x⟩
    refine ((congrArg (S.app d) (upperTriangle_retraction t (endSimplex d 0) x
      fun i => Fin.zero_le _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (x, endSimplex d 0))) hSu)).trans ?_
    refine (hτs d t _ (Or.inl ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_))).trans
      (congrArg (φ.app d) (SSet.stdSimplex.ext _ _ fun i => ?_))
    · change Fin.succAbove (1 : Fin 4)
        (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
          if (0 : Fin 2) = 0 then 1 else 2) ∈ ({0, 1, 2} : Finset (Fin 4))
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) (Fin.succAbove (1 : Fin 4)
        (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
          if (0 : Fin 2) = 0 then 1 else 2))) = SSet.stdSimplex.asOrderHom x i
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · ext d ⟨t, x⟩
    refine (((congrArg (S.app d) (lowerTriangle_retraction t (endSimplex d 1) x
      fun i => Fin.le_last _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (endSimplex d 1, x))) hSl)).trans
          (congrArg (W.app d) ?_)).trans (hW.values d t x).2.1
    refine Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
      (SSet.stdSimplex.ext _ _ fun i => ?_)
    · change Fin.predAbove (0 : Fin 2) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) = SSet.stdSimplex.asOrderHom x i
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (1 : Fin 2) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) = 1
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · ext d ⟨t, x⟩
    refine ((congrArg (S.app d) (upperTriangle_retraction t x (endSimplex d 1)
      fun i => Fin.le_last _)).symm.trans (congrArg (fun ψ : T ⊗ Δ[2] ⟶ C =>
        ψ.app d (t, squareRetraction.app d (endSimplex d 1, x))) hSu)).trans ?_
    refine ((hτs d t _ (Or.inr ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_))).trans
      (congrArg (φ.app d) (SSet.stdSimplex.ext _ _ fun i => ?_))).trans
        (app_endSimplex φ d 1 (T := T ⊗ Δ[1]) (t, x))
    · change Fin.succAbove (1 : Fin 4) (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) ∈ ({1, 2, 3} : Finset (Fin 4))
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
    · change Fin.predAbove (0 : Fin 2) (Fin.predAbove (2 : Fin 3) (Fin.succAbove (1 : Fin 4)
        (if (1 : Fin 2) = 0 then (0 : Fin 3) else
          if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2))) = 1
      generalize SSet.stdSimplex.asOrderHom x i = a
      revert a
      decide
  · refine square_hom_ext ?_ ?_
    · exact (congrArg (A.ι ▷ Δ[2] ≫ ·) hSl).trans hl.symm
    · refine (congrArg (A.ι ▷ Δ[2] ≫ ·) hSu).trans (Eq.trans ?_ hτ₁)
      exact congrArg ((A : SSet.{u}) ◁ stdSimplex.δ 1 ≫ ·) hτA

end InfinityCat
