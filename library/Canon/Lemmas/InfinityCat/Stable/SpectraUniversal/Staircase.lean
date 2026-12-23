import Canon.InfinityFoundations.Spectra

/-!
# Maps out of the staircase

The staircase is the union of the squares `[n, n + 1] × [n, n + 1]`, and two of these meet only
in a vertex, the upper corner of one and the lower corner of the next.  So a family of maps on
the squares, parametrised by a simplicial set `T`, glues to a map on the product of the staircase
with `T` exactly when it agrees at these corners.

## Main results

* `InfinityFoundations.staircase.exists_desc`: maps on the squares that agree at the corners glue.
* `InfinityFoundations.staircase.hom_ext`: maps that agree on all squares are equal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations.staircase

/-- A simplex of the square is determined by the two monotone maps that are its coordinates. -/
theorem square_ext {m : SimplexCategoryᵒᵖ} {s t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m}
    (h₁ : ∀ i, stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom t.1 i)
    (h₂ : ∀ i, stdSimplex.asOrderHom s.2 i = stdSimplex.asOrderHom t.2 i) : s = t :=
  Prod.ext (ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₁))))
    (ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₂))))

/-- The first coordinate of a vertex of a simplex in the image of a square. -/
theorem square_fst (n : ℕ) {m : SimplexCategoryᵒᵖ} (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m)
    (i : Fin (m.unop.len + 1)) :
    (((staircaseSquare n).app m s).1.obj i).down.1 = n + (stdSimplex.asOrderHom s.1 i).val :=
  rfl

/-- The second coordinate of a vertex of a simplex in the image of a square. -/
theorem square_snd (n : ℕ) {m : SimplexCategoryᵒᵖ} (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m)
    (i : Fin (m.unop.len + 1)) :
    (((staircaseSquare n).app m s).1.obj i).down.2 = n + (stdSimplex.asOrderHom s.2 i).val :=
  rfl

/-- Simplices of the staircase with the same vertices are equal. -/
theorem ext {m : SimplexCategoryᵒᵖ} {x y : (staircase.{u} : SSet.{u}).obj m}
    (h₁ : ∀ i, (x.1.obj i).down.1 = (y.1.obj i).down.1)
    (h₂ : ∀ i, (x.1.obj i).down.2 = (y.1.obj i).down.2) : x = y :=
  Subtype.ext (nerve.ext_of_isThin (funext fun i ↦ ULift.ext _ _ (Prod.ext (h₁ i) (h₂ i))))

/-- The squares cover the staircase. -/
theorem exists_square {m : SimplexCategoryᵒᵖ} (x : (staircase.{u} : SSet.{u}).obj m) :
    ∃ (n : ℕ) (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m), (staircaseSquare n).app m s = x := by
  obtain ⟨n, hn⟩ := x.2
  have hmono : ∀ i j, i ≤ j → (x.1.obj i).down.1 ≤ (x.1.obj j).down.1 ∧
      (x.1.obj i).down.2 ≤ (x.1.obj j).down.2 := fun i j h ↦
    ⟨(leOfHom (x.1.map (homOfLE h))).1, (leOfHom (x.1.map (homOfLE h))).2⟩
  let a : (Δ[1] : SSet.{u}).obj m := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(x.1.obj i).down.1 - n, by have := hn i; show _ < 2; omega⟩,
      fun i j h ↦ Nat.sub_le_sub_right (hmono i j h).1 n⟩)
  let b : (Δ[1] : SSet.{u}).obj m := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(x.1.obj i).down.2 - n, by have := hn i; show _ < 2; omega⟩,
      fun i j h ↦ Nat.sub_le_sub_right (hmono i j h).2 n⟩)
  refine ⟨n, (a, b), ext (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · refine (square_fst n (a, b) i).trans ?_
    show n + ((x.1.obj i).down.1 - n) = _
    have := hn i
    omega
  · refine (square_snd n (a, b) i).trans ?_
    show n + ((x.1.obj i).down.2 - n) = _
    have := hn i
    omega

/-- Two squares share a simplex only when it is constant at their common corner. -/
theorem square_overlap {n k : ℕ} (hnk : n ≤ k) {m : SimplexCategoryᵒᵖ}
    {s t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m}
    (h : (staircaseSquare n).app m s = (staircaseSquare k).app m t) :
    (n = k ∧ s = t) ∨ (k = n + 1 ∧
      s = (const (unitSquareVertex 1 1) : Δ[0] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]).app m
        ((stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ Δ[1])).app m s) ∧
      t = (const (unitSquareVertex 0 0) : Δ[0] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]).app m
        ((stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ Δ[1])).app m s)) := by
  have key : ∀ i, n + (stdSimplex.asOrderHom s.1 i).val = k + (stdSimplex.asOrderHom t.1 i).val ∧
      n + (stdSimplex.asOrderHom s.2 i).val = k + (stdSimplex.asOrderHom t.2 i).val := fun i ↦
    ⟨(square_fst n s i).symm.trans
        ((congrArg (fun z ↦ (z.1.obj i).down.1) h).trans (square_fst k t i)),
      (square_snd n s i).symm.trans
        ((congrArg (fun z ↦ (z.1.obj i).down.2) h).trans (square_snd k t i))⟩
  have hlt : ∀ i, (stdSimplex.asOrderHom s.1 i).val < 2 ∧ (stdSimplex.asOrderHom s.2 i).val < 2 ∧
      (stdSimplex.asOrderHom t.1 i).val < 2 ∧ (stdSimplex.asOrderHom t.2 i).val < 2 := fun i ↦
    ⟨(stdSimplex.asOrderHom s.1 i).2, (stdSimplex.asOrderHom s.2 i).2,
      (stdSimplex.asOrderHom t.1 i).2, (stdSimplex.asOrderHom t.2 i).2⟩
  have h0 := key 0
  have h0' := hlt 0
  rcases Nat.eq_or_lt_of_le hnk with rfl | hlt'
  · exact Or.inl ⟨rfl, square_ext (fun i ↦ Fin.ext (by have := key i; omega))
      (fun i ↦ Fin.ext (by have := key i; omega))⟩
  · have hk : k = n + 1 := by omega
    subst hk
    refine Or.inr ⟨rfl, square_ext (fun i ↦ ?_) (fun i ↦ ?_), square_ext (fun i ↦ ?_) (fun i ↦ ?_)⟩
    all_goals
      refine Fin.ext ?_
      have := key i
      have := hlt i
    · show _ = (1 : ℕ); omega
    · show _ = (1 : ℕ); omega
    · show _ = (0 : ℕ); omega
    · show _ = (0 : ℕ); omega

variable {T X : SSet.{u}}

/-- Maps out of the product of the staircase with `T` that agree on every square are equal. -/
theorem hom_ext {f g : (staircase.{u} : SSet.{u}) ⊗ T ⟶ X}
    (h : ∀ n, staircaseSquare n ▷ T ≫ f = staircaseSquare n ▷ T ≫ g) : f = g := by
  ext m ⟨x, y⟩
  obtain ⟨n, s, rfl⟩ := exists_square x
  exact congrArg (fun φ : (Δ[1] ⊗ Δ[1]) ⊗ T ⟶ X ↦ φ.app m (s, y)) (h n)

/-- Families of maps on the squares that agree at the common corners glue along the staircase. -/
theorem exists_desc (F : ℕ → (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ T ⟶ X))
    (hF : ∀ n, (const (unitSquareVertex 1 1) : Δ[0] ⟶ _) ▷ T ≫ F n =
      (const (unitSquareVertex 0 0) : Δ[0] ⟶ _) ▷ T ≫ F (n + 1)) :
    ∃ G : (staircase.{u} : SSet.{u}) ⊗ T ⟶ X, ∀ n, staircaseSquare n ▷ T ≫ G = F n := by
  have hwd : ∀ (n k : ℕ) {m : SimplexCategoryᵒᵖ} (s t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m)
      (y : T.obj m), n ≤ k → (staircaseSquare n).app m s = (staircaseSquare k).app m t →
      (F n).app m (s, y) = (F k).app m (t, y) := by
    intro n k m s t y hnk h
    rcases square_overlap hnk h with ⟨rfl, rfl⟩ | ⟨rfl, hs, ht⟩
    · rfl
    · exact (congrArg (fun z ↦ (F n).app m (z, y)) hs).trans
        ((congrArg (fun φ : Δ[0] ⊗ T ⟶ X ↦ φ.app m
          ((stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ Δ[1])).app m s, y)) (hF n)).trans
        (congrArg (fun z ↦ (F (n + 1)).app m (z, y)) ht).symm)
  have hwd' : ∀ (n k : ℕ) {m : SimplexCategoryᵒᵖ} (s t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m)
      (y : T.obj m), (staircaseSquare n).app m s = (staircaseSquare k).app m t →
      (F n).app m (s, y) = (F k).app m (t, y) := fun n k _ s t y h ↦
    (le_total n k).elim (fun hle ↦ hwd n k s t y hle h) (fun hle ↦ (hwd k n t s y hle h.symm).symm)
  choose N S hS using fun (m : SimplexCategoryᵒᵖ) (x : (staircase.{u} : SSet.{u}).obj m) ↦
    exists_square x
  refine ⟨{ app := fun m ↦ ↾fun z ↦ (F (N m z.1)).app m (S m z.1, z.2)
            naturality := fun m m' φ ↦ ?_ }, fun n ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    let w : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ T : SSet.{u}).obj m := (S m z.1, z.2)
    have hw := NatTrans.naturality_apply (F (N m z.1)) φ w
    refine Eq.trans (hwd' _ (N m z.1) _ (((Δ[1] : SSet.{u}) ⊗ Δ[1]).map φ (S m z.1)) _ ?_) hw
    refine (hS m' _).trans ?_
    rw [NatTrans.naturality_apply, hS]
    rfl
  · ext m ⟨s, y⟩
    exact hwd' _ n _ s y (hS m _)

end InfinityFoundations.staircase
