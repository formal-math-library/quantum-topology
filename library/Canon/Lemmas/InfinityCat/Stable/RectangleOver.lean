import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.Limits.RelativeLimitEdge
import Canon.Lemmas.InfinityCat.Stable.CornerChange

/-!
# Squares and rectangles over a given one of the base

For an inner fibration two squares with a common first column, of which the first has coCartesian
rows, are the left and the outer square of a rectangle over any given one.  Three sides of a square
whose last corner is final over the base belong to a square.

## Main results

* `InfinityCat.exists_rectangle_of_isCoCartesianEdge`: rectangles with given left and outer square.
* `InfinityCat.exists_square_of_isFinalOver`: squares with three given sides.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The first two squares of the rectangle that comes from an edge through the map of `Δ[2]` to
`Δ[1]` collapsing the last edge. -/
theorem whiskerRight_δ_fst_σ_one (f : (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 3) (hi : i ≠ 0) :
    stdSimplex.δ i ▷ Δ[1] ≫ fst _ _ ≫ stdSimplex.σ 1 ≫ f = fst (Δ[1] : SSet.{u}) Δ[1] ≫ f := by
  have h : stdSimplex.δ i ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) i hi
    exacts [stdSimplex.δ_comp_σ_self (i := 1), stdSimplex.δ_comp_σ_succ (i := 1)]
  rw [whiskerRight_fst_assoc, reassoc_of% h]

/-- The last square of that rectangle is constant. -/
theorem whiskerRight_δ_zero_fst_σ_one (f : (Δ[1] : SSet.{u}) ⟶ Y) :
    stdSimplex.δ 0 ▷ Δ[1] ≫ fst _ _ ≫ stdSimplex.σ 1 ≫ f =
      (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 1)) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) := by
  rw [whiskerRight_fst_assoc, ← SSet.const_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f) ?_
  ext d x
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ a : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove 0 a) = 1) _

variable {p : X ⟶ Y} [InnerFibration p]

/-- **Rectangles with a given left square with coCartesian rows and a given outer square.** -/
theorem exists_rectangle_of_isCoCartesianEdge [Quasicategory Y]
    {l z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} {b : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ z)
    (hl : l ≫ p = stdSimplex.δ 2 ▷ Δ[1] ≫ b) (hz : z ≫ p = stdSimplex.δ 1 ▷ Δ[1] ≫ b)
    (hc : ∀ a : Fin 2, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm a)) ≫ l))) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X, stdSimplex.δ 2 ▷ Δ[1] ≫ D = l ∧
      stdSimplex.δ 1 ▷ Δ[1] ≫ D = z ∧ D ≫ p = b := by
  let R : SSet.{u} := (Δ[2] : SSet.{u}) ⊗ Δ[1]
  obtain ⟨G, hGl, hGz⟩ := exists_glue (omitColumn 2 : R.Subcomplex) (omitColumn 1)
    (omitColumn 2 ⊔ omitColumn 1) le_rfl ((omitColumn 2).ι ≫ columnRetraction 2 ≫ l)
    ((omitColumn 1).ι ≫ columnRetraction 1 ≫ z) (fun d x h₂ h₁ => by
      have h0 : ∀ j, SSet.stdSimplex.asOrderHom x.1 j = 0 := fun j =>
        (by decide : ∀ a : Fin 3, a ≠ 2 → a ≠ 1 → a = 0) _ (h₂ j) (h₁ j)
      have e : ∀ i : Fin 3, (columnRetraction i).app d x =
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))).app d x.2 :=
        fun i => Prod.ext (SSet.stdSimplex.ext _ _ fun j => (congrArg (fun a =>
          (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i a : Fin 2)) (h0 j)).trans
            ((by decide : ∀ i : Fin 3,
              (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i 0 : Fin 2) = 0) i)) rfl
      exact (congrArg (l.app d) (e 2)).trans
        ((congrArg (fun φ => φ.app d x.2) h).trans (congrArg (z.app d) (e 1)).symm))
  have hG : ∀ {d} (x : R.obj d) (hx : x ∈ (omitColumn 2 ⊔ omitColumn 1 : R.Subcomplex).obj d),
      p.app d (G.app d ⟨x, hx⟩) = b.app d x := fun {d} x hx => by
    rcases hx with hx' | hx'
    · refine (congrArg (p.app d) (hGl d x _ hx')).trans ?_
      refine (congrArg (fun φ => φ.app d ((columnRetraction 2).app d x)) hl).trans ?_
      exact congrArg (b.app d) (retraction_columnInclusion hx')
    · refine (congrArg (p.app d) (hGz d x _ hx')).trans ?_
      refine (congrArg (fun φ => φ.app d ((columnRetraction 1).app d x)) hz).trans ?_
      exact congrArg (b.app d) (retraction_columnInclusion hx')
  let horn : (Δ[2] : SSet.{u}).Subcomplex := Λ[0 + 2, 0]
  let toT : (Δ[1] : SSet.{u}) ⊗ (horn : SSet.{u}) ⟶
      (omitColumn 2 ⊔ omitColumn 1 : R.Subcomplex) :=
    Subcomplex.lift (Δ[1] ◁ horn.ι ≫ lift (snd _ _) (fst _ _)) (by
      rintro d _ ⟨⟨a, j, hj⟩, rfl⟩
      by_contra h
      obtain ⟨l₂, hl₂⟩ := not_forall.1 (not_or.1 h).1
      obtain ⟨l₁, hl₁⟩ := not_forall.1 (not_or.1 h).2
      refine hj (Set.eq_univ_of_forall fun i => ?_)
      fin_cases i
      exacts [Or.inr rfl, Or.inl ⟨l₁, not_not.1 hl₁⟩, Or.inl ⟨l₂, not_not.1 hl₂⟩])
  obtain ⟨D', hD', hD'b⟩ := exists_lift_horn_zero_family (p := p) inferInstance
    (L := (Δ[1] : SSet.{u})) (n := 0) (toT ≫ G) (lift (snd _ _) (fst _ _) ≫ b)
    (by
      ext d ⟨a, j⟩
      exact hG (j.1, a) (toT.app d (a, j)).2)
    (fun a => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
      refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hc i)
      have hi : ((hornInitialEdge 0).1, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) ∈
          (omitColumn 2 : R.Subcomplex).obj (op ⦋1⦌) :=
        fun l e => (by decide : ∀ a : Fin 2, (![0, 1] a : Fin 3) ≠ 2) l
          (by fin_cases l <;> exact e)
      refine (hGl _ _ _ hi).trans (congrArg (l.app _) ?_)
      exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => rfl))
  let D : R ⟶ X := lift (snd _ _) (fst _ _) ≫ D'
  have hD : ∀ {d} (x : R.obj d) (hx : x ∈ (omitColumn 2 ⊔ omitColumn 1 : R.Subcomplex).obj d),
      D.app d x = G.app d ⟨x, hx⟩ := fun {d} x hx => by
    have hj : x.1 ∈ horn.obj d := fun hu => by
      rcases hx with h' | h'
      · rcases Set.eq_univ_iff_forall.1 hu 2 with ⟨l, hl⟩ | hl
        · exact h' l hl
        · exact absurd hl (by decide)
      · rcases Set.eq_univ_iff_forall.1 hu 1 with ⟨l, hl⟩ | hl
        · exact h' l hl
        · exact absurd hl (by decide)
    exact congrArg (fun φ => φ.app d (x.2, ⟨x.1, hj⟩)) hD'
  refine ⟨D, ?_, ?_, ?_⟩
  · ext d x
    let y := (stdSimplex.δ 2 ▷ (Δ[1] : SSet.{u})).app d x
    have hy : y ∈ (omitColumn 2 : R.Subcomplex).obj d := fun l => Fin.succAbove_ne 2 _
    exact ((hD y (Or.inl hy)).trans (hGl d y _ hy)).trans
      (congrArg (fun φ => l.app d (φ.app d x)) (columnInclusion_retraction 2))
  · ext d x
    let y := (stdSimplex.δ 1 ▷ (Δ[1] : SSet.{u})).app d x
    have hy : y ∈ (omitColumn 1 : R.Subcomplex).obj d := fun l => Fin.succAbove_ne 1 _
    exact ((hD y (Or.inr hy)).trans (hGz d y _ hy)).trans
      (congrArg (fun φ => z.app d (φ.app d x)) (columnInclusion_retraction 1))
  · rw [Category.assoc, hD'b]
    rfl

/-- **Three sides of a square whose last corner is final over the base** belong to a square over the
upper side. -/
theorem exists_square_of_isFinalOver [Quasicategory X] {f : (Δ[1] : SSet.{u}) ⟶ Y}
    {c a m : X _⦋1⦌} (hc : p.app _ c = SSet.yonedaEquiv f)
    (ha : p.app _ a = Y.σ 0 (f.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hm : p.app _ m = Y.σ 0 (f.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hca : X.δ 1 c = X.δ 1 a) (hcm : X.δ 0 c = X.δ 1 m) (hfin : IsFinalOver p (X.δ 0 m)) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, z ≫ p = fst _ _ ≫ f ∧
      z.app _ (unitSquareEdge 0 0 1 0).edge = c ∧ z.app _ (unitSquareEdge 0 0 0 1).edge = a ∧
        z.app _ (unitSquareEdge 1 0 1 1).edge = m := by
  let g := SSet.yonedaEquiv f
  obtain ⟨T, hT₂, hT₀, hT⟩ := exists_triangle_over (q := p) c m hcm (Y.σ 1 g)
    ((δ_comp_σ_succ_apply (i := 1) g).trans hc.symm)
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl g).trans (by
      rw [hm, ← δ_zero_yonedaEquiv]))
  have hT₁ : X.δ 0 (X.δ 1 T) = X.δ 0 m :=
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm.trans (congrArg _ hT₀)
  obtain ⟨U, hU₂, hU₁, hU⟩ := IsFinalOver.exists_triangle (π := p) a (X.δ 1 T)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm.trans ((congrArg _ hT₂).trans hca))
    (Y.σ 0 g)
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) g).trans (by
      rw [ha, ← δ_one_yonedaEquiv]))
    ((δ_comp_σ_succ_apply (i := 0) g).trans (by
      rw [δ_naturality_apply, hT]
      exact (δ_comp_σ_self_apply (i := 1) g).symm))
    (hT₁ ▸ hfin)
  let d : Edge (X.δ 1 a) (X.δ 0 m) := Edge.mk (X.δ 1 T)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm.trans ((congrArg _ hT₂).trans hca))
    hT₁
  let b : Edge (X.δ 0 a) (X.δ 0 m) := Edge.mk (X.δ 0 U)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) U).symm.trans (congrArg _ hU₂))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) U).trans ((congrArg _ hU₁).trans hT₁))
  obtain ⟨z, hz₁, hz₂⟩ := exists_square_map
    (Edge.CompStruct.mk (e₀₁ := Edge.mk a rfl rfl) (e₁₂ := b) (e₀₂ := d) U hU₂ rfl hU₁)
    (Edge.CompStruct.mk (e₀₁ := Edge.mk c hca rfl) (e₁₂ := Edge.mk m hcm.symm rfl) (e₀₂ := d) T
      hT₂ hT₀ rfl)
  obtain ⟨hzc, -, hza, hzm⟩ := app_unitSquareEdge hz₁ hz₂
  refine ⟨z, squareTriangle_hom_ext fun i => ?_, hzc, hza, hzm⟩
  have hf : ∀ i : Fin 2, f.app _ ((Δ[1] : SSet.{u}).σ i (SSet.yonedaEquiv (𝟙 _))) = Y.σ i g :=
    fun i => (σ_naturality_apply f i _).trans (congrArg _ (SSet.yonedaEquiv_comp _ _).symm)
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · refine (squareTriangle_eq _).2.trans (Eq.trans ?_ (squareTriangle_eq _).2.symm)
    refine ((congrArg (p.app _) hz₂).trans hT).trans ((hf 1).symm.trans (congrArg (f.app _) ?_))
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine (squareTriangle_eq _).1.trans (Eq.trans ?_ (squareTriangle_eq _).1.symm)
    refine ((congrArg (p.app _) hz₁).trans hU).trans ((hf 0).symm.trans (congrArg (f.app _) ?_))
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end InfinityCat
