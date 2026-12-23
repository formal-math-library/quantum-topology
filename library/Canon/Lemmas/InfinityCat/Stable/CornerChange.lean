import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.ParallelCoCartesian

/-!
# Moving a pushout square along an invertible map

Two squares with a common edge and a triangle on their upper edges form a rectangle.  A square with
invertible horizontal sides is a pushout square.  So a pushout square stays one when the corner in
which it starts is replaced along an invertible map.

## Main results

* `InfinityCat.exists_rectangle_over_of_row`, `InfinityCat.exists_rectangle_of_row`: rectangles with
  a given upper row.
* `InfinityCat.isPushoutSquare_of_invertible_horizontal`: squares with invertible horizontal sides.
* `InfinityCat.exists_isPushoutSquare_of_invStruct`: replacing the first corner.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The horizontal sides of a square. -/
theorem yonedaEquiv_row (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm a)) ≫ z) =
      z.app _ (unitSquareEdge 0 a 1 a (by decide) le_rfl).edge :=
  congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The vertical sides of a square. -/
theorem yonedaEquiv_column (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm a)) (𝟙 _) ≫ z) =
      z.app _ (unitSquareEdge a 0 a 1 le_rfl (by decide)).edge :=
  congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The sides of a square with given halves. -/
theorem app_unitSquareEdge {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {a v x y : C _⦋0⦌}
    {f : Edge a v} {g : Edge v y} {p : Edge a x} {q : Edge x y} {d : Edge a y}
    {τ₁ : Edge.CompStruct f g d} {τ₂ : Edge.CompStruct p q d}
    (h₁ : z.app _ (unitSquareTriangle 0 1).simplex = τ₁.simplex)
    (h₂ : z.app _ (unitSquareTriangle 1 0).simplex = τ₂.simplex) :
    z.app _ (unitSquareEdge 0 0 1 0).edge = p.edge ∧
      z.app _ (unitSquareEdge 0 1 1 1).edge = g.edge ∧
      z.app _ (unitSquareEdge 0 0 0 1).edge = f.edge ∧
      z.app _ (unitSquareEdge 1 0 1 1).edge = q.edge :=
  ⟨((unitSquareTriangle 1 0).map z).d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂),
    ((unitSquareTriangle 0 1).map z).d₀.symm.trans ((congrArg (C.δ 0) h₁).trans τ₁.d₀),
    ((unitSquareTriangle 0 1).map z).d₂.symm.trans ((congrArg (C.δ 2) h₁).trans τ₁.d₂),
    ((unitSquareTriangle 1 0).map z).d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)⟩

/-- The upper, left and right sides of a pushout square belong to a pushout square of triangles. -/
theorem exists_isPushoutSquare_of_sides {w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hw : IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w))
    {a v x y : C _⦋0⦌} {f : Edge a v} {p : Edge a x} {q : Edge x y}
    (hp : w.app _ (unitSquareEdge 0 0 1 0).edge = p.edge)
    (hf : w.app _ (unitSquareEdge 0 0 0 1).edge = f.edge)
    (hq : w.app _ (unitSquareEdge 1 0 1 1).edge = q.edge) :
    ∃ (g : Edge v y) (d : Edge a y) (σ₁ : Edge.CompStruct f g d) (σ₂ : Edge.CompStruct p q d),
      IsPushoutSquare σ₁ σ₂ := by
  obtain rfl : w.app _ (unitSquareVertex 0 0) = a := by
    rw [← p.src_eq, ← hp]
    exact ((unitSquareEdge 0 0 1 0).map w).src_eq.symm
  obtain rfl : w.app _ (unitSquareVertex 1 0) = x := by
    rw [← p.tgt_eq, ← hp]
    exact ((unitSquareEdge 0 0 1 0).map w).tgt_eq.symm
  obtain rfl : w.app _ (unitSquareVertex 0 1) = v := by
    rw [← f.tgt_eq, ← hf]
    exact ((unitSquareEdge 0 0 0 1).map w).tgt_eq.symm
  obtain rfl : w.app _ (unitSquareVertex 1 1) = y := by
    rw [← q.tgt_eq, ← hq]
    exact ((unitSquareEdge 1 0 1 1).map w).tgt_eq.symm
  obtain rfl : (unitSquareEdge 0 0 1 0).map w = p := Edge.ext hp
  obtain rfl : (unitSquareEdge 0 0 0 1).map w = f := Edge.ext hf
  obtain rfl : (unitSquareEdge 1 0 1 1).map w = q := Edge.ext hq
  exact ⟨_, _, _, _, hw⟩

variable [Quasicategory C]

/-- **Two squares with a common edge and a triangle on their upper edges form a rectangle**, over
any given rectangle of the base of an inner fibration. -/
theorem exists_rectangle_over_of_row {Y : SSet.{u}} {p : C ⟶ Y} [InnerFibration p]
    {b : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Y} {z r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {t : (Δ[2] : SSet.{u}) ⟶ C}
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r)
    (hz : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ z = stdSimplex.δ 2 ≫ t)
    (hr : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ r = stdSimplex.δ 0 ≫ t)
    (hzp : z ≫ p = stdSimplex.δ 2 ▷ Δ[1] ≫ b) (hrp : r ≫ p = stdSimplex.δ 0 ▷ Δ[1] ≫ b)
    (htp : t ≫ p = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ b) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, stdSimplex.δ 2 ▷ Δ[1] ≫ D = z ∧
      stdSimplex.δ 0 ▷ Δ[1] ≫ D = r ∧
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ D = t ∧ D ≫ p = b := by
  obtain ⟨D₀, hD₂, hD₀⟩ := exists_rectangle z r h
  let row : (Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let A : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).preimage (fst _ _)
  let B : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex := row.preimage (snd _ _)
  let T := (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).unionProd row
  -- a point outside a column of the rectangle belongs to one of the two squares
  have hcase : ∀ {d} (x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ A.obj d →
      x ∈ (omitColumn 0).obj d ∨ x ∈ (omitColumn 2).obj d := fun {d} x hA => by
    by_cases h₂ : ∃ l, stdSimplex.asOrderHom x.1 l = 2
    · refine Or.inl fun m hm => hA (Set.eq_univ_of_forall fun k => ?_)
      obtain ⟨l, hl⟩ := h₂
      fin_cases k
      exacts [Or.inl ⟨m, hm⟩, Or.inr rfl, Or.inl ⟨l, hl⟩]
    · exact Or.inr fun l hl => h₂ ⟨l, hl⟩
  have hval : ∀ (i : Fin 3) (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), stdSimplex.δ i ▷ Δ[1] ≫ D₀ = q →
      ∀ {d} (x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ (omitColumn i).obj d →
        D₀.app d x = q.app d ((columnRetraction i).app d x) := fun i q hq {d} x hi =>
    (congrArg (D₀.app d) (retraction_columnInclusion hi).symm).trans
      (congrArg (fun φ => φ.app d ((columnRetraction i).app d x)) hq)
  -- the two squares agree with the triangle on the upper row
  have key : ∀ (i : Fin 3) (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      stdSimplex.δ i ▷ Δ[1] ≫ D₀ = q →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ q = stdSimplex.δ i ≫ t →
      ∀ d (x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ (omitColumn i).obj d → x ∈ B.obj d →
        D₀.app d x = t.app d x.1 := fun i q hq ht d x hi hB => by
    let y := (columnRetraction i).app d x
    have hy : y = (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).app d y.1 :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => hB l)
    exact (hval i q hq x hi).trans ((congrArg (q.app d) hy).trans
      ((congrArg (fun φ => φ.app d y.1) ht).trans
        (congrArg (t.app d) (congrArg Prod.fst (retraction_columnInclusion hi)))))
  have hbase : ∀ (i : Fin 3) (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      stdSimplex.δ i ▷ Δ[1] ≫ D₀ = q → q ≫ p = stdSimplex.δ i ▷ Δ[1] ≫ b →
      ∀ {d} (x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ (omitColumn i).obj d →
        p.app d (D₀.app d x) = b.app d x := fun i q hq hqp {d} x hi =>
    (congrArg (p.app d) (hval i q hq x hi)).trans
      ((congrArg (fun φ => φ.app d ((columnRetraction i).app d x)) hqp).trans
        (congrArg (b.app d) (retraction_columnInclusion hi)))
  obtain ⟨f, hA, hB⟩ := exists_glue A B T (fun d x hx =>
    ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).symm) (A.ι ≫ D₀) (B.ι ≫ fst _ _ ≫ t)
    (fun d x hA hB => (hcase x hA).elim (fun h₀ => key 0 r hD₀ hr d x h₀ hB)
      fun h₂ => key 2 z hD₂ hz d x h₂ hB)
  have hT : innerAnodyneExtensions T.ι := innerAnodyneExtensions_unionProd_ι' _ _
    fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  have := hT _ (mem_innerFibrations p)
  have sq : CommSq f T.ι p b := ⟨by
    ext d ⟨x, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h' | h'
    · refine (congrArg (p.app d) (hB d x hx h')).trans ?_
      refine (congrArg (fun φ => φ.app d x.1) htp).trans (congrArg (b.app d) ?_)
      exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (h' l).symm)
    · refine (congrArg (p.app d) (hA d x hx h')).trans ?_
      exact (hcase x h').elim (hbase 0 r hD₀ hrp x) (hbase 2 z hD₂ hzp x)⟩
  have hDf : ∀ d x (hx : x ∈ T.obj d), sq.lift.app d x = f.app d ⟨x, hx⟩ := fun d x hx =>
    congrArg (fun φ : (T : SSet.{u}) ⟶ C => φ.app d ⟨x, hx⟩) sq.fac_left
  have hcol : ∀ i : Fin 3, i ≠ 1 → stdSimplex.δ i ▷ (Δ[1] : SSet.{u}) ≫ sq.lift =
      stdSimplex.δ i ▷ Δ[1] ≫ D₀ := fun i hi => by
    ext d p
    have hm : (stdSimplex.δ i ▷ (Δ[1] : SSet.{u})).app d p ∈ A.obj d := fun hu => by
      rcases Set.eq_univ_iff_forall.1 hu i with ⟨l, hl⟩ | hl
      · exact Fin.succAbove_ne i _ hl
      · exact hi hl
    exact (hDf d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm))).trans (hA d _ _ hm)
  refine ⟨sq.lift, (hcol 2 (by decide)).trans hD₂, (hcol 0 (by decide)).trans hD₀, ?_,
    sq.fac_right⟩
  ext d a
  have hm : (lift (𝟙 (Δ[2] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).app d a ∈ B.obj d := fun _ => rfl
  exact (hDf d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hm))).trans (hB d _ _ hm)

/-- **Two squares with a common edge and a triangle on their upper edges form a rectangle.** -/
theorem exists_rectangle_of_row {z r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {t : (Δ[2] : SSet.{u}) ⟶ C}
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r)
    (hz : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ z = stdSimplex.δ 2 ≫ t)
    (hr : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ r = stdSimplex.δ 0 ≫ t) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, stdSimplex.δ 2 ▷ Δ[1] ≫ D = z ∧
      stdSimplex.δ 0 ▷ Δ[1] ≫ D = r ∧
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ D = t := by
  have := CatTransfer.innerFibration_from C
  obtain ⟨D, h₂, h₀, ht, -⟩ := exists_rectangle_over_of_row (p := stdSimplex.isTerminalObj₀.from C)
    (b := stdSimplex.isTerminalObj₀.from _) h hz hr (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨D, h₂, h₀, ht⟩

/-- **A square with invertible horizontal sides is a pushout square.** -/
theorem isPushoutSquare_of_invertible_horizontal (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : ∀ a : Fin 2, C.IsInvertibleEdge
      (z.app _ (unitSquareEdge 0 a 1 a (by decide) le_rfl).edge)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := HomInitial.quasicategory_point.{u}
  have := CatTransfer.innerFibration_from C
  rw [isPushoutSquare_iff_isInitialExtension]
  refine isInitialExtension_of_isCoCartesianEdge_sides (p := stdSimplex.isTerminalObj₀.from C) z ?_
    fun a => isCoCartesianEdge_of_invertible ((yonedaEquiv_row z a).symm ▸ h a)
  rw [stdSimplex.isTerminalObj₀.hom_ext (z ≫ stdSimplex.isTerminalObj₀.from C)
    (snd _ _ ≫ stdSimplex.isTerminalObj₀.from _)]
  exact isInitialExtension_firstColumn_span _

/-- **A pushout square moves along an invertible map into the corner in which it starts.** -/
theorem exists_isPushoutSquare_of_invStruct {a v x y b : C _⦋0⦌} {c : Edge b a} (hc : c.InvStruct)
    {f : Edge a v} {g : Edge v y} {p : Edge a x} {q : Edge x y} {d : Edge a y} {p' : Edge b x}
    (t : Edge.CompStruct c p p') {τ₁ : Edge.CompStruct f g d} {τ₂ : Edge.CompStruct p q d}
    (h : IsPushoutSquare τ₁ τ₂) :
    ∃ (f' : Edge b v) (g' : Edge v y) (d' : Edge b y) (σ₁ : Edge.CompStruct f' g' d')
      (σ₂ : Edge.CompStruct p' q d'), IsPushoutSquare σ₁ σ₂ := by
  have := SSet.quasicategory₂_truncation (E := C)
  obtain ⟨r, hr₁, hr₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨⟨f', s⟩⟩ := Truncated.Quasicategory₂.fill21 c.toTruncated f.toTruncated
  obtain ⟨z, hz₁, hz₂⟩ := exists_square_map (Edge.CompStruct.compId (.ofTruncated f'))
    (Edge.CompStruct.ofTruncated s)
  obtain ⟨hrp, hrg, hrf, hrq⟩ := app_unitSquareEdge hr₁ hr₂
  obtain ⟨hzc, hzv, hzf', hzf⟩ := app_unitSquareEdge hz₁ hz₂
  obtain ⟨D, hD₂, hD₀, hDt⟩ := exists_rectangle_of_row (z := z) (r := r)
    (t := SSet.yonedaEquiv.symm t.simplex)
    (SSet.yonedaEquiv.injective (by rw [yonedaEquiv_column, yonedaEquiv_column, hrf]; exact hzf))
    (SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_row, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]; exact hzc))
    (SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_row, hrp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]))
  let w := stdSimplex.δ 1 ▷ (Δ[1] : SSet.{u}) ≫ D
  have hw : IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
    refine isPushoutSquare_outer ?_ ?_
    · rw [hD₂]
      refine isPushoutSquare_of_invertible_horizontal z fun a => ?_
      fin_cases a
      · exact ⟨hc.ofEq hzc.symm⟩
      · exact ⟨(Edge.InvStruct.invStructId v).ofEq hzv.symm⟩
    · rw [hD₀]
      exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map r)
        (τ₂ := (unitSquareTriangle 1 0).map r) hr₁ hr₂).2.2.2 h
  refine ⟨.ofTruncated f', exists_isPushoutSquare_of_sides hw ?_ ?_ ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 1 ≫ φ)) hDt).trans
      ((yonedaEquiv_δ_comp _ _).trans ((congrArg (C.δ 1) (Equiv.apply_symm_apply _ _)).trans t.d₁)))
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ (unitSquareEdge 0 0 0 1).edge) hD₂).trans hzf')
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      rfl)
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ (unitSquareEdge 1 0 1 1).edge) hD₀).trans hrq)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      rfl)

end InfinityCat
