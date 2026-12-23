import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquarePasting

/-!
# Pullback squares and pushout squares in stable ∞-categories

In a stable ∞-category every pushout square is a pullback square, and conversely, whether or not
one of its corners is zero (Lurie, *Higher algebra*, Proposition 1.1.3.4).  To a pushout square
one adjoins on the right the cofibre square of its right edge; the outer square of the rectangle
is then a pushout square with a zero corner, hence a pullback square, and cancellation leaves a
pullback square on the left.

## Main results

* `InfinityCat.isPushoutSquare_transposition_iff`, `InfinityCat.isPullbackSquare_transposition_iff`:
  pushout and pullback squares are symmetric in their two coordinates.
* `InfinityCat.isPullbackSquare_left`: cancellation of pullback squares.
* `InfinityCat.exists_rectangle`: squares with a common edge form a rectangle.
* `InfinityCat.isPullbackSquare_iff_isPushoutSquare_of_stable`: the two classes agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C : SSet.{u}}

/-- The interchange of the coordinates is an involution. -/
theorem squareTransposition_comp_self :
    squareTransposition.{u} ≫ squareTransposition = 𝟙 _ := by
  ext d x <;> rfl

/-- The interchange of the coordinates commutes with reversal. -/
theorem opSquare_transposition (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    opSquare (squareTransposition ≫ z) = squareTransposition ≫ opSquare z := by
  ext d ⟨s, t⟩
  refine congrArg (fun v => opObjEquiv.symm (z.app d v)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

variable [Quasicategory C]

/-- The interchange of the coordinates keeps pushout squares. -/
theorem isPushoutSquare_transposition (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (squareTransposition ≫ z))
      ((unitSquareTriangle 1 0).map (squareTransposition ≫ z)) := by
  rw [isPushoutSquare_iff_isInitialExtension] at h ⊢
  let f : (squareSpan : SSet.{u}) ⟶ (squareSpan : SSet.{u}) :=
    Subcomplex.lift (squareSpan.ι ≫ squareTransposition) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2.symm)
  have hf : f ≫ f = 𝟙 _ := by
    ext d x
    rfl
  have : IsIso f := ⟨f, hf, hf⟩
  have : IsIso (squareTransposition.{u}) :=
    ⟨_, squareTransposition_comp_self, squareTransposition_comp_self⟩
  have sq : IsPushout f squareSpan.{u}.ι squareSpan.ι squareTransposition :=
    IsPushout.of_horiz_isIso ⟨rfl⟩
  refine IsInitialExtension.of_isPushout sq ?_
  rwa [← Category.assoc, squareTransposition_comp_self, Category.id_comp]

/-- **Pushout squares are symmetric in their two coordinates.** -/
theorem isPushoutSquare_transposition_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (squareTransposition ≫ z))
        ((unitSquareTriangle 1 0).map (squareTransposition ≫ z)) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  refine ⟨fun h => ?_, isPushoutSquare_transposition z⟩
  have := isPushoutSquare_transposition _ h
  rwa [← Category.assoc, squareTransposition_comp_self, Category.id_comp] at this

/-- **Pullback squares are symmetric in their two coordinates.** -/
theorem isPullbackSquare_transposition_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (squareTransposition ≫ z))
        ((unitSquareTriangle 1 0).map (squareTransposition ≫ z)) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare, opSquare_transposition, isPushoutSquare_transposition_iff,
    ← isPullbackSquare_iff_opSquare]

/-- **Cancellation of pullback squares**: if the right and the outer square of a rectangle are
pullback squares, so is the left square. -/
theorem isPullbackSquare_left {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hr : IsPullbackSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D)))
    (ho : IsPullbackSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  let D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C.op :=
    lift (fst _ _ ≫ (stdSimplexOpIso 2).inv) (snd _ _ ≫ intervalReverse) ≫ opPair _ _ ≫
      opFunctor.map D
  have hD : ∀ i : Fin 3, stdSimplex.δ i ▷ (Δ[1] : SSet.{u}) ≫ D' =
      squareTransposition ≫ opSquare (stdSimplex.δ i.rev ▷ (Δ[1] : SSet.{u}) ≫ D) := fun i => by
    ext d x
    refine congrArg (fun v => opObjEquiv.symm (D.app _ v)) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun l => Fin.rev_succAbove _ _
  rw [isPullbackSquare_iff_opSquare, ← isPushoutSquare_transposition_iff] at hr ho ⊢
  rw [show (2 : Fin 3) = (0 : Fin 3).rev from rfl, ← hD]
  rw [show (0 : Fin 3) = (2 : Fin 3).rev from rfl, ← hD] at hr
  rw [show (1 : Fin 3) = (1 : Fin 3).rev from rfl, ← hD] at ho
  exact isPushoutSquare_right hr ho

/-- **Two squares with a common edge form a rectangle.** -/
theorem exists_rectangle (z r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      stdSimplex.δ 2 ▷ Δ[1] ≫ D = z ∧ stdSimplex.δ 0 ▷ Δ[1] ≫ D = r := by
  let T := (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).unionProd (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
  have hT : T = omitColumn 2 ⊔ omitColumn 0 := by
    ext d ⟨a, b⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).trans ⟨fun h => ?_, fun h => Or.inr fun hu => ?_⟩
    · rcases h with h | h
      · exact h.elim
      · by_cases h₂ : ∃ l, stdSimplex.asOrderHom a l = 2
        · obtain ⟨l, hl⟩ := h₂
          refine Or.inr fun m hm => h (Set.eq_univ_of_forall fun k => ?_)
          fin_cases k
          exacts [Or.inl ⟨m, hm⟩, Or.inr rfl, Or.inl ⟨l, hl⟩]
        · exact Or.inl fun l hl => h₂ ⟨l, hl⟩
    · rcases h with h | h
      · rcases (Set.eq_univ_iff_forall.1 hu) 2 with ⟨l, hl⟩ | hl
        exacts [h l hl, absurd hl (by decide)]
      · rcases (Set.eq_univ_iff_forall.1 hu) 0 with ⟨l, hl⟩ | hl
        exacts [h l hl, absurd hl (by decide)]
  obtain ⟨f, h₁, h₂⟩ := exists_glue (omitColumn 2) (omitColumn 0) T hT.le
    (Subfunctor.ι _ ≫ columnRetraction 2 ≫ z) (Subfunctor.ι _ ≫ columnRetraction 0 ≫ r)
    (by
      rintro d ⟨a, b⟩ h₂ h₀
      have key : ∀ x : Fin 3, x ≠ 2 → x ≠ 0 → x = 1 := by decide
      have e₁ : (columnRetraction 2).app d (a, b) =
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))).app d b :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun l =>
          (congrArg (![0, 1, 1] : Fin 3 → Fin 2) (key _ (h₂ l) (h₀ l))).trans rfl) rfl
      have e₀ : (columnRetraction 0).app d (a, b) =
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))).app d b :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun l =>
          (congrArg (![0, 0, 1] : Fin 3 → Fin 2) (key _ (h₂ l) (h₀ l))).trans rfl) rfl
      exact ((congrArg (z.app d) e₁).trans (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app d b) h)
        ).trans (congrArg (r.app d) e₀).symm)
  obtain ⟨D, hD⟩ := exists_inner_extension
    (innerAnodyneExtensions_unionProd_ι' _ _
      (fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions (by decide) (by decide)))) f
  have hDf : ∀ d x (hx : x ∈ T.obj d), D.app d x = f.app d ⟨x, hx⟩ := fun d x hx =>
    congrArg (fun φ : (T : SSet.{u}) ⟶ C => φ.app d ⟨x, hx⟩) hD
  refine ⟨D, ?_, ?_⟩
  · ext d p
    have hm : (stdSimplex.δ 2 ▷ (Δ[1] : SSet.{u})).app d p ∈ (omitColumn 2).obj d :=
      fun l => Fin.succAbove_ne (2 : Fin 3) _
    refine (hDf d _ (hT.ge _ (Or.inl hm))).trans ((h₁ d _ _ hm).trans ?_)
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] =>
      z.app d (φ.app d p)) (columnInclusion_retraction 2)
  · ext d p
    have hm : (stdSimplex.δ 0 ▷ (Δ[1] : SSet.{u})).app d p ∈ (omitColumn 0).obj d :=
      fun l => Fin.succAbove_ne (0 : Fin 3) _
    refine (hDf d _ (hT.ge _ (Or.inr hm))).trans ((h₂ d _ _ hm).trans ?_)
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] =>
      r.app d (φ.app d p)) (columnInclusion_retraction 0)

omit [Quasicategory C]

/-- In a stable ∞-category a pushout square is a pullback square. -/
theorem isPullbackSquare_of_isPushoutSquare_of_stable (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := hC.quasicategory
  obtain ⟨r₀, hr₀, hzero, hpo⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map z)
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle z (squareTransposition ≫ r₀) (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr₀.symm.trans ?_))
    · exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (r₀.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  rw [← hD₂] at h ⊢
  refine isPullbackSquare_left ?_ ?_
  · rw [hD₀, isPullbackSquare_transposition_iff]
    exact (isPullbackSquare_iff_isPushoutSquare hC r₀ hzero).2 hpo
  · rw [← isPullbackSquare_transposition_iff]
    refine (isPullbackSquare_iff_isPushoutSquare hC _ ?_).2 ?_
    · have e : (squareTransposition ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ D).app _ (unitSquareVertex 0 1) =
          r₀.app _ (unitSquareVertex 0 1) := by
        refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
          φ.app _ (unitSquareVertex 1 0)) hD₀)
        exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => rfl))
      exact e.symm ▸ hzero
    · rw [isPushoutSquare_transposition_iff]
      exact isPushoutSquare_outer h (by rw [hD₀, isPushoutSquare_transposition_iff]; exact hpo)

/-- **In a stable ∞-category the pullback squares are the pushout squares**
(Lurie, *Higher algebra*, Proposition 1.1.3.4). -/
theorem isPullbackSquare_iff_isPushoutSquare_of_stable (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine ⟨fun h => ?_, isPullbackSquare_of_isPushoutSquare_of_stable hC z⟩
  rw [isPushoutSquare_iff_opSquare]
  exact isPullbackSquare_of_isPushoutSquare_of_stable (isStableCategory_op hC) _
    ((isPullbackSquare_iff_opSquare z).1 h)

end InfinityCat
