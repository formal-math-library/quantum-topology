import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Edges between triples of arrows out of a point

For `N` over `S` and a point `σ` of `S` a vertex of the triples is an arrow `a` out of `σ` and a
point of `N` over its end.  A triangle of `S` at `σ` with an edge of `N` over its last side gives
an edge of triples from the first side to the long one.

## Main definitions and results

* `LanglandsTheory.TripleEdges.tripleVertex`: the triple of an arrow and a point over its end.
* `LanglandsTheory.TripleEdges.exists_tripleVertex_eq`: every vertex of the triples is one.
* `LanglandsTheory.TripleEdges.triangleEdge`: the edge of a triangle, with its two ends
  `LanglandsTheory.TripleEdges.δ_one_triangleEdge` and
  `LanglandsTheory.TripleEdges.δ_zero_triangleEdge`.
* `LanglandsTheory.TripleEdges.constantTriple_eq`: a triple at the constant arrow is evaluation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite InfinityCat

noncomputable section

namespace LanglandsTheory.TripleEdges

variable {S : SSet.{u}} (N : Over S)

/-- An end of the transpose of a map out of a product with the interval. -/
theorem curry_evalAt {T : SSet.{u}} (G : (Δ[1] : SSet.{u}) ⊗ T ⟶ S) (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    curry G ≫ SSet.evalAt S i = lift (SSet.const i) (𝟙 T) ≫ G := by
  rw [SSet.evalAt, comp_lift_assoc]
  trans lift (SSet.const i) (𝟙 T) ≫
      (Δ[1] ◁ curry G) ≫ (ihom.ev (Δ[1] : SSet.{u})).app S
  · rw [lift_whiskerLeft_assoc, SSet.comp_const, Category.comp_id, Category.id_comp]
  · rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]


/-- The triple of an arrow out of `σ` and a point of `N` over its end. -/
def tripleVertex (σ : (Δ[0] : SSet.{u}) ⟶ S) (a : (Δ[1] : SSet.{u}) ⟶ S)
    (ha : SSet.stdSimplex.δ 1 ≫ a = σ) (z : (Δ[0] : SSet.{u}) ⟶ N.left)
    (hz : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a) :
    (Δ[0] : SSet.{u}) ⟶ pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom :=
  pullback.lift
    (pullback.lift (𝟙 _) (curry (fst _ _ ≫ a)) (by
      rw [Category.id_comp, arrowSource_eq, curry_evalAt, ← ha, lift_fst_assoc]
      exact congrArg (· ≫ a) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j; rfl))))
    z (by
      rw [pullback.lift_snd_assoc, arrowTarget_eq, curry_evalAt, hz, lift_fst_assoc]
      exact congrArg (· ≫ a) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j; rfl)))

/-- Every vertex of the triples is an arrow with a point over its end. -/
theorem exists_tripleVertex_eq (σ : (Δ[0] : SSet.{u}) ⟶ S)
    (t : (Δ[0] : SSet.{u}) ⟶ pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom) :
    ∃ (a : (Δ[1] : SSet.{u}) ⟶ S) (ha : SSet.stdSimplex.δ 1 ≫ a = σ)
      (z : (Δ[0] : SSet.{u}) ⟶ N.left) (hz : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a),
      t = tripleVertex N σ a ha z hz := by
  let c := t ≫ pullback.fst _ _ ≫ pullback.snd σ (arrowSource S)
  let r : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  let a := r ≫ MonoidalClosed.uncurry c
  have hr : r ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have hr' : fst (Δ[1] : SSet.{u}) Δ[0] ≫ r = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hc : curry (fst _ _ ≫ a) = c := by
    rw [← Category.assoc, hr', Category.id_comp]
    exact MonoidalClosed.curry_uncurry c
  have hend : ∀ i : Fin 2, curry (fst _ _ ≫ a) ≫
      SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm i) = SSet.stdSimplex.δ (Fin.rev i) ≫ a := by
    intro i
    rw [curry_evalAt, lift_fst_assoc]
    exact congrArg (· ≫ a) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
      fin_cases j; fin_cases i <;> rfl))
  have ht₀ : t ≫ pullback.fst _ _ ≫ pullback.fst σ (arrowSource S) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have ha : SSet.stdSimplex.δ 1 ≫ a = σ := by
    refine (hend 0).symm.trans ?_
    rw [hc, ← arrowSource_eq]
    simp only [c, Category.assoc, ← pullback.condition]
    rw [← Category.assoc (pullback.fst _ _), ← Category.assoc t, ht₀, Category.id_comp]
  have hz : (t ≫ pullback.snd _ _) ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a := by
    refine Eq.trans ?_ (hend 1)
    rw [hc, ← arrowTarget_eq, Category.assoc, ← pullback.condition]
    simp only [c, Category.assoc]
  refine ⟨a, ha, t ≫ pullback.snd _ _, hz, pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_⟩
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [tripleVertex, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    exact hc.symm
  · simp only [tripleVertex, pullback.lift_snd]

/-- The square `(s, t) ↦ 0` for `s = 0` and `1 + t` for `s = 1` in the triangle. -/
def fanSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.1 = 0 then 0 else x.2.succ, fun x y h => by
    have h₁ := h.1
    have h₂ := h.2
    revert h₁ h₂
    revert x y
    decide⟩

/-- The edge of triples of a triangle at `σ` with an edge of `N` over its last side. -/
def triangleEdge (σ : (Δ[0] : SSet.{u}) ⟶ S) (t : (Δ[2] : SSet.{u}) ⟶ S)
    (ht : SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ t = σ) (e : (Δ[1] : SSet.{u}) ⟶ N.left)
    (he : e ≫ N.hom = SSet.stdSimplex.δ 0 ≫ t) :
    (Δ[1] : SSet.{u}) ⟶ pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom :=
  pullback.lift
    (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (curry (fanSquare ≫ t)) (by
      rw [arrowSource_eq, curry_evalAt, ← ht]
      simp only [← Category.assoc]
      exact congrArg (· ≫ t) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j <;> rfl))))
    e (by
      rw [pullback.lift_snd_assoc, arrowTarget_eq, curry_evalAt, he]
      simp only [← Category.assoc]
      exact congrArg (· ≫ t) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j <;> rfl)))

variable {N} {σ : (Δ[0] : SSet.{u}) ⟶ S} {t : (Δ[2] : SSet.{u}) ⟶ S}
  {ht : SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ t = σ} {e : (Δ[1] : SSet.{u}) ⟶ N.left}
  {he : e ≫ N.hom = SSet.stdSimplex.δ 0 ≫ t}

/-- An end of the edge of a triangle. -/
theorem δ_triangleEdge (i : Fin 2) (j : Fin 3)
    (h : (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ i ≫ fanSquare = fst _ _ ≫ SSet.stdSimplex.δ j)
    {a : (Δ[1] : SSet.{u}) ⟶ S} (ha : SSet.stdSimplex.δ j ≫ t = a)
    (ha₁ : SSet.stdSimplex.δ 1 ≫ a = σ) (z : (Δ[0] : SSet.{u}) ⟶ N.left)
    (hz : SSet.stdSimplex.δ i ≫ e = z) (hz' : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a) :
    SSet.stdSimplex.δ i ≫ triangleEdge N σ t ht e he = tripleVertex N σ a ha₁ z hz' := by
  refine pullback.hom_ext (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
  · simp only [triangleEdge, tripleVertex, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd]
    rw [← curry_natural_left, ← Category.assoc, h, Category.assoc, ha]
  · simp only [triangleEdge, tripleVertex, Category.assoc, pullback.lift_snd]
    exact hz

/-- The edge starts at the first side. -/
theorem δ_one_triangleEdge {a : (Δ[1] : SSet.{u}) ⟶ S} (ha : SSet.stdSimplex.δ 2 ≫ t = a)
    (ha₁ : SSet.stdSimplex.δ 1 ≫ a = σ) (z : (Δ[0] : SSet.{u}) ⟶ N.left)
    (hz : SSet.stdSimplex.δ 1 ≫ e = z) (hz' : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a) :
    SSet.stdSimplex.δ 1 ≫ triangleEdge N σ t ht e he = tripleVertex N σ a ha₁ z hz' := by
  refine δ_triangleEdge 1 2 ?_ ha ha₁ z hz hz'
  ext d x
  refine SSet.stdSimplex.ext _ _ fun j => ?_
  exact (by decide : ∀ (r : Fin 2) (q : Fin 1),
    (if r = 0 then (0 : Fin 3) else ((1 : Fin 2).succAbove q).succ) =
      (2 : Fin 3).succAbove r) ((SSet.stdSimplex.objEquiv x.1).toOrderHom j)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom j)

/-- The edge ends at the long side. -/
theorem δ_zero_triangleEdge {a : (Δ[1] : SSet.{u}) ⟶ S} (ha : SSet.stdSimplex.δ 1 ≫ t = a)
    (ha₁ : SSet.stdSimplex.δ 1 ≫ a = σ) (z : (Δ[0] : SSet.{u}) ⟶ N.left)
    (hz : SSet.stdSimplex.δ 0 ≫ e = z) (hz' : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a) :
    SSet.stdSimplex.δ 0 ≫ triangleEdge N σ t ht e he = tripleVertex N σ a ha₁ z hz' := by
  refine δ_triangleEdge 0 1 ?_ ha ha₁ z hz hz'
  ext d x
  refine SSet.stdSimplex.ext _ _ fun j => ?_
  exact (by decide : ∀ (r : Fin 2) (q : Fin 1),
    (if r = 0 then (0 : Fin 3) else ((0 : Fin 2).succAbove q).succ) =
      (1 : Fin 3).succAbove r) ((SSet.stdSimplex.objEquiv x.1).toOrderHom j)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom j)

variable (N) in
/-- The triple at the constant arrow is the one at which a map on the triples is evaluated. -/
theorem constantTriple_eq (z : (Δ[0] : SSet.{u}) ⟶ N.left) (hz : z ≫ N.hom = σ)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (ha : a = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ)
    (ha₁ : SSet.stdSimplex.δ 1 ≫ a = σ) (hz' : z ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a) :
    tripleVertex N σ a ha₁ z hz' =
      pullback.lift (𝟙 _) z (by rw [hz, Category.id_comp]) ≫ constantTriple N σ := by
  subst ha
  refine pullback.hom_ext (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
  · simp only [tripleVertex, constantTriple, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd, Category.id_comp]
    rw [constantArrows, ← curry_natural_left, whiskerLeft_snd]
    exact congrArg curry ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  · simp only [tripleVertex, constantTriple, Category.assoc, pullback.lift_snd]

end LanglandsTheory.TripleEdges

end
