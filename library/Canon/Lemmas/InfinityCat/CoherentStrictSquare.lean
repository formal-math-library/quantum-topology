import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CatLimits.StrictCone
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Strict squares and their cones in a coherent nerve

A commutative square in the category underlying a simplicial category, given as a functor on
`Fin 2 × Fin 2`, gives a square of the coherent nerve.  Every map `q` of a shape to the square
gives a diagram, and a corner below all values of `q` gives a strict cone over it.

## Main definitions and results

* `CoherentNerve.strictSquare S`, `CoherentNerve.squareDiagram S q`, `CoherentNerve.squareCone`.
* `CoherentNerve.cospanCollapse_apply`: the vertices of the collapse of the cylinder on a cospan.
* `CoherentNerve.eHomWhiskerLeft_app`: postcomposition on simplices.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Postcomposition with a map, on simplices. -/
theorem eHomWhiskerLeft_app (X : C) {Y Y' : C} (g : Y ⟶ Y') (d : SimplexCategoryᵒᵖ)
    (x : (sHom X Y).obj d) :
    (eHomWhiskerLeft SSet X g).app d x = sComp x (constSimplex g d) := by
  refine congrArg (fun y => (sHomComp X Y Y').app d (x, y)) ?_
  exact (congrArg ((eHomEquiv SSet g).app d) (Subsingleton.elim (α := PUnit) _ _)).trans
    (NatTrans.naturality_apply (eHomEquiv SSet g) (d.unop.const ⦋0⦌ 0).op PUnit.unit)

variable (S : Fin 2 × Fin 2 ⥤ C)

/-- The vertices of a simplex of the square. -/
def squareVertices {d : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{w}) ⊗ Δ[1] : SSet.{w}).obj d) :
    Fin (d.unop.len + 1) →o Fin 2 × Fin 2 :=
  (stdSimplex.asOrderHom x.1).prod (stdSimplex.asOrderHom x.2)

/-- The square of the coherent nerve given by a commutative square. -/
noncomputable def strictSquare :
    ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d ((squareVertices x).monotone.functor ⋙ S)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ ((squareVertices x).monotone.functor ⋙ S)

variable {K K' : SSet.{v}} (q : K ⟶ Δ[1] ⊗ Δ[1])

/-- The diagram given by a commutative square and a map of the shape to the square. -/
noncomputable def squareDiagram :
    SSet.uliftFunctor.{max u v, v}.obj K ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d ((squareVertices (q.app d x.down)).monotone.functor ⋙ S)
  naturality d d' θ := by
    ext x
    exact (congrArg (fun y => (ofNerve C).app d' ((squareVertices y).monotone.functor ⋙ S))
        (NatTrans.naturality_apply q θ x.down)).trans
      (NatTrans.naturality_apply (ofNerve C) θ
        ((squareVertices (q.app d x.down)).monotone.functor ⋙ S))

/-- A restricted diagram is the diagram of the composite. -/
theorem map_comp_squareDiagram (f : K' ⟶ K) {q' : K' ⟶ Δ[1] ⊗ Δ[1]} (h : f ≫ q = q') :
    SSet.uliftFunctor.{max u v, v}.map f ≫ squareDiagram S q = squareDiagram S q' := by
  subst h
  rfl

/-- A corner lies below all values of a map to the square. -/
def IsBelow (c : Fin 2 × Fin 2) : Prop :=
  ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d) (l : Fin (d.unop.len + 1)),
    c ≤ squareVertices (q.app d x) l

/-- The images of equal corners under a square. -/
theorem sigma_constSimplex_congr {c : Fin 2 × Fin 2} {y y' : Fin 2 × Fin 2} (e : y = y')
    (h : c ≤ y) (h' : c ≤ y') (d : SimplexCategoryᵒᵖ) :
    (⟨S.obj y, constSimplex (S.map (homOfLE h)) d⟩ : Σ b : C, (sHom (S.obj c) b).obj d) =
      ⟨S.obj y', constSimplex (S.map (homOfLE h')) d⟩ := by
  subst e
  rfl

/-- The strict cone with apex at a corner below all values. -/
noncomputable def squareCone (c : Fin 2 × Fin 2) (hc : IsBelow q c) :
    StrictCone (squareDiagram S q) (S.obj c) where
  app {_} σ j {d} _ := constSimplex (S.map (homOfLE (hc σ j.down))) d
  app_map {_} σ j {_ _} θ _ := (map_constSimplex _ θ).symm
  app_comp {e} σ i j {d} s w := by
    have hij : i.down ≤ j.down := (w.obj 0).left_le j (w.obj 0).right
    refine Eq.trans ?_ (congrArg (sComp _) (constMap_app
      (CoherentNerve.down.{v} _ ⋙ (squareVertices (q.app e σ)).monotone.functor ⋙ S)
      (SimplicialThickening.mk i) (SimplicialThickening.mk j) hij d w)).symm
    refine Eq.trans ?_ (sHomComp_constSimplex _ _ d).symm
    exact congrArg (constSimplex · d) ((congrArg S.map (Subsingleton.elim _ _)).trans
      (S.map_comp (homOfLE (hc σ i.down)) (homOfLE ((squareVertices (q.app e σ)).monotone hij))))
  app_push {e e'} φ σ j {d} _ :=
    (sigma_constSimplex_congr S
      (congrArg (fun y => squareVertices y j.down) (NatTrans.naturality_apply q φ σ))
      (hc (K.map φ σ) j.down) (hc σ (φ.unop.toOrderHom j.down)) d :)

/-- The upper left and lower right corners of the square, seen from the cospan. -/
def cospanCorner : Fin 3 → Fin 2 × Fin 2 := ![(1, 0), (0, 1), (1, 1)]

/-- The vertices of the collapse of the cylinder on the cospan. -/
theorem cospanCollapse_apply {d : SimplexCategoryᵒᵖ} (y : (Λ[2, 2] : SSet.{w}).obj d)
    (t : (Δ[1] : SSet.{w}).obj d) (l : Fin (d.unop.len + 1)) :
    squareVertices (cospanCollapse.app d (y, t)) l =
      (min (cospanCorner (stdSimplex.asOrderHom y.1 l)).1 (stdSimplex.asOrderHom t l),
        min (cospanCorner (stdSimplex.asOrderHom y.1 l)).2 (stdSimplex.asOrderHom t l)) := by
  have key : ∀ (a b : Fin 2),
      (b, min a b) = (min (cospanCorner ((1 : Fin 3).succAbove a)).1 b,
          min (cospanCorner ((1 : Fin 3).succAbove a)).2 b) ∧
        (min a b, b) = (min (cospanCorner ((0 : Fin 3).succAbove a)).1 b,
          min (cospanCorner ((0 : Fin 3).succAbove a)).2 b) := by
    decide
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ : (∃ x, horn₂₂.ι₀₂.app d x = y) ∨ ∃ x, horn₂₂.ι₁₂.app d x = y := by
    obtain ⟨c, hc, h⟩ : ∃ c : Fin 3, c ≠ 2 ∧ ∀ l, stdSimplex.asOrderHom y.1 l ≠ c := by
      by_contra hne
      push Not at hne
      exact y.2 (Set.eq_univ_of_forall fun c => if hc : c = 2 then Or.inr hc else Or.inl (hne c hc))
    obtain ⟨x, hx⟩ : ∃ x : (Δ[1] : SSet.{w}).obj d, (horn.ι (2 : Fin 3) c hc).app d x = y := by
      refine ⟨stdSimplex.objMk ((⟨Fin.predAbove (if c = 0 then 0 else 1 : Fin 2),
        Fin.predAbove_right_monotone _⟩ : Fin 3 →o Fin 2).comp (stdSimplex.asOrderHom y.1)),
        Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun l => ?_))))⟩
      have key₂ : ∀ c a : Fin 3, c ≠ 2 → a ≠ c →
          c.succAbove (Fin.predAbove (if c = 0 then 0 else 1 : Fin 2) a) = a := by decide
      exact key₂ c _ hc (h l)
    fin_cases c
    · exact Or.inr ⟨x, hx⟩
    · exact Or.inl ⟨x, hx⟩
    · exact absurd rfl hc
  · refine (congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{w}).obj d => squareVertices z l)
      (congrArg (fun g : ((Δ[1] : SSet.{w}) ⊗ Δ[1] : SSet.{w}) ⟶ _ => g.app d (x, t)) ι₀₂_cospanCollapse)).trans ?_
    exact (key (stdSimplex.asOrderHom x l) (stdSimplex.asOrderHom t l)).1
  · refine (congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{w}).obj d => squareVertices z l)
      (congrArg (fun g : ((Δ[1] : SSet.{w}) ⊗ Δ[1] : SSet.{w}) ⟶ _ => g.app d (x, t)) ι₁₂_cospanCollapse)).trans ?_
    exact (key (stdSimplex.asOrderHom x l) (stdSimplex.asOrderHom t l)).2

end CoherentNerve
