import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The square, its span and the contraction to the last corner

In the square `Δ[1] ⊗ Δ[1]`, with the first coordinate read from left to right and the second
downwards, the two sides out of the first corner form a span, isomorphic to the horn `Λ[2, 0]`.
The square contracts onto its last corner by taking maxima.

## Main definitions and results

* `InfinityCat.squareSpan`: the span in the square.
* `InfinityCat.squareSpanIsoHorn`: it is the horn `Λ[2, 0]`.
* `InfinityCat.squareCollapse`: the contraction onto the last corner.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The two sides of the square out of its first corner. -/
def squareSpan : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.1 l = 0) ∨ ∀ l, stdSimplex.asOrderHom x.2 l = 0}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- The point of the horn over a point of the span. -/
def spanPoint (a b : Fin 2) : Fin 3 :=
  if a = 1 then 1 else if b = 1 then 2 else 0

/-- The span maps to the horn. -/
def spanToHorn : (squareSpan.{u} : SSet.{u}) ⟶ Λ[2, 0] where
  app d := ↾fun x => ⟨stdSimplex.objMk
    ⟨fun l => spanPoint (stdSimplex.asOrderHom x.1.1 l) (stdSimplex.asOrderHom x.1.2 l),
      fun i j hij => by
        have h₁ := (stdSimplex.asOrderHom x.1.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom x.1.2).monotone hij
        rcases x.2 with h | h
        · have key : ∀ b b' : Fin 2, b ≤ b' → spanPoint 0 b ≤ spanPoint 0 b' := by decide
          simpa [h] using key _ _ h₂
        · have key : ∀ b b' : Fin 2, b ≤ b' → spanPoint b 0 ≤ spanPoint b' 0 := by decide
          simpa [h] using key _ _ h₁⟩, by
    intro hu
    rcases x.2 with h | h
    · rcases (Set.eq_univ_iff_forall.1 hu) 1 with ⟨l, hl⟩ | hl
      · have key : ∀ b : Fin 2, spanPoint 0 b ≠ 1 := by decide
        exact key _ ((congrArg (fun a => spanPoint a _) (h l)).symm.trans hl)
      · exact absurd hl (by decide)
    · rcases (Set.eq_univ_iff_forall.1 hu) 2 with ⟨l, hl⟩ | hl
      · have key : ∀ b : Fin 2, spanPoint b 0 ≠ 2 := by decide
        exact key _ ((congrArg (fun a => spanPoint _ a) (h l)).symm.trans hl)
      · exact absurd hl (by decide)⟩
  naturality _ _ _ := rfl

/-- The horn maps to the span. -/
def hornToSpan : (Λ[2, 0] : SSet.{u}) ⟶ (squareSpan.{u} : SSet.{u}) where
  app d := ↾fun y =>
    let f (k : Fin 3) (hk : k ≠ 0) : (Δ[1] : SSet.{u}).obj d := stdSimplex.objMk
      ⟨fun l => if stdSimplex.asOrderHom y.1 l = k then 1 else 0, fun i j hij => by
        have h := (stdSimplex.asOrderHom y.1).monotone hij
        have key : ∀ a a' : Fin 3, a ≤ a' → ¬ (a = 1 ∧ a' = 2) →
            (if a = k then (1 : Fin 2) else 0) ≤ if a' = k then 1 else 0 := by
          fin_cases k <;> first | exact absurd rfl hk | decide
        exact key _ _ h fun e => y.2 (Set.eq_univ_of_forall fun m => by
          fin_cases m; exacts [Or.inr rfl, Or.inl ⟨i, e.1⟩, Or.inl ⟨j, e.2⟩])⟩
    ⟨(f 1 (by decide), f 2 (by decide)), by
      by_cases h : ∃ l, stdSimplex.asOrderHom y.1 l = 1
      · obtain ⟨i, hi⟩ := h
        refine Or.inr fun l => ?_
        refine if_neg fun hl => y.2 (Set.eq_univ_of_forall fun m => ?_)
        fin_cases m
        exacts [Or.inr rfl, Or.inl ⟨i, hi⟩, Or.inl ⟨l, hl⟩]
      · exact Or.inl fun l => if_neg fun hl => h ⟨l, hl⟩⟩
  naturality _ _ _ := rfl

/-- The span in the square is the horn `Λ[2, 0]`. -/
def squareSpanIsoHorn : (squareSpan.{u} : SSet.{u}) ≅ Λ[2, 0] where
  hom := spanToHorn
  inv := hornToSpan
  hom_inv_id := by
    ext d ⟨⟨a, b⟩, h⟩
    have key : ∀ s t : Fin 2, (s = 0 ∨ t = 0) →
        (if spanPoint s t = 1 then (1 : Fin 2) else 0) = s ∧
          (if spanPoint s t = 2 then (1 : Fin 2) else 0) = t := by decide
    refine Subtype.ext (Prod.ext ?_ ?_) <;> refine stdSimplex.ext _ _ fun l => ?_
    · exact (key _ _ (h.imp (fun h => h l) fun h => h l)).1
    · exact (key _ _ (h.imp (fun h => h l) fun h => h l)).2
  inv_hom_id := by
    ext d ⟨y, hy⟩
    have key : ∀ k : Fin 3,
        spanPoint (if k = 1 then 1 else 0) (if k = 2 then 1 else 0) = k := by decide
    exact Subtype.ext (stdSimplex.ext _ _ fun l => key _)

/-- The maximum of two vertices of the interval. -/
def maxHom : Fin 2 × Fin 2 →o Fin 2 :=
  ⟨fun p => max p.1 p.2, fun _ _ h => max_le_max h.1 h.2⟩

/-- The contraction of the square onto its last corner. -/
noncomputable def squareCollapse :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ mapOfPair maxHom)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mapOfPair maxHom)

/-- At the time `0` the contraction is the identity. -/
theorem ι₀_squareCollapse : ι₀ ≫ squareCollapse.{u} = 𝟙 _ := by
  ext d ⟨a, b⟩ <;> refine stdSimplex.ext _ _ fun l => ?_ <;>
    exact max_eq_left (Fin.zero_le _)

/-- At the time `1` the contraction is constant at the last corner. -/
theorem ι₁_squareCollapse :
    ι₁ ≫ squareCollapse.{u} = const (unitSquareVertex 1 1) := by
  ext d ⟨a, b⟩ <;> refine stdSimplex.ext _ _ fun l => ?_ <;>
    exact max_eq_right (Fin.le_last _)

end InfinityCat
