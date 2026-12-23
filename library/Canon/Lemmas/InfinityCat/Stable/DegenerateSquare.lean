import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Relative
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.InfinityCat.InitialDegenerateEdge
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.SSet.NerveSquare

/-!
# Degenerate squares are pushout squares

A square that does not depend on one of its coordinates is a pushout square: along the side at
the start of that coordinate it is an initial extension, as a vertex is initial over the diagrams
on one of the two ends of the interval, and so it is one along the span.

## Main results

* `InfinityCat.isPushoutSquareMap_iff`: pushout squares read on the two halves of the square.
* `InfinityCat.isPushoutSquareMap_snd`, `InfinityCat.isPushoutSquareMap_fst`: a degenerate square
  is a pushout square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

open SSet.Subcomplex (unionProd mem_unionProd_iff)
open CoherentNerve.Chains (mem_horn_one_iff)

variable {C : SSet.{u}}

/-- The two readings of the halves of a square agree. -/
theorem squareTriangle_eq (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareTriangle z 1 = ((unitSquareTriangle 0 1).map z).simplex ∧
      squareTriangle z 0 = ((unitSquareTriangle 1 0).map z).simplex := by
  constructor <;>
  · rw [squareTriangle, SSet.yonedaEquiv_comp, Edge.CompStruct.map_simplex]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    · exact SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl

/-- A square is a pushout square when its two halves form one. -/
theorem isPushoutSquareMap_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquareMap z ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, h⟩
    exact (NerveSquare.isPushoutSquare_congr
      (h₁.trans (squareTriangle_eq z).1) (h₂.trans (squareTriangle_eq z).2)).2.2.1 h
  · intro h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, (squareTriangle_eq z).1.symm,
      (squareTriangle_eq z).2.symm, h⟩

/-- The side of the square where the first coordinate is zero. -/
def firstColumn : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1 l = 0}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

variable [Quasicategory C]

/-- A degenerate square is an initial extension of the side at which it starts. -/
theorem isInitialExtension_firstColumn (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsInitialExtension firstColumn.ι (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let U := unionProd.{u} Λ[1, 0] D
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (b : (Δ[1] : SSet.{u}).obj d) (x : (U : SSet.{u}).obj d),
      (((x.1.1, b), x.1.2) : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈
        (firstColumn.unionProd D).obj d := by
    intro d b x
    exact (mem_unionProd_iff _ _ _).2 (((mem_unionProd_iff _ _ _).1 x.2).imp id (mem_horn_one_iff 0 _).1)
  let v : (Δ[1] : SSet.{u}) ⊗ (U : SSet.{u}) ⟶ C :=
    { app := fun d => ↾fun p => f.app d ⟨((p.2.1.1, p.1), p.2.1.2), hmem d p.1 p.2⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact NatTrans.naturality_apply f θ
          ⟨((p.2.1.1, p.1), p.2.1.2), hmem d p.1 p.2⟩ }
  have hedge : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n 0)) ≫
      unionProd.ι₁ Λ[1, 0] D ≫ curry v) =
      ((ihom (Δ[1] : SSet.{u})).obj C).σ 0 (SSet.diagramVertex e) := by
    rw [← SSet.yonedaEquiv_const_one, ← curry_natural_left, ← curry_natural_left]
    refine congrArg SSet.yonedaEquiv (uncurry_injective ?_)
    rw [uncurry_curry]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (p.2, p.1)) hf).trans rfl
  obtain ⟨l, hl, -⟩ := exists_lift_unionProd_of_edge
    (CatTransfer.innerFibration_from ((ihom (Δ[1] : SSet.{u})).obj C)) n (curry v)
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (hedge.symm ▸ HomInitial.isCoCartesianEdge_degenerate rfl)
  refine ⟨lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ uncurry l, ?_⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨⟨⟨a, b⟩, t⟩, hp⟩ := p
  have ht : ((a, t) : ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈ U.obj d := by
    exact (mem_unionProd_iff _ _ _).2
      (((mem_unionProd_iff _ _ _).1 hp).imp id (mem_horn_one_iff 0 _).2)
  have e' := congrArg uncurry hl
  rw [uncurry_natural_left, uncurry_curry] at e'
  exact congrArg (fun φ => φ.app d (b, ⟨(a, t), ht⟩)) e'

/-- The side at the start of the interval, in the span. -/
theorem isInitialExtension_firstColumn_span (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsInitialExtension squareSpan.ι (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  let z := snd (Δ[1] : SSet.{u}) Δ[1] ≫ e
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hj : ∀ d, Function.Injective (j.app d) := fun d a b h => congrArg Prod.fst h
  have hT : firstColumn.preimage j = (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) := by
    ext d a
    exact (mem_horn_one_iff 0 a).symm
  have hsup : firstColumn ⊔ Subcomplex.range j = squareSpan := by
    ext d ⟨a, b⟩
    constructor
    · rintro (h | ⟨y, hy⟩)
      · exact Or.inl h
      · exact Or.inr fun l => by rw [← hy]; rfl
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨a, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (h l).symm)⟩
  have hvert : IsInitialExtension (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι (j ≫ z) := by
    rw [isInitialExtension_iff_unionProd]
    intro n f hf
    obtain ⟨l, hl, -⟩ := exists_lift_unionProd_of_edge (CatTransfer.innerFibration_from C) n f
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        rw [hf]
        change IsCoCartesianEdge _ (SSet.yonedaEquiv (j ≫ snd _ _ ≫ e))
        rw [← Category.assoc, lift_snd, SSet.const_comp, SSet.yonedaEquiv_const_one]
        exact HomInitial.isCoCartesianEdge_degenerate rfl)
    exact ⟨l, hl⟩
  have hs := hvert.sup_range j hj firstColumn hT
  have h := IsInitialExtension.of_comp (k := (firstColumn ⊔ Subcomplex.range j).ι)
    (by rw [Subcomplex.homOfLE_ι]; exact isInitialExtension_firstColumn e) hs
  rw [hsup] at h
  exact h

/-- A degenerate square is a pushout square. -/
theorem isPushoutSquareMap_snd (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPushoutSquareMap (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) :=
  (isPushoutSquareMap_iff _).2 ((isPushoutSquare_iff_isInitialExtension _).2
    (isInitialExtension_firstColumn_span e))

/-- A square that does not depend on its second coordinate is a pushout square. -/
theorem isPushoutSquareMap_fst (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPushoutSquareMap (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  rw [isPushoutSquareMap_iff, ← show squareTransposition ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ e =
    fst (Δ[1] : SSet.{u}) Δ[1] ≫ e from lift_snd_assoc _ _ _]
  exact isPushoutSquare_transposition _ ((isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd e))

end InfinityCat
