import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartSquares
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LineDecompositions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.BaseChange

/-!
# The stack of the decompositions of the strands of a web into lines

Let a quotient stack have a map to the quotient stack of a web. The strands of the edges give vector
bundles on it, and their decompositions into lines form a smooth affine scheme over every chart.

## Main definitions

* `WebsterWilliamson.Web.decompositions W ψ`: the stack of the decompositions.
* `WebsterWilliamson.Web.ofDecompositions W ψ`: the projection.
* `WebsterWilliamson.Web.decompositionsMap W ψ θ`: the base change along a map of stacks.
* `WebsterWilliamson.Web.decompositionsTranslation W ψ θ`: the square commutes.
* `WebsterWilliamson.Web.decompositionAdjunction F ψ`: the fibre products with the charts.

## Main results

* `WebsterWilliamson.Web.isUniversal_ofDecompositions`: the fibre over a point.
* `WebsterWilliamson.Web.isIso_mateEquiv_decompositionSquare`: the fibre products with the charts
  commute with base change.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace Web

variable {N : ℕ} (W : Web N) {k : Type} [CommRing k] {T : QuotientStack k}
  (ψ : QuotientStack.Map T (W.stack k))

/-- The stack of the decompositions of the strands into lines, over a stack with a map to that of
the web. -/
def decompositions : QuotientStack k :=
  QuotientStack.mk T.group
    { obj A := T.space.obj A × ∀ x, LineDecomposition (W.edge x) A
      map f := ↾Prod.map (T.space.map f) fun d x ↦ (d x).map f.hom.toRingHom }
    (fun A ↦
      letI := T.2.2.2.1 A
      { smul g x := (g • x.1, fun e ↦ W.group A (ψ.onGroup A g) e • x.2 e)
        one_smul x := Prod.ext (one_smul _ _) (funext fun e ↦
          (congrArg (· • x.2 e) congr(W.group A $(map_one (ψ.onGroup A)) e)).trans (one_smul _ _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _) (funext fun e ↦
          (congrArg (· • x.2 e) congr(W.group A $(map_mul (ψ.onGroup A) g h) e)).trans
            (mul_smul _ _ _)) })
    (fun f g x ↦ Prod.ext (T.space_map_smul f g x.1)
      (funext fun e ↦ (LineDecomposition.map_smul f.hom.toRingHom _ _).trans
        (congrArg (· • _) congr(W.group _ $((ψ.onGroup_mapGroup f.hom g).symm) e))))

/-- The projection of the stack of the decompositions. -/
def ofDecompositions : QuotientStack.Map (W.decompositions ψ) T where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- Universal decompositions give the fibre over a point. -/
theorem isUniversal_ofDecompositions_of_existsUnique {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {u : ∀ e, LineDecomposition (W.edge e) B}
    (hu : ∀ {C : Type} [CommRing C] [Algebra A C] (d : ∀ e, LineDecomposition (W.edge e) C),
      ∃! l : B →ₐ[A] C, ∀ e, (u e).map l.toRingHom = d e) (y : T.Points A) :
    (W.ofDecompositions ψ).IsUniversal y
      ((mapPoint (IsScalarTower.toAlgHom k A B) y, u) : T.Points B × _) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨x', d⟩ : T.Points C × ∀ x, LineDecomposition (W.edge x) C := x'
    let h' : T.Group C := h'
    have hx' : h' • x' = mapPoint f y := hx'
    let : Algebra A C := f.toRingHom.toAlgebra
    have : IsScalarTower k A C := .of_algHom f
    obtain ⟨l, hl, hl'⟩ := hu fun e ↦ W.group C (ψ.onGroup C h') e • d e
    have hf : (l.restrictScalars k).comp (IsScalarTower.toAlgHom k A B) = f :=
      AlgHom.ext l.commutes
    refine ⟨(l.restrictScalars k, h'), ⟨hf, Prod.ext ?_ (funext fun e ↦ (hl e).symm), ?_⟩, ?_⟩
    · exact hx'.trans ((congrArg (mapPoint · y) hf.symm).trans (mapPoint_comp _ _ _))
    · exact (congrArg (· * h') (map_one _)).trans (one_mul _)
    · rintro ⟨σ, g⟩ ⟨h₁, h₂, h₃⟩
      obtain rfl : g = h' := ((congrArg (· * g) (map_one _)).trans (one_mul _)).symm.trans h₃
      have h := hl' ⟨σ.toRingHom, fun a ↦ congr($h₁ a)⟩ fun e ↦ congr($h₂.2 e).symm
      exact Prod.ext (AlgHom.ext fun b ↦ congr($h b)) rfl

/-- The fibre over a point is the variety of the decompositions. -/
theorem isUniversal_ofDecompositions {A : Type} [CommRing A] [Algebra k A] (y : T.Points A) :
    (W.ofDecompositions ψ).IsUniversal y ((mapPoint (IsScalarTower.toAlgHom k A _) y,
      LineDecomposition.universal W.edge A) :
        T.Points (LineDecomposition.UniversalRing W.edge A) × _) 1 := by
  refine W.isUniversal_ofDecompositions_of_existsUnique ψ (fun d ↦ ?_) y
  exact ⟨LineDecomposition.lift A d, LineDecomposition.map_lift_universal d, fun l hl ↦
    LineDecomposition.hom_ext fun e ↦
      (hl e).trans (LineDecomposition.map_lift_universal d e).symm⟩

theorem isSmooth_ofDecompositions : (W.ofDecompositions ψ).IsSmooth :=
  QuotientStack.Map.IsSmooth.of_isUniversal fun A _ _ y ↦
    ⟨LineDecomposition.UniversalRing W.edge A, _, _, _, inferInstance, _, _,
      LineDecomposition.formallySmooth_universalRing W.edge A, W.isUniversal_ofDecompositions ψ y⟩

/-- The map of the stacks of decompositions over a map of stacks. -/
def decompositionsMap {T' : QuotientStack k} (θ : QuotientStack.Map T' T) :
    QuotientStack.Map (W.decompositions (ψ.comp θ)) (W.decompositions ψ) where
  onGroup A _ _ := θ.onGroup A
  onPoints x := (θ.onPoints x.1, x.2)
  onGroup_mapGroup := θ.onGroup_mapGroup
  onPoints_mapPoint f x := Prod.ext (θ.onPoints_mapPoint f x.1) rfl
  onPoints_smul g x := Prod.ext (θ.onPoints_smul g x.1) rfl

/-- The square of the stacks of decompositions commutes. -/
def decompositionsTranslation {T' : QuotientStack k} (θ : QuotientStack.Map T' T) :
    ((W.ofDecompositions ψ).comp (W.decompositionsMap ψ θ)).Translation
      (θ.comp (W.ofDecompositions (ψ.comp θ))) :=
  .refl _

theorem isSmooth_decompositionsMap {T' : QuotientStack k} {θ : QuotientStack.Map T' T}
    (hθ : θ.IsSmooth) : (W.decompositionsMap ψ θ).IsSmooth := by
  refine hθ.baseChange (W.isSmooth_ofDecompositions (ψ.comp θ)) (π := W.ofDecompositions ψ)
    (fun {B} _ _ I hI z y g x g' h h₁ h₂ h₃ ↦ ?_) fun _ ↦ rfl
  obtain ⟨z, d⟩ : T'.Points (B ⧸ I) × ∀ e, LineDecomposition (W.edge e) (B ⧸ I) := z
  obtain ⟨y, d'⟩ : T.Points B × ∀ e, LineDecomposition (W.edge e) B := y
  let g : T.Group (B ⧸ I) := g
  have h₂ : mapGroup (Ideal.Quotient.mkₐ k I) g' = g := h₂
  have h₄ (e) : W.group _ (ψ.onGroup _ g) e • d e = (d' e).map (Ideal.Quotient.mk I) :=
    congr(($h).2 e)
  refine ⟨(x, fun e ↦ (W.group B (ψ.onGroup B g') e)⁻¹ • d' e), g', Prod.ext h₁ (funext fun e ↦ ?_),
    h₂, Prod.ext h₃ (funext fun e ↦ smul_inv_smul (W.group B (ψ.onGroup B g') e) (d' e))⟩
  refine (LineDecomposition.map_smul _ _ _).trans (.trans ?_ (inv_smul_eq_iff.2 (h₄ e).symm))
  rw [← h₂, ψ.onGroup_mapGroup, map_inv]
  rfl

section Charts

variable {W} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [Finite W.Edge] {T : QuotientStack k}
  (ψ : QuotientStack.Map T (W.stack k))

instance finiteType_decompositionRing (q : Chart T F) :
    Algebra.FiniteType F (LineDecomposition.UniversalRing W.edge q.ring) :=
  .trans (S := q.ring) inferInstance inferInstance

/-- The decompositions over a chart. -/
def decompositionChart (q : Chart T F) : Chart (W.decompositions ψ) F :=
  (W.isUniversal_ofDecompositions ψ q.point).chart

/-- The projection of the decompositions over a chart. -/
def decompositionProjection (q : Chart T F) :
    (chartMap (W.isSmooth_ofDecompositions ψ)).obj (decompositionChart ψ q) ⟶ q :=
  (W.isUniversal_ofDecompositions ψ q.point).projection (W.isSmooth_ofDecompositions ψ)

theorem bijective_decompositionProjection (q : Chart T F) (p : Chart (W.decompositions ψ) F) :
    Function.Bijective fun f : p ⟶ decompositionChart ψ q ↦
      (chartMap (W.isSmooth_ofDecompositions ψ)).map f ≫ decompositionProjection ψ q :=
  (W.isUniversal_ofDecompositions ψ q.point).bijective_projection (W.isSmooth_ofDecompositions ψ) p

variable (F) in
/-- The decompositions over the charts are adjoint to the projection. -/
def decompositionAdjunction : chartMap (F := F) (W.isSmooth_ofDecompositions ψ) ⊣
    chartPullback (W.isSmooth_ofDecompositions ψ) (decompositionProjection ψ)
      (bijective_decompositionProjection ψ) :=
  chartAdjunction _ _ _

theorem counit_decompositionAdjunction (q : Chart T F) :
    (decompositionAdjunction F ψ).counit.app q = decompositionProjection ψ q :=
  (congrArg (· ≫ decompositionProjection ψ q)
    ((chartMap (W.isSmooth_ofDecompositions ψ)).map_id _)).trans (Category.id_comp _)

section Square

variable {T' : QuotientStack k} {θ : QuotientStack.Map T' T} (hθ : θ.IsSmooth)

/-- The decompositions over a chart represent the same morphisms on both stacks. -/
theorem bijective_decompositionSquare (p : Chart T' F) (q : Chart (W.decompositions ψ) F) :
    Function.Bijective fun f : q ⟶ (chartMap (W.isSmooth_decompositionsMap ψ hθ)).obj
      (decompositionChart (ψ.comp θ) p) ↦ (chartMap (W.isSmooth_ofDecompositions ψ)).map f ≫
        squareHom hθ (W.isSmooth_ofDecompositions (ψ.comp θ)) (W.isSmooth_ofDecompositions ψ)
          (W.isSmooth_decompositionsMap ψ hθ) (W.decompositionsTranslation ψ θ)
            (decompositionProjection (ψ.comp θ) p) := by
  have hx := W.isUniversal_ofDecompositions ψ (θ.onPoints p.point)
  rw [← θ.onPoints_mapPoint] at hx
  have h : θ.onGroup _ (decompositionProjection (ψ.comp θ) p).translation * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have h' := bijective_squareHom hθ (W.isSmooth_ofDecompositions (ψ.comp θ))
    (W.isSmooth_ofDecompositions ψ) (W.isSmooth_decompositionsMap ψ hθ)
    (W.decompositionsTranslation ψ θ) (decompositionProjection (ψ.comp θ) p) rfl le_rfl h
  exact h' (fun f x g hg ↦ hx.existsUnique f x g hg) q

/-- The decompositions over the charts are the same on both stacks. -/
theorem isIso_mateEquiv_decompositionSquare :
    IsIso (mateEquiv (decompositionAdjunction F (ψ.comp θ)) (decompositionAdjunction F ψ)
      (.mk _ _ _ _ (squareTrans hθ (W.isSmooth_ofDecompositions (ψ.comp θ))
        (W.isSmooth_ofDecompositions ψ) (W.isSmooth_decompositionsMap ψ hθ)
          (W.decompositionsTranslation ψ θ)))).natTrans :=
  isIso_mateEquiv_squareTrans hθ _ _ _ _ _ _ fun p q ↦ by
    rw [counit_decompositionAdjunction]
    exact bijective_decompositionSquare ψ hθ p q

end Square

end Charts

end Web

end WebsterWilliamson
