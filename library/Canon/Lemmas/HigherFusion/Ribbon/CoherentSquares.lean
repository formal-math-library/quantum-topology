import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherFusion.Ribbon.CoherentEdge
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Squares of a coherent transformation at an arrow

At an arrow `f : a ⟶ b` a coherent transformation from `F` to `G` moves along `F a × Δ[1]`, and
varies with the transformation.  So a path of transformations and a path of vertices of `F a` give
a square in `G b`: two of its sides are edges at `f`, the others are values along the paths.

## Main definitions

* `HigherCat.coherentNat.evalArrow f`: the values at an arrow, as a map of simplicial sets.
* `HigherCat.coherentNat.valueEdge`: the edge of values along two edges.
* `HigherCat.coherentNat.arrowEdge`: the edge at an arrow, between its two ends.

## Main results

* `HigherCat.coherentNat.exists_compStruct_valueEdge`: the square, as two triangles.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat.coherentNat

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

/-- The unique simplex of the point. -/
abbrev pointSimplex (l : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj l :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)

/-- The values of coherent transformations at an arrow. -/
def evalArrow {a b : D} (f : a ⟶ b) : coherentNat F G ⊗ (F.obj a ⊗ Δ[1]) ⟶ G.obj b where
  app l := ↾fun z => (z.1.1 1 (ComposableArrows.mk₁ f)).app l
    ((z.2.1, (z.2.2, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
      (F.obj a).obj l × (Δ[1] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l)
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (z.1.1 1 (ComposableArrows.mk₁ f)) θ _)
    refine congrArg ((z.1.1 1 (ComposableArrows.mk₁ f)).app l') (Prod.ext rfl (Prod.ext rfl ?_))
    refine SSet.stdSimplex.objEquiv.injective ?_
    change 𝟙 l'.unop ≫ θ.unop = θ.unop ≫ 𝟙 l.unop
    simp

/-- Evaluation along the identity is the map of the chain of length zero. -/
theorem evalAlong_id_apply (a : D) {l : SimplexCategoryᵒᵖ} (φ : (coherentNat F G).obj l)
    (x : (F.obj a).obj l) :
    (evalAlong (G := G) a (𝟙 (F.obj a))).app l (φ, x) =
      (φ.1 0 (ComposableArrows.mk₀ a)).app l
        ((x, (pointSimplex l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
          (F.obj a).obj l × (Δ[0] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l) := by
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ a)).app l) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Equiv.apply_symm_apply SSet.yonedaEquiv x
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The map of a chain of one arrow at an end is that of the chain of length zero there. -/
theorem evalArrow_end {a b : D} (f : a ⟶ b) (i : Fin 2) {l : SimplexCategoryᵒᵖ}
    (φ : (coherentNat F G).obj l) (x : (F.obj a).obj l) :
    (G.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last i)))).app l
        ((φ.1 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (ComposableArrows.mk₁ f))).app l
          (((F.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le i)))).app l x,
            (pointSimplex l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
            _ × (Δ[0] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l)) =
      (evalArrow f).app l (φ, x, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const l.unop ⦋1⦌ i)) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.2 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (ComposableArrows.mk₁ f)) l)
    ((x, (pointSimplex l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
      (F.obj a).obj l × (Δ[0] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l)

/-- At the end `0` the value at an arrow is the image of the value at the source. -/
theorem evalArrow_zero {a b : D} (f : a ⟶ b) {l : SimplexCategoryᵒᵖ}
    (φ : (coherentNat F G).obj l) (x : (F.obj a).obj l) :
    (evalArrow f).app l (φ, x, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const l.unop ⦋1⦌ (0 : Fin 2))) =
      (G.map f).app l ((evalAlong (G := G) a (𝟙 (F.obj a))).app l (φ, x)) := by
  refine (evalArrow_end f 0 φ x).symm.trans ?_
  have key : φ.1 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
      (ComposableArrows.mk₁ f)) = φ.1 0 (ComposableArrows.mk₀ a) :=
    eq_of_heq (congr_arg_heq (φ.1 0) (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ a) rfl))
  have hx : (F.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le (0 : Fin 2))))).app l x =
      x :=
    congrArg (fun g => g.app l x) (F.map_id a)
  rw [evalAlong_id_apply]
  exact congrArg₂ (fun (k : F.obj a ⊗ Δ[0] ⊗ SSet.stdSimplex.obj l.unop ⟶ G.obj a)
      (y : (F.obj a).obj l) => (G.map f).app l (k.app l
        ((y, (pointSimplex l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
          _ × (Δ[0] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l))) key hx

/-- At the end `1` the value at an arrow is the value at the image. -/
theorem evalArrow_one {a b : D} (f : a ⟶ b) {l : SimplexCategoryᵒᵖ}
    (φ : (coherentNat F G).obj l) (x : (F.obj a).obj l) :
    (evalArrow f).app l (φ, x, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const l.unop ⦋1⦌ (1 : Fin 2))) =
      (evalAlong (G := G) b (𝟙 (F.obj b))).app l (φ, (F.map f).app l x) := by
  refine (evalArrow_end f 1 φ x).symm.trans ?_
  have key : φ.1 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
      (ComposableArrows.mk₁ f)) = φ.1 0 (ComposableArrows.mk₀ b) :=
    eq_of_heq (congr_arg_heq (φ.1 0) (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ b) rfl))
  rw [evalAlong_id_apply]
  exact (congrArg (fun k : F.obj b ⊗ Δ[0] ⊗ SSet.stdSimplex.obj l.unop ⟶ G.obj b =>
    (G.map (𝟙 b)).app l (k.app l
      (((F.map f).app l x, (pointSimplex l, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) :
        (F.obj b).obj l × (Δ[0] : SSet.{u}).obj l × (SSet.stdSimplex.{u}.obj l.unop).obj l)))
    key).trans (congrArg (fun g : G.obj b ⟶ G.obj b => g.app l _) (G.map_id b))

/-- Evaluation along the identity at a vertex is the value. -/
theorem evalAlong_id_vertex (a : D) (φ : (coherentNat F G) _⦋0⦌) (x : (F.obj a) _⦋0⦌) :
    (evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋0⦌) (φ, x) = φ.1.pointAt a x :=
  (evalAlong_id_apply a φ x).trans (congrArg ((φ.1 0 (ComposableArrows.mk₀ a)).app (op ⦋0⦌))
    (Prod.ext
      ((congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (F.obj a).map θ.op x)
        (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
          (Functor.map_id_apply (F.obj a) _ x)).symm
      (Prod.ext (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)) rfl)))

/-- The edge of values along an edge of transformations and an edge of vertices. -/
def valueEdge (a : D) {φ ψ : (coherentNat F G) _⦋0⦌} (Γ : SSet.Edge φ ψ)
    {x x' : (F.obj a) _⦋0⦌} (σ : SSet.Edge x x') :
    SSet.Edge (φ.1.pointAt a x) (ψ.1.pointAt a x') :=
  SSet.Edge.mk ((evalAlong (G := G) a (𝟙 (F.obj a))).app _ (Γ.edge, σ.edge))
    (by
      refine (SSet.δ_naturality_apply _ _ _).symm.trans ?_
      exact (congrArg ((evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋0⦌))
        (Prod.ext Γ.src_eq σ.src_eq)).trans (evalAlong_id_vertex a φ x))
    (by
      refine (SSet.δ_naturality_apply _ _ _).symm.trans ?_
      exact (congrArg ((evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋0⦌))
        (Prod.ext Γ.tgt_eq σ.tgt_eq)).trans (evalAlong_id_vertex a ψ x'))

/-- The edge at an arrow and a vertex, between its two ends. -/
def arrowEdge {a b : D} (f : a ⟶ b) (φ : (coherentNat F G) _⦋0⦌) (x : (F.obj a) _⦋0⦌) :
    SSet.Edge ((G.map f).app (op ⦋0⦌) (φ.1.pointAt a x))
      (φ.1.pointAt b ((F.map f).app (op ⦋0⦌) x)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (φ.1.edgeAt f x))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
      exact (congrArg SSet.yonedaEquiv (φ.2.intervalVertex_zero_edgeAt f x)).trans
        (SSet.yonedaEquiv_const _))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
      exact (congrArg SSet.yonedaEquiv (φ.2.intervalVertex_one_edgeAt f x)).trans
        (SSet.yonedaEquiv_const _))

/-- The edge at an arrow is the value at the arrow on degenerate edges and the interval. -/
theorem arrowEdge_edge {a b : D} (f : a ⟶ b) (φ : (coherentNat F G) _⦋0⦌)
    (x : (F.obj a) _⦋0⦌) :
    (arrowEdge f φ x).edge = (evalArrow f).app (op ⦋1⦌)
      ((coherentNat F G).σ 0 φ, (F.obj a).σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  refine congrArg ((φ.1 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌))
    (Prod.ext ?_ (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))))
  exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (F.obj a).map θ.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The edge of a natural transformation at an arrow is degenerate. -/
theorem arrowEdge_ofNatTrans_edge {a b : D} (f : a ⟶ b) (α : F ⟶ G) (x : (F.obj a) _⦋0⦌) :
    (arrowEdge f (ofNatTrans α) x).edge =
      (G.obj b).σ 0 ((α.app b).app (op ⦋0⦌) ((F.map f).app (op ⦋0⦌) x)) :=
  (congrArg (fun t => (α.app b).app (op ⦋1⦌) t)
    ((congrArg ((F.map f).app (op ⦋1⦌)) (congrArg
      (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (F.obj a).map θ.op x)
      (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
      (NatTrans.naturality_apply (F.map f) (SimplexCategory.σ 0).op x))).trans
    (NatTrans.naturality_apply (α.app b) (SimplexCategory.σ 0).op _)

/-- Triangles of transformations and of vertices give a triangle of values. -/
def valueCompStruct (a : D) {φ ψ χ : (coherentNat F G) _⦋0⦌} {Γ : SSet.Edge φ ψ}
    {Γ' : SSet.Edge ψ χ} {Γ'' : SSet.Edge φ χ} (h : SSet.Edge.CompStruct Γ Γ' Γ'')
    {x x' x'' : (F.obj a) _⦋0⦌} {σ : SSet.Edge x x'} {σ' : SSet.Edge x' x''}
    {σ'' : SSet.Edge x x''} (k : SSet.Edge.CompStruct σ σ' σ'') :
    SSet.Edge.CompStruct (valueEdge a Γ σ) (valueEdge a Γ' σ') (valueEdge a Γ'' σ'') :=
  .mk ((evalAlong (G := G) a (𝟙 (F.obj a))).app _ (h.simplex, k.simplex))
    ((SSet.δ_naturality_apply _ _ _).symm.trans
      (congrArg ((evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋1⦌)) (Prod.ext h.d₂ k.d₂)))
    ((SSet.δ_naturality_apply _ _ _).symm.trans
      (congrArg ((evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋1⦌)) (Prod.ext h.d₀ k.d₀)))
    ((SSet.δ_naturality_apply _ _ _).symm.trans
      (congrArg ((evalAlong (G := G) a (𝟙 (F.obj a))).app (op ⦋1⦌)) (Prod.ext h.d₁ k.d₁)))

/-- Constant edges have the constant edge of values. -/
theorem valueEdge_id (a : D) (φ : (coherentNat F G) _⦋0⦌) (x : (F.obj a) _⦋0⦌) :
    valueEdge a (.id φ) (.id x) = .id (φ.1.pointAt a x) := by
  refine SSet.Edge.ext (Eq.trans ?_ (congrArg ((G.obj a).σ 0) (evalAlong_id_vertex a φ x)))
  simp only [valueEdge, SSet.Edge.mk_edge, SSet.Edge.id_edge]
  exact SSet.σ_naturality_apply (evalAlong (G := G) a (𝟙 (F.obj a))) (0 : Fin 1)
    ((φ, x) : (coherentNat F G) _⦋0⦌ × (F.obj a) _⦋0⦌)

/-- The value of a natural transformation at a vertex is the image. -/
theorem pointAt_ofNatTrans (α : F ⟶ G) (a : D) (x : (F.obj a) _⦋0⦌) :
    (ofNatTrans α).1.pointAt a x = (α.app a).app (op ⦋0⦌) x :=
  evalAt_ofNatTrans α a x

/-- The values of a natural transformation along an edge are the image edge. -/
theorem valueEdge_ofNatTrans_edge (α : F ⟶ G) (a : D) {x x' : (F.obj a) _⦋0⦌}
    (σ : SSet.Edge x x') :
    (valueEdge a (.id (ofNatTrans α)) σ).edge = (α.app a).app (op ⦋1⦌) σ.edge := by
  refine (evalAlong_id_apply a _ σ.edge).trans ?_
  exact congrArg ((α.app a).app (op ⦋1⦌))
    (congrArg (fun g => g.app (op ⦋1⦌) σ.edge) (F.map_id a))

/-- The value of a transformation composed before is the value at the image. -/
theorem pointAt_precomp (β : F' ⟶ F) (φ : (coherentNat F G) _⦋0⦌) (a : D)
    (x : (F'.obj a) _⦋0⦌) :
    ((precomp β G).app (op ⦋0⦌) φ).1.pointAt a x =
      φ.1.pointAt a ((β.app a).app (op ⦋0⦌) x) :=
  congrArg (fun m : coherentNat F G ⟶ G.obj a => m.app (op ⦋0⦌) φ) (precomp_evalAt β a x)

/-- The edge at an arrow of a transformation composed before is that at the image. -/
theorem arrowEdge_precomp_edge (β : F' ⟶ F) (φ : (coherentNat F G) _⦋0⦌) {a b : D} (f : a ⟶ b)
    (x : (F'.obj a) _⦋0⦌) :
    (arrowEdge f ((precomp β G).app (op ⦋0⦌) φ) x).edge =
      (arrowEdge f φ ((β.app a).app (op ⦋0⦌) x)).edge := by
  refine congrArg (fun t => (φ.1 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌) t) (Prod.ext ?_ rfl)
  exact NatTrans.naturality_apply (β.app a) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x

/-- The values along edges of a transformation composed before are those along the images. -/
theorem valueEdge_precomp_edge (β : F' ⟶ F) (φ : (coherentNat F G) _⦋0⦌) (a : D)
    {x x' : (F'.obj a) _⦋0⦌} (σ : SSet.Edge x x') :
    (valueEdge a (.id ((precomp β G).app (op ⦋0⦌) φ)) σ).edge =
      (valueEdge a (.id φ) (σ.map (β.app a))).edge :=
  (evalAlong_id_apply a _ σ.edge).trans
    (evalAlong_id_apply a ((coherentNat F G).σ 0 φ) ((β.app a).app (op ⦋1⦌) σ.edge)).symm

/-- **The square at an arrow**: along edges `Γ` of transformations and `σ` of vertices, the
image of the value followed by the edge at the end is the edge at the start followed by the value
at the images: both have one diagonal. -/
theorem exists_compStruct_valueEdge {a b : D} (f : a ⟶ b) {φ ψ : (coherentNat F G) _⦋0⦌}
    (Γ : SSet.Edge φ ψ) {x x' : (F.obj a) _⦋0⦌} (σ : SSet.Edge x x') :
    ∃ d : SSet.Edge ((G.map f).app (op ⦋0⦌) (φ.1.pointAt a x))
        (ψ.1.pointAt b ((F.map f).app (op ⦋0⦌) x')),
      Nonempty (SSet.Edge.CompStruct ((valueEdge a Γ σ).map (G.map f)) (arrowEdge f ψ x') d) ∧
      Nonempty (SSet.Edge.CompStruct (arrowEdge f φ x) (valueEdge b Γ (σ.map (F.map f))) d) := by
  let M := evalArrow (F := F) (G := G) f
  let P := coherentNat F G ⊗ (F.obj a ⊗ Δ[1])
  let T := (Δ[1] : SSet.{u})
  let i : (v : Fin 2) → T _⦋0⦌ := fun v =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
  let τ : SSet.Edge (i 0) (i 1) := SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (SSet.stdSimplex.objEquiv.injective
      ((Category.comp_id _).trans SimplexCategory.δ_one_eq_const))
    (SSet.stdSimplex.objEquiv.injective
      ((Category.comp_id _).trans SimplexCategory.δ_zero_eq_const))
  let pairEdge : ∀ {c c' : (coherentNat F G) _⦋0⦌} {y y' : (F.obj a) _⦋0⦌} {t t' : T _⦋0⦌},
      SSet.Edge c c' → SSet.Edge y y' → SSet.Edge t t' →
        SSet.Edge (X := P) (c, y, t) (c', y', t') := fun e e' e'' =>
    SSet.Edge.mk (X := P) (e.edge, e'.edge, e''.edge)
      (Prod.ext e.src_eq (Prod.ext e'.src_eq e''.src_eq))
      (Prod.ext e.tgt_eq (Prod.ext e'.tgt_eq e''.tgt_eq))
  let h₁ : SSet.Edge.CompStruct (pairEdge Γ σ (.id (i 0))) (pairEdge (.id ψ) (.id x') τ)
      (pairEdge Γ σ τ) :=
    .mk (X := P) ((SSet.Edge.CompStruct.compId Γ).simplex,
        (SSet.Edge.CompStruct.compId σ).simplex, (SSet.Edge.CompStruct.idComp τ).simplex)
      (Prod.ext (SSet.Edge.CompStruct.compId Γ).d₂ (Prod.ext
        (SSet.Edge.CompStruct.compId σ).d₂ (SSet.Edge.CompStruct.idComp τ).d₂))
      (Prod.ext (SSet.Edge.CompStruct.compId Γ).d₀ (Prod.ext
        (SSet.Edge.CompStruct.compId σ).d₀ (SSet.Edge.CompStruct.idComp τ).d₀))
      (Prod.ext (SSet.Edge.CompStruct.compId Γ).d₁ (Prod.ext
        (SSet.Edge.CompStruct.compId σ).d₁ (SSet.Edge.CompStruct.idComp τ).d₁))
  let h₂ : SSet.Edge.CompStruct (pairEdge (.id φ) (.id x) τ) (pairEdge Γ σ (.id (i 1)))
      (pairEdge Γ σ τ) :=
    .mk (X := P) ((SSet.Edge.CompStruct.idComp Γ).simplex,
        (SSet.Edge.CompStruct.idComp σ).simplex, (SSet.Edge.CompStruct.compId τ).simplex)
      (Prod.ext (SSet.Edge.CompStruct.idComp Γ).d₂ (Prod.ext
        (SSet.Edge.CompStruct.idComp σ).d₂ (SSet.Edge.CompStruct.compId τ).d₂))
      (Prod.ext (SSet.Edge.CompStruct.idComp Γ).d₀ (Prod.ext
        (SSet.Edge.CompStruct.idComp σ).d₀ (SSet.Edge.CompStruct.compId τ).d₀))
      (Prod.ext (SSet.Edge.CompStruct.idComp Γ).d₁ (Prod.ext
        (SSet.Edge.CompStruct.idComp σ).d₁ (SSet.Edge.CompStruct.compId τ).d₁))
  have hv : ∀ v : Fin 2, T.σ 0 (i v) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ v) := fun v =>
    SSet.stdSimplex.objEquiv.injective rfl
  have h0 : ((valueEdge a Γ σ).map (G.map f)).edge = (M.app _ (Γ.edge, σ.edge, T.σ 0 (i 0))) :=
    ((congrArg (fun t => M.app (op ⦋1⦌) (Γ.edge, σ.edge, t)) (hv 0)).trans
      (evalArrow_zero f Γ.edge σ.edge)).symm
  have h1 : (valueEdge b Γ (σ.map (F.map f))).edge = (M.app _ (Γ.edge, σ.edge, T.σ 0 (i 1))) :=
    ((congrArg (fun t => M.app (op ⦋1⦌) (Γ.edge, σ.edge, t)) (hv 1)).trans
      (evalArrow_one f Γ.edge σ.edge)).symm
  have s : M.app (op ⦋0⦌) ((φ, x, i 0) : P _⦋0⦌) = (G.map f).app (op ⦋0⦌) (φ.1.pointAt a x) :=
    (evalArrow_zero f φ x).trans (congrArg _ (evalAlong_id_vertex a φ x))
  have t : M.app (op ⦋0⦌) ((ψ, x', i 1) : P _⦋0⦌) =
      ψ.1.pointAt b ((F.map f).app (op ⦋0⦌) x') :=
    (evalArrow_one f ψ x').trans (evalAlong_id_vertex b ψ _)
  refine ⟨((pairEdge Γ σ τ).map M).ofEq s t,
    ⟨SSet.Edge.CompStruct.mk (h₁.map M).simplex ((h₁.map M).d₂.trans h0.symm)
      ((h₁.map M).d₀.trans (arrowEdge_edge f ψ x').symm) (h₁.map M).d₁⟩,
    ⟨SSet.Edge.CompStruct.mk (h₂.map M).simplex
      ((h₂.map M).d₂.trans (arrowEdge_edge f φ x).symm) ((h₂.map M).d₀.trans h1.symm)
      (h₂.map M).d₁⟩⟩

end HigherCat.coherentNat
