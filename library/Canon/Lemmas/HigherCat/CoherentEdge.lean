import Canon.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# The edges of a homotopy coherent natural transformation

A homotopy coherent natural transformation `φ` from `F` to `G` commutes with an arrow
`f : d ⟶ d'` only up to the homotopy that `φ` assigns to the chain `d ⟶ d'` of length one.
For a vertex `x` of `F(d)` this homotopy is an edge of `G(d')` from `G(f)(φ_d(x))` to
`φ_{d'}(F(f)(x))`. For the transformation of a natural transformation the edge is constant.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- The edge that a homotopy coherent natural transformation `φ` from `F` to `G` assigns to
an arrow `f : d ⟶ d'` and a vertex `x` of `F(d)`: the map of `φ` on the chain `d ⟶ d'` of
length one, restricted to `x`. It is an edge of `G(d')` from the image under `G(f)` of the
value of `φ` at `x` to the value of `φ` at the image of `x` under `F(f)`. -/
def coherentNat.edge {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌) {d d' : D} (f : d ⟶ d')
    (x : F.obj d _⦋0⦌) : Δ[1] ⟶ G.obj d' :=
  lift (SSet.const x) (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
    φ.1 1 (ComposableArrows.mk₁ f)

set_option backward.isDefEq.respectTransparency false in
/-- For a coherent family, the map of the chain `d ⟶ d'` of length one, restricted to a
vertex `x` of `F(d)` and to the start of the cylinder, is the value at `x` followed by
`G(g)`; restricted to the end of the cylinder it is the value at the image of `x`. -/
theorem CoherentFamily.IsCoherent.evalAt_eq_lift_const_comp {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) {d d' : D} (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    φ.evalAt d x ≫ G.map g =
        lift (SSet.const ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app _
          (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫
          (lift (SSet.const x) (𝟙 (Δ[1] ⊗ K)) ≫ φ 1 (ComposableArrows.mk₁ g)) ∧
      φ.evalAt d' ((F.map g).app _ x) =
        lift (SSet.const ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app _
          (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫
          (lift (SSet.const x) (𝟙 (Δ[1] ⊗ K)) ≫ φ 1 (ComposableArrows.mk₁ g)) := by
  have h1 := h 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (ComposableArrows.mk₁ g)
  have h0 := h 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (ComposableArrows.mk₁ g)
  let L : K ⟶ Δ[0] ⊗ K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let Φ : Δ[1] ⊗ K ⟶ G.obj d' :=
    lift (SSet.const x) (𝟙 (Δ[1] ⊗ K)) ≫ φ 1 (ComposableArrows.mk₁ g)
  have hid : φ 0 (ComposableArrows.mk₀ d') ≫ G.map (𝟙 d') = φ 0 (ComposableArrows.mk₀ d') :=
    (congrArg (fun t => φ 0 (ComposableArrows.mk₀ d') ≫ t) (G.map_id d')).trans
      (Category.comp_id _)
  have hid' : F.map (𝟙 d) ▷ (Δ[0] ⊗ K) ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g =
      φ 0 (ComposableArrows.mk₀ d) ≫ G.map g :=
    (congrArg (fun t => t ▷ (Δ[0] ⊗ K) ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g)
      (F.map_id d)).trans ((congrArg (fun t => t ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g)
        (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))
  have r : ∀ θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌, lift (SSet.const x) L ≫
      (F.obj d ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ 1 (ComposableArrows.mk₁ g)) =
      lift (SSet.const ((SSet.stdSimplex.map θ).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫ Φ := by
    intro θ
    refine (lift_const_whiskerLeft x L _ _).trans ((lift_const_lift x _ _).trans ?_)
    congr 1
  constructor
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => lift (SSet.const x) L ≫ t) hid'.symm).trans
        ((congrArg (fun t => lift (SSet.const x) L ≫ t) h0).trans (r _)))
  · exact (lift_const_whiskerRight x L (F.map g) (φ 0 (ComposableArrows.mk₀ d'))).trans
      ((congrArg (fun t => lift (SSet.const x) L ≫ (F.map g ▷ (Δ[0] ⊗ K) ≫ t)) hid.symm).trans
        ((congrArg (fun t => lift (SSet.const x) L ≫ t) h1).trans (r _)))

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the edge to a vertex of `Δ[1]` in terms of the map of the chain. -/
theorem coherentNat.const_comp_edge {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌) {d d' : D}
    (f : d ⟶ d') (x : F.obj d _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SSet.const v ≫ coherentNat.edge φ f x =
      lift (SSet.const v) (𝟙 Δ[0]) ≫
        (lift (SSet.const x) (𝟙 (Δ[1] ⊗ Δ[0])) ≫ φ.1 1 (ComposableArrows.mk₁ f)) := by
  have hM : (SSet.const v : Δ[0] ⟶ Δ[1]) ≫
      lift (SSet.const x) (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) =
      lift (SSet.const v) (𝟙 Δ[0]) ≫ lift (SSet.const x) (𝟙 (Δ[1] ⊗ Δ[0])) := by
    ext : 1
    · simp [SSet.comp_const]
    · ext : 1
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ.1 1 (ComposableArrows.mk₁ f)) hM).trans (Category.assoc _ _ _))

/-- The edge starts at the image under `G(f)` of the value at `x`. -/
theorem coherentNat.const_zero_comp_edge {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ coherentNat.edge φ f x =
      φ.1.evalAt d x ≫ G.map f := by
  rw [coherentNat.const_comp_edge, (φ.2.evalAt_eq_lift_const_comp f x).1]
  rfl

/-- The edge ends at the value at the image of `x` under `F(f)`. -/
theorem coherentNat.const_one_comp_edge {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ coherentNat.edge φ f x =
      φ.1.evalAt d' ((F.map f).app _ x) := by
  rw [coherentNat.const_comp_edge, (φ.2.evalAt_eq_lift_const_comp f x).2]
  rfl

end HigherCat
