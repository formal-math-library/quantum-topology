import Canon.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Evaluation of homotopy coherent natural transformations along an edge

Evaluation of homotopy coherent natural transformations `F ⟶ G` at a vertex of `F(d)` extends
to an evaluation along any map `L ⟶ F(d)`. For an edge of `F(d)` this is a homotopy between the
evaluations at its two ends, so that one of them is a weak homotopy equivalence exactly when the
other is.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- The value of a family at an object `d` of `D` along a map `a : L ⟶ F(d)`: the map of the
chain of length zero at `d`, restricted along `a` and to the unique vertex of `Δ[0]`. -/
def CoherentFamily.evalAlong {F G : D ⥤ SSet.{u}} {K L : SSet.{u}} (d : D) (a : L ⟶ F.obj d)
    (φ : CoherentFamily F G K) : L ⊗ K ⟶ G.obj d :=
  lift (fst L K ≫ a) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd L K)) ≫
    φ 0 (ComposableArrows.mk₀ d)

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.evalAlong_comap {F G : D ⥤ SSet.{u}} {K K' L : SSet.{u}} (d : D)
    (a : L ⟶ F.obj d) (κ : K' ⟶ K) (φ : CoherentFamily F G K) :
    (φ.comap κ).evalAlong d a = L ◁ κ ≫ φ.evalAlong d a := by
  simp only [CoherentFamily.evalAlong, CoherentFamily.comap, ← Category.assoc]
  congr 1

/-- Evaluation of homotopy coherent natural transformations at an object `d` of `D` along a map
`a : L ⟶ F(d)`, as a map of simplicial sets `coherentNat F G ⊗ L ⟶ G(d)`. -/
def coherentNat.evalAlong {F G : D ⥤ SSet.{u}} (d : D) {L : SSet.{u}} (a : L ⟶ F.obj d) :
    coherentNat F G ⊗ L ⟶ G.obj d where
  app Δ := ↾fun p =>
    SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) ≫ p.1.1.evalAlong d a)
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    have h1 : lift (SSet.yonedaEquiv.symm (L.map f p.2)) (𝟙 (SSet.stdSimplex.obj Δ'.unop)) ≫
        L ◁ SSet.stdSimplex.map f.unop =
        SSet.stdSimplex.map f.unop ≫ lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) := by
      have h0 : SSet.yonedaEquiv.symm (L.map f p.2) =
          SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm p.2 :=
        (SSet.yonedaEquiv_symm_naturality_left f.unop p.2).symm
      rw [h0]
      ext : 1 <;> simp
    refine (congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_naturality f.unop
        (lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) ≫ p.1.1.evalAlong d a)).symm
    rw [← Category.assoc, ← h1, Category.assoc]
    exact congrArg _ (p.1.1.evalAlong_comap d a _)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along `a : L ⟶ F(d)`, restricted to a vertex `v` of `L`, is evaluation at the
vertex `a(v)` of `F(d)`. -/
theorem coherentNat.lift_const_evalAlong {F G : D ⥤ SSet.{u}} (d : D) {L : SSet.{u}}
    (a : L ⟶ F.obj d) (v : L _⦋0⦌) :
    lift (𝟙 (coherentNat F G)) (SSet.const v) ≫ coherentNat.evalAlong d a =
      coherentNat.evalAt d (a.app _ v) := by
  ext Δ φ
  have hv : SSet.yonedaEquiv.symm ((SSet.const (X := coherentNat F G) v).app Δ φ) =
      SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  change SSet.yonedaEquiv
      (lift (SSet.yonedaEquiv.symm ((SSet.const (X := coherentNat F G) v).app Δ φ)) (𝟙 _) ≫
        φ.1.evalAlong d a) = SSet.yonedaEquiv (φ.1.evalAt d (a.app _ v))
  rw [hv]
  congr 1
  simp only [CoherentFamily.evalAlong, CoherentFamily.evalAt, ← Category.assoc]
  congr 1
  ext : 1
  · simp [SSet.const_comp]
  · simp

/-- Evaluations of homotopy coherent natural transformations at the two ends of an edge `σ` of
`F(d)` are homotopic: the homotopy evaluates along the edge. -/
noncomputable def coherentNat.evalAtHomotopy {F : D ⥤ SSet.{u}} (G : D ⥤ SSet.{u}) (d : D)
    (σ : F.obj d _⦋1⦌) :
    SSet.Homotopy (coherentNat.evalAt (G := G) d ((F.obj d).map (SimplexCategory.δ 1).op σ))
      (coherentNat.evalAt (G := G) d ((F.obj d).map (SimplexCategory.δ 0).op σ)) where
  h := coherentNat.evalAlong d (SSet.yonedaEquiv.symm σ)
  h₀ := by
    rw [SimplexCategory.δ_one_eq_const]
    exact coherentNat.lift_const_evalAlong d _ _
  h₁ := by
    rw [SimplexCategory.δ_zero_eq_const]
    exact coherentNat.lift_const_evalAlong d _ _
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- If two vertices of `F(d)` are the ends of an edge, evaluation at one of them is a weak
homotopy equivalence exactly when evaluation at the other is. -/
theorem coherentNat.isWeakEquivalence_evalAt_iff_of_edge {F : D ⥤ SSet.{u}} (G : D ⥤ SSet.{u})
    (d : D) (σ : F.obj d _⦋1⦌) :
    IsWeakEquivalence
        (coherentNat.evalAt (G := G) d ((F.obj d).map (SimplexCategory.δ 1).op σ)) ↔
      IsWeakEquivalence
        (coherentNat.evalAt (G := G) d ((F.obj d).map (SimplexCategory.δ 0).op σ)) :=
  ⟨fun h => h.of_homotopyClass_eq
      (HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d σ)),
    fun h => h.of_homotopyClass_eq
      (HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d σ)).symm⟩

end HigherCat
