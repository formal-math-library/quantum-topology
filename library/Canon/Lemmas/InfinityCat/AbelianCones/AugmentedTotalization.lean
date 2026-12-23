import Canon.Lemmas.InfinityCat.AbelianCones.Totalization

/-!
# Complexes of diagrams on the augmented simplices

Let `V` be a complex of coherent diagrams of simplicial abelian groups on the simplices with an
initial object adjoined, with fillable values.  If the homology groups of the vertices of the
values form exact augmented alternating complexes, the value at the initial object maps to the
cones on the simplices by a quasi-isomorphism on vertices.

## Main results

* `CoherentNerve.AbComplex.vertexValue_apexConeApp`: the value at `⦋0⦌` of the cone of a vertex;
* `CoherentNerve.AbComplex.isQuasiIsoAtVertices_apexConeMap`.
-/

universe v

open CategoryTheory SSet Simplicial Opposite DerivedGeometry

namespace CoherentNerve

namespace AbComplex

variable {P : Type v} [Category.{v} P]

/-- The value at an object of the cone of a vertex at the initial object is its image along the
map from the initial object. -/
theorem vertexValue_apexConeApp (D : AbDiagram (WithInitial P)) (p : P)
    (x : (D.obj .star).obj (op ⦋0⦌)) :
    (D.comap WithInitial.incl).vertexValue p (D.apexConeApp (op ⦋0⦌) x) =
      D.edgeAct (WithInitial.starInitial.to (WithInitial.of p)) x := by
  have hx : (D.obj .star).map (stdSimplex.objEquiv (pointSimplex.{v} (op ⦋0⦌))).op x = x := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((D.obj .star).map_id (op ⦋0⦌)) x)
    exact congrArg (fun r : op ⦋0⦌ ⟶ op ⦋0⦌ => (D.obj .star).map r x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact eq_of_heq (AbDiagram.act_heq (E := D) (ComposableArrows.ext₁
    (F := apexChain (ComposableArrows.mk₀ p))
    (G := ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p))) rfl rfl
    (WithInitial.starInitial.hom_ext _ _)) _ _ _ (coneEdge 0 ⟨0⟩ _) (heq_of_eq hx))

variable (V : AbComplex (WithInitial SmallSimplex.{v}))

/-- If the augmented alternating complexes of the homology of vertices are exact, the cones of the
values at the initial object are a quasi-isomorphism on vertices. -/
theorem isQuasiIsoAtVertices_apexConeMap (hV : ∀ p, IsFillable (V.valueComplex p))
    (hex : (V.comap WithInitial.incl).HasExactVertexHomology)
    (hinj : ∀ (e : ℤ) (z : ((V.obj e).obj .star).obj (op ⦋0⦌)),
      (∀ e'', ((V.d e e'').app _).app _ z = 0) →
      (∃ y, ((V.d (e + 1) e).app _).app _ y = (V.obj e).edgeAct
        (WithInitial.starInitial.to (WithInitial.of (smallSimplex.{v} 0))) z) →
      ∃ w, ((V.d (e + 1) e).app _).app _ w = z)
    (hsurj : ∀ (e : ℤ) (z : ((V.obj e).obj (.of (smallSimplex 0))).obj (op ⦋0⦌)),
      (∀ e'', ((V.d e e'').app _).app _ z = 0) →
      (∃ y, ((V.d (e + 1) e).app _).app _ y =
        (V.comap WithInitial.incl).vertexCoboundary e 0 z) →
      ∃ w, (∀ e'', ((V.d e e'').app _).app _ w = 0) ∧
        ∃ y, ((V.d (e + 1) e).app _).app _ y = z - (V.obj e).edgeAct
          (WithInitial.starInitial.to (WithInitial.of (smallSimplex.{v} 0))) w) :
    IsQuasiIsoAtVertices V.apexConeMap where
  injective := by
    rintro _ e rfl z y hz hzy
    refine hinj e z hz ⟨((V.comap WithInitial.incl).obj (e + 1)).vertexValue (smallSimplex 0) y, ?_⟩
    exact (congrArg (((V.comap WithInitial.incl).obj e).vertexValue (smallSimplex 0)) hzy).symm.trans
      (vertexValue_apexConeApp (V.obj e) (smallSimplex 0) z)
  surjective := by
    rintro _ e rfl c hc
    obtain ⟨w, hw, x, hx⟩ := hsurj e _
      (fun e'' => app_val_eq_zero hc e'' ⟨ComposableArrows.mk₀ (smallSimplex 0), trivial⟩ ⟨0⟩
        (pointSimplex (op ⦋0⦌)) (coneEdge 0 _ _))
      (exists_vertexCoboundary_vertexValue (fun p => hV (.of p)) e c hc)
    refine ⟨w, hw, ?_⟩
    refine exists_primitive_of_vertexValue_zero (fun p => hV (.of p)) hex e
      (c - (V.apexConeMap.f e).app _ w) (fun e'' => ?_) x ?_
    · refine ((AbDiagram.cones.map _).map_sub _ _).trans
        ((congrArg₂ (fun a b : ((V.comap WithInitial.incl).obj e'').cones ⊤ Δ[0] => a - b)
          (hc e'') ?_).trans (sub_zero 0))
      exact (hom_app_d_app V.apexConeMap e e'' w).symm.trans
        ((congrArg _ (hw e'')).trans (map_zero _))
    · exact hx.trans ((congrArg _ (vertexValue_apexConeApp (V.obj e) (smallSimplex 0) w).symm).trans
        ((((V.comap WithInitial.incl).obj e).vertexValue (smallSimplex 0)).map_sub _ _).symm)

end AbComplex

end CoherentNerve
