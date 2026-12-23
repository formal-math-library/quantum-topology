/-
The part of a simplicial subset of an operadic nerve over an object: its vertices and edges.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# The objects over an object in an operadic nerve

Let `C` be a topological category with underlying sets and maps `U`, as in the definition of
`InfinityCat.OperadicNerve U hC`, in which the underlying maps of the morphisms are injective,
let `D` be a simplicial subset of the operadic nerve and `m` the object of the underlying
∞-category that an object `M` of `C` is.

* `InfinityCat.OperadicNerve.overVertex`: the vertex of the part of `D` over `m` that a
  morphism `g : N ⟶ M` from an object `N` of `D` is.
* `InfinityCat.OperadicNerve.exists_eq_overVertex`: every vertex of this part is such a
  vertex.
* `InfinityCat.OperadicNerve.subcomplexOverCocone_app_overVertex`: the edge of the
  tautological cocone at the vertex of `g` is the edge of `g`.
* `InfinityCat.OperadicNerve.exists_edge_overVertex`: a morphism `j : N' ⟶ N` gives an edge
  from the vertex of `j ≫ g` to the vertex of `g`, which the projection of the slice sends to
  the edge of `j`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  (D : (OperadicNerve U hC).Subcomplex) {M : C}
  (m : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) (hm : m.1 = pt U hC M)

include hm in
/-- The edge of a morphism `g : N ⟶ M` ends at the object `m` that `M` is. -/
theorem δ_zero_ofNerveUnderlying_app_mk₁_eq {N : C} (g : N ⟶ M) :
    (underlying (proj U hC) : SSet.{u + 1}).δ 0
      ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = m :=
  (δ_zero_ofNerveUnderlying_app_mk₁ hinj g).trans (Subtype.ext hm.symm)

/-- The source of the edge of a morphism `g : N ⟶ N'` is the vertex of `N`. -/
theorem val_δ_one_ofNerveUnderlying_app_mk₁ {N N' : C} (g : N ⟶ N') :
    ((underlying (proj U hC) : SSet.{u + 1}).δ 1
      ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g))).1 = pt U hC N :=
  congrArg Subtype.val (δ_one_ofNerveUnderlying_app_mk₁ hinj g)

/-- A vertex equal to a vertex of a simplicial subset lies in it. -/
theorem mem_of_eq_vertex {X : SSet.{u + 1}} (A : X.Subcomplex) {v w : X _⦋0⦌} (h : v = w)
    (hw : w ∈ A.obj (op ⦋0⦌)) : v ∈ A.obj (op ⦋0⦌) :=
  h ▸ hw

/-- The vertex of the part of `D` over the object `m` of `M` that a morphism `g : N ⟶ M` from
an object `N` of `D` is. -/
noncomputable def overVertex {N : C} (g : N ⟶ M) (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) :
    (subcomplexOver (proj U hC) D m : SSet.{u + 1}) _⦋0⦌ :=
  ⟨altSliceOver.coneVertex m
      ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g), by
    change (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneVertex m ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g)) (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g))) ∈
          D.obj (op ⦋0⦌)
    rw [altSliceOver.forget_app_coneVertex]
    exact mem_of_eq_vertex D (val_δ_one_ofNerveUnderlying_app_mk₁ hinj g) hN⟩

/-- Every vertex of the part of `D` over the object of `M` is the vertex of a morphism to `M`
from an object of `D`. -/
theorem exists_eq_overVertex
    (k : (subcomplexOver (proj U hC) D m : SSet.{u + 1}) _⦋0⦌) :
    ∃ (N : C) (g : N ⟶ M) (hN : pt U hC N ∈ D.obj (op ⦋0⦌)),
      k = overVertex hinj D m hm g hN := by
  obtain ⟨s, hs⟩ := k
  obtain ⟨hε, hs'⟩ := altSliceOver.exists_eq_coneVertex m s
  generalize (altSliceOver.cocone m).app _
    (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
      (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) = ε at hε hs'
  subst hs'
  obtain ⟨N, g, rfl⟩ := exists_eq_ofNerveUnderlying_app_mk₁ hinj ε M
    ((congrArg Subtype.val hε).trans hm)
  have hN : pt U hC N ∈ D.obj (op ⦋0⦌) := by
    have h3 : (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
        (altSliceOver.coneVertex m ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g)) hε)) ∈ D.obj (op ⦋0⦌) := hs
    rw [altSliceOver.forget_app_coneVertex] at h3
    exact mem_of_eq_vertex D (val_δ_one_ofNerveUnderlying_app_mk₁ hinj g).symm h3
  exact ⟨N, g, hN, rfl⟩

/-- The edge of the tautological cocone at the vertex of a morphism `g : N ⟶ M` is the edge
of `g`. -/
theorem subcomplexOverCocone_app_overVertex {N : C} (g : N ⟶ M)
    (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) :
    (subcomplexOverCocone (proj U hC) D m).app _
        ((((subcomplexOver (proj U hC) D m : SSet.{u + 1})).σ 0 (overVertex hinj D m hm g hN),
          yonedaEquiv (𝟙 Δ[1])) :
            ((subcomplexOver (proj U hC) D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
  altSliceOver.cocone_app_coneVertex m
    ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g)

include hinj in
/-- A morphism `j : N' ⟶ N` between objects of `D` gives an edge of the part of `D` over the
object of `M`, from the vertex of `j ≫ g` to the vertex of `g : N ⟶ M`; the projection of the
slice sends it to the edge of `j`.  Here `D` contains the edges between its vertices. -/
theorem exists_edge_overVertex
    (hfull : ∀ x : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 x ∈ D.obj (op ⦋0⦌) →
      (OperadicNerve U hC).δ 0 x ∈ D.obj (op ⦋0⦌) → x ∈ D.obj (op ⦋1⦌))
    {N' N : C} (j : N' ⟶ N) (g : N ⟶ M) (hN' : pt U hC N' ∈ D.obj (op ⦋0⦌))
    (hN : pt U hC N ∈ D.obj (op ⦋0⦌)) :
    ∃ E : Edge (overVertex hinj D m hm (j ≫ g) hN') (overVertex hinj D m hm g hN),
      (altSliceOver.forget (yonedaEquiv.symm m)).app _ E.edge.1 =
        (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ j) := by
  let W : SSet.{u + 1} := (underlying (proj U hC) : SSet.{u + 1})
  let T : nerve C ⟶ W := ofNerveUnderlying (U := U) (hC := hC) hinj
  let θ : W _⦋2⦌ := T.app (op ⦋2⦌) (ComposableArrows.mk₂ j g)
  have h₀ : W.δ 0 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    (SSet.δ_naturality_apply T 0 _).symm.trans (congrArg (T.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ g))
  have h₁ : W.δ 1 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ (j ≫ g)) :=
    (SSet.δ_naturality_apply T 1 _).symm.trans (congrArg (T.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq _ g))
  have h₂ : W.δ 2 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
    (SSet.δ_naturality_apply T 2 _).symm.trans (congrArg (T.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ g))
  have hθ : W.δ 0 (W.δ 0 θ) = m := by
    rw [h₀]
    exact δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g
  have hθ' : W.δ 0 (W.δ 1 θ) = m := by
    rw [h₁]
    exact δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm (j ≫ g)
  have hmem : altSliceOver.coneEdge m θ hθ ∈ (subcomplexOver (proj U hC) D m).obj (op ⦋1⦌) := by
    change (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneEdge m θ hθ)) ∈ D.obj (op ⦋1⦌)
    rw [altSliceOver.forget_app_coneEdge, h₂]
    refine hfull _ ?_ ?_
    · exact mem_of_eq_vertex D (val_δ_one_ofNerveUnderlying_app_mk₁ hinj j) hN'
    · exact mem_of_eq_vertex D
        (congrArg Subtype.val (δ_zero_ofNerveUnderlying_app_mk₁ hinj j)) hN
  refine ⟨Edge.mk ⟨altSliceOver.coneEdge m θ hθ, hmem⟩ (Subtype.ext ?_) (Subtype.ext ?_), ?_⟩
  · exact (altSliceOver.δ_one_coneEdge _ _ hθ hθ').trans
      (altSliceOver.coneVertex_congr h₁ _
        (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm (j ≫ g)))
  · exact (altSliceOver.δ_zero_coneEdge _ _ hθ).trans
      (altSliceOver.coneVertex_congr h₀ _ (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g))
  · exact (altSliceOver.forget_app_coneEdge m θ hθ).trans h₂

end OperadicNerve

end InfinityCat
