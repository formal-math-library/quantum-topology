import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction

/-!
# Central elements of a prestack in groupoids move its dg points

Elements of the centre of a prestack in groupoids that are constant on algebras move the chains of
points, so a monoid of them acts on the dg points of the de Rham prestack over their algebras.  A
morphism of prestacks in groupoids that carries one family of elements to another commutes with
the actions.

## Main definitions and results

* `LanglandsTheory.Hecke.centrePoints`: the action.
* `LanglandsTheory.Hecke.centrePoints_natural`: **naturality**.
* `LanglandsTheory.Hecke.centrePoints_loop`: the loop of an element at a dg point.
* `LanglandsTheory.Hecke.involutionHom`: the group of order two acting through an involution.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {M : Type (u + 1)} [Monoid M]
  (φ : M →* X.baseCenter) (ψ : M →* Y.baseCenter)

/-- The elements of the centre of the chains of elements of the monoid. -/
abbrev centreChains : nerve (SingleObj M) ⟶ nerve (SingleObj X.baseCenter) :=
  nerveMap (SingleObj.mapHom M X.baseCenter φ)

/-- The dg point moved along a chain of elements. -/
def movedPoint {d : SimplexCategoryᵒᵖ}
    (z : ((Prestack.dgPoints X.deRham : SSet.{u + 1}) ⊗ nerve (SingleObj M)).obj d) :
    (Prestack.dgPoints X.deRham : SSet.{u + 1}).obj d :=
  ⟨(⟨(X.centreMove ((centreChains φ).app d z.2) z.1.1.1.1.1, z.1.1.1.1.2),
      (X.centreMove_pointsProjection _ _).trans z.1.1.1.2⟩, z.1.1.2), z.1.2⟩

/-- **The action of central elements on dg points.** -/
def centrePoints : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⊗ nerve (SingleObj M) ⟶
    Prestack.dgPoints X.deRham where
  app _ := ↾fun z => movedPoint φ z
  naturality _ _ _ := rfl

/-- The unit moves no point. -/
theorem lift_basePoint_centrePoints :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MonoidAction.basePoint M)) ≫
      centrePoints φ = 𝟙 _ := by
  ext d z
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl)
  refine Eq.trans ?_ (X.centreMove_const z.1.1.1.1)
  refine congrArg (fun τ => X.centreMove τ z.1.1.1.1) ?_
  change (centreChains φ).app d ((nerve (SingleObj M)).map _ _) = _
  rw [NatTrans.naturality_apply]
  exact congrArg ((nerve (SingleObj X.baseCenter)).map _) (ComposableArrows.ext₀ rfl)

/-- The action keeps the algebras. -/
theorem centrePoints_algebra :
    centrePoints φ ≫ Prestack.dgPoints.algebra X.deRham =
      fst _ _ ≫ Prestack.dgPoints.algebra X.deRham :=
  rfl

/-- The trivial elements do not move points. -/
theorem centrePoints_one : centrePoints (1 : M →* X.baseCenter) = fst _ _ := by
  ext d z
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl)
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact Category.id_comp _

/-- **Naturality**: a morphism that carries the elements of one action to those of another
commutes with them. -/
theorem centrePoints_natural (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (h : ∀ m a, F.map ((φ m).1.app a) = (ψ m).1.app (F.obj a)) :
    Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) ▷ nerve (SingleObj M) ≫ centrePoints ψ =
      centrePoints φ ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) := by
  ext d z
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl)
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  let τ : ComposableArrows (SingleObj M) d.unop.len := z.2
  let c : ComposableArrows X.obj d.unop.len := z.1.1.1.1.1
  change (ψ (τ.map f)).1.app (F.obj (c.obj i)) ≫ F.map (c.map f) =
    F.map ((φ (τ.map f)).1.app (c.obj i) ≫ c.map f)
  rw [F.map_comp, h]

/-- The loop of an element at a dg point: the element at its chain, constant in the algebras. -/
theorem centrePoints_loop (m : M) (v : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (e : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋1⦌)
    (he : e.1.1.1.1 = ComposableArrows.mk₁ ((φ m).1.app (v.1.1.1.1.obj 0)))
    (he₁ : e.1.1.1.2 = (animatedAlgebras k).σ 0 v.1.1.1.2)
    (he₂ : e.1.2 = (DGAlgebra k).σ 0 v.1.2) :
    (centrePoints φ).app _ ((Prestack.dgPoints X.deRham : SSet.{u + 1}).σ 0 v,
      (MonoidAction.elementEdge m).edge) = e := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ he₁.symm)) he₂.symm)
  rw [he]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (φ m).1.app (v.1.1.1.1.obj 0) ≫ v.1.1.1.1.map (𝟙 0) = _
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The elements of the group of order two as the powers of an element of square one. -/
def involutionHom {N : Type*} [Monoid N] (β : N) (hβ : β * β = 1) : ULift.{u + 1} ℤˣ →* N where
  toFun ε := if ε.down = 1 then 1 else β
  map_one' := if_pos rfl
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [hβ]

/-- The non-trivial element gives the element of square one. -/
theorem involutionHom_neg_one {N : Type*} [Monoid N] (β : N) (hβ : β * β = 1) :
    involutionHom.{u} β hβ ⟨-1⟩ = β := by
  simp [involutionHom]

end LanglandsTheory.Hecke

end
