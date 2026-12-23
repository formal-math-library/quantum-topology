import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Invertible transformations from the identity

An invertible transformation from the identity of a quasicategory to an endomorphism is an
isomorphism of functors on the homotopy category.  Where a component of the transformation is the
image of an endomorphism of another quasicategory, the isomorphism is the image of its class.

## Main result

* `InfinityCat.exists_iso_of_isInvertibleTransformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A conjugate by equalities of objects, taken back at the target. -/
theorem eqToHom_comp_eq_conj_comp_eqToHom {C : Type*} [Category C] {A A' B B' : C} (p : A = A')
    (c : A' ⟶ B) (q : B = B') (r : B' = B) :
    eqToHom p ≫ c = (eqToHom p ≫ c ≫ eqToHom q) ≫ eqToHom r := by
  simp

/-- **An invertible transformation from the identity is an isomorphism of functors of homotopy
categories**, given by the class of an edge where its component is the image of the edge. -/
theorem exists_iso_of_isInvertibleTransformation {Q : SSet.{u}} [Quasicategory Q] {g : Q ⟶ Q}
    {h : Q ⊗ Δ[1] ⟶ Q} (h₀ : ι₀ ≫ h = 𝟙 Q) (h₁ : ι₁ ≫ h = g) (hh : IsInvertibleTransformation h) :
    ∃ ν : 𝟭 (hoFunctor.obj Q) ≅ (hoFunctor.map g).toFunctor,
      ∀ {B : SSet.{u}} (r : B ⟶ Q) {b : B _⦋0⦌} (E : Edge b b),
        SSet.yonedaEquiv (lift (SSet.const (r.app _ b)) (𝟙 Δ[1]) ≫ h) = r.app _ E.edge →
        ∃ p, ν.hom.app ((hoFunctor.map r).toFunctor.obj (SSet.hoObj b)) =
          (hoFunctor.map r).toFunctor.map (edgeHoClass E) ≫ eqToHom p := by
  let D : SSet.QCat.{u} := ⟨Q, ‹_›⟩
  let g' : D ⟶ D := ObjectProperty.homMk g
  let c := TwoCells.componentEdge (f := 𝟙 D) (g := g') h h₀ h₁
  let η := TwoCells.homotopyNatTrans (f := 𝟙 D) (g := g') h h₀ h₁
  have hη : IsIso η := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ η fun x => ?_
    obtain ⟨M, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact (isInvertibleEdge_iff_isIso_class (c M)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := c M) (Edge.mk_edge _ _ _) (hh M))
  let i : 𝟭 (hoFunctor.obj Q) = HoCat.functor (𝟙 D) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id Q)).symm
  refine ⟨eqToIso i ≪≫ @asIso _ _ _ _ η hη, fun r b E hE => ?_⟩
  have hp : r.app _ b = g.app _ (r.app _ b) :=
    (E.map r).tgt_eq.symm.trans ((congrArg (Q.δ 0) hE.symm).trans (c (r.app _ b)).tgt_eq)
  refine ⟨congrArg SSet.hoObj hp, ?_⟩
  refine Eq.trans ?_ (congrArg (· ≫ _) (hoFunctor_map_edgeHoClass r E (c (r.app _ b)) hE.symm)).symm
  exact (congrArg (· ≫ η.app _) (eqToHom_app i (SSet.hoObj (r.app _ b)))).trans
    (eqToHom_comp_eq_conj_comp_eqToHom _ _ _ _)

end InfinityCat
