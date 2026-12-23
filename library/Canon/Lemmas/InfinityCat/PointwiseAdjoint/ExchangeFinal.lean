import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.Descent.AdjointFromFinal
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CommaSquares
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence

/-!
# Exchange maps from final objects

A commutative square of functors with right adjoints has invertible exchange map when it carries
the counits of the first adjunction to final objects over their targets: the component of the
exchange map at `y` is the comparison of the image of the value at `y` with the value of the
second right adjoint, and final objects are unique.  More generally a component is invertible
exactly when the square followed by the counit gives a final object.  So base change for
pushforward can be proved on the level of right Kan extensions.

## Main results

* `InfinityCat.overObjects.exists_isIso_comp_eq`: final objects over `d` are isomorphic over `d`
  in the homotopy category.
* `InfinityCat.Adjunction.isStronglyFinal_pointOfEdge_iff`: final objects and transposes.
* `InfinityCat.Adjunction.isIso_component_iff_isStronglyFinal`,
  `InfinityCat.Adjunction.isIso_component_iff_mapSquare`: one component of an exchange map.
* `InfinityCat.Adjunction.isExchangeEquivalence_of_isStronglyFinal`: the criterion.
* `InfinityCat.Adjunction.isStronglyFinal_mapSquare_counitObject`: conversely, if the exchange map
  is invertible the images of the counits are final.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The class of an edge read between equal vertices. -/
theorem eqToHom_comp_homMk {X : SSet.{u}} [Quasicategory X] {x x' z : X _⦋0⦌} (e : Edge x z)
    (h : x = x') (he) :
    eqToHom he ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk (e.ofEq h rfl).toTruncated := by
  subst h
  exact (congrArg (· ≫ _) (eqToHom_refl _ he)).trans (Category.id_comp _)

namespace overObjects

variable {C C' D D' : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'} {d : D _⦋0⦌} {d' : D' _⦋0⦌}

/-- An edge between objects over `d` gives a map of their sources over `d` in the homotopy
category. -/
theorem exists_comp_eq_of_edge [Quasicategory C] [Quasicategory D] {a a' : C _⦋0⦌}
    {ε : Edge (F.app _ a) d} {ε' : Edge (F.app _ a') d}
    (e : Edge (SSet.yonedaEquiv (pointOfEdge ε)) (SSet.yonedaEquiv (pointOfEdge ε'))) :
    ∃ f : Edge a a', f.edge = (base F d).app _ e.edge ∧
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε'.toTruncated =
        HomotopyCategory.homMk ε.toTruncated :=
  ⟨(e.map (base F d)).ofEq (base_app_pointOfEdge ε) (base_app_pointOfEdge ε'), rfl,
    homMk_comp_homMk_of_edge_pointOfEdge e⟩

/-- Two final objects over `d` differ by an isomorphism of the homotopy category over `d`. -/
theorem exists_isIso_comp_eq [Quasicategory C] [Quasicategory D] {a a' : C _⦋0⦌}
    {ε : Edge (F.app _ a) d} {ε' : Edge (F.app _ a') d}
    (h : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε)))
    (h' : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε'))) :
    ∃ f : Edge a a', IsIso (HomotopyCategory.homMk f.toTruncated) ∧
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε'.toTruncated =
        HomotopyCategory.homMk ε.toTruncated := by
  obtain ⟨e⟩ := h'.nonempty_edge (SSet.yonedaEquiv (pointOfEdge ε))
  obtain ⟨f, hf, hfε⟩ := exists_comp_eq_of_edge e
  exact ⟨f, (isInvertibleEdge_iff_isIso_class f).1 (isInvertibleEdge_of_edge_eq
    (f := e.map (base F d)) (f' := f) hf.symm ((h.isInvertibleEdge h' e).map (base F d))), hfε⟩

/-- The image of an object over `d` under a commutative square, as an arrow. -/
theorem pointOfEdge_mapSquare {a : C ⟶ C'} {b : D ⟶ D'} {h : F ≫ b = a ≫ F'}
    {hd : b.app _ d = d'} {x : C _⦋0⦌} (ε : Edge (F.app _ x) d)
    (ε' : Edge (F'.app _ (a.app _ x)) d') (he : ε'.edge = b.app _ ε.edge) :
    pointOfEdge ε ≫ mapSquare a b h hd = pointOfEdge ε' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, comp_mapSquare_base, ← Category.assoc, pointOfEdge_base,
      pointOfEdge_base, SSet.yonedaEquiv_symm_comp]
  · rw [homotopy_comp_mapSquare, homotopy_pointOfEdge, homotopy_pointOfEdge, he,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc]

end overObjects

namespace Adjunction

open TwoCells

attribute [local instance] Adjunction.quasicategory_obj

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- The component of the counit at `d`, as an arrow from the value of `F` to `d`. -/
def counitArrow (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    Edge (F.hom.app _ (G.hom.app _ d)) d :=
  TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit adj.ι₁_counit d

/-- The counit at `d` as an object over `d` is the arrow of the component of the counit. -/
theorem counitObject_eq_pointOfEdge (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    adj.counitObject d = SSet.yonedaEquiv (overObjects.pointOfEdge (adj.counitArrow d)) := by
  refine congrArg SSet.yonedaEquiv (overObjects.hom_ext ?_ ?_)
  · rw [overObjects.mk_base, overObjects.pointOfEdge_base, SSet.yonedaEquiv_symm_zero]
  · rw [overObjects.homotopy_mk, overObjects.homotopy_pointOfEdge]
    refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _).symm)
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    exact congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

variable (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G')

/-- The transpose of an arrow that factors through the counit by an edge is that edge. -/
theorem homEquiv_eq_homMk {a : C.obj _⦋0⦌} {y : D.obj _⦋0⦌} {ε : Edge (F.hom.app _ a) y}
    (f : Edge a (G.hom.app _ y))
    (hf : HomotopyCategory.homMk (f.map F.hom).toTruncated ≫
      HomotopyCategory.homMk (adj.counitArrow y).toTruncated =
        HomotopyCategory.homMk ε.toTruncated) :
    adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk y)
      (HomotopyCategory.homMk ε.toTruncated) = HomotopyCategory.homMk f.toTruncated := by
  refine (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk a)
    (HomotopyCategory.mk y)).symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
  refine ((CategoryTheory.Adjunction.homEquiv_counit (adj := adj.homotopyCategoryAdjunction)
    (HomotopyCategory.mk a) (HomotopyCategory.mk y) (HomotopyCategory.homMk f.toTruncated)).trans
      ?_).symm
  exact hf

/-- **An object over `y` is final exactly when its arrow corresponds to an isomorphism.** -/
theorem isStronglyFinal_pointOfEdge_iff {a : C.obj _⦋0⦌} {y : D.obj _⦋0⦌}
    (ε : Edge (F.hom.app _ a) y) :
    IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) ↔
      IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk a)
        (HomotopyCategory.mk y) (HomotopyCategory.homMk ε.toTruncated)) := by
  have hfin := adj.isStronglyFinal_counitObject y
  rw [counitObject_eq_pointOfEdge] at hfin
  have := quasicategory_overObjects F.hom y
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, hfε⟩ := overObjects.exists_isIso_comp_eq h hfin
    rw [adj.homEquiv_eq_homMk f hfε]
    exact hf
  · obtain ⟨e⟩ := hfin.nonempty_edge (SSet.yonedaEquiv (overObjects.pointOfEdge ε))
    let f := (e.map (overObjects.base F.hom y)).ofEq (overObjects.base_app_pointOfEdge ε)
      (overObjects.base_app_pointOfEdge (adj.counitArrow y))
    rw [adj.homEquiv_eq_homMk f (overObjects.homMk_comp_homMk_of_edge_pointOfEdge e)] at h
    refine hfin.of_edge_to (e := e) (overObjects.isConservative_base F.hom y e ?_)
    exact isInvertibleEdge_of_edge_eq (f := f) rfl ((isInvertibleEdge_iff_isIso_class f).2 h)

/-- **The component of an exchange map at `y` is invertible exactly when the square followed by
the counit gives a final object over the image of `y`.** -/
theorem isIso_component_iff_isStronglyFinal {a : C ⟶ C'} {b : D ⟶ D'}
    {α : C.obj ⊗ Δ[1] ⟶ D'.obj} (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom)
    {d : D.obj ⊗ Δ[1] ⟶ C'.obj} (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom)
    (hd : IsExchangeMap adj adj' a b α d) (y : D.obj _⦋0⦌)
    (ε : Edge (F'.hom.app _ (a.hom.app _ (G.hom.app _ y))) (b.hom.app _ y))
    (hε : HomotopyCategory.homMk ε.toTruncated = HoCat.component α α₀ α₁ (G.hom.app _ y) ≫
      (HoCat.functor b).map (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y))) :
    IsIso (HoCat.component (f := G ≫ a) (g := b ≫ G') d d₀ d₁ y) ↔
      IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
  obtain ⟨d', d₀', d₁', hd', hc⟩ := exists_isExchangeMap_component adj adj' a b α α₀ α₁
  rw [component_eq_of_twoCell_eq (h₀ := d₀) (h₁ := d₁) (h₀' := d₀') (h₁' := d₁')
    (twoCell_eq_of_isExchangeMap hd hd') y, adj'.isStronglyFinal_pointOfEdge_iff ε]
  have h : adj'.homotopyCategoryAdjunction.homEquiv
      (HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y))) (HomotopyCategory.mk (b.hom.app _ y))
      (HomotopyCategory.homMk ε.toTruncated) =
        HoCat.component (f := G ≫ a) (g := b ≫ G') d' d₀' d₁' y := by
    refine (adj'.homotopyCategoryAdjunction.homEquiv _ _).symm.injective
      ((Equiv.symm_apply_apply _ _).trans ?_)
    exact hε.trans ((hc y).symm.trans (CategoryTheory.Adjunction.homEquiv_counit
      (adj := adj'.homotopyCategoryAdjunction) _ _ _).symm)
  exact Iff.of_eq (congrArg (fun m => IsIso m) h.symm)

/-- For a commutative square, the component at `y` is invertible exactly when the image of the
counit is final. -/
theorem isIso_component_iff_mapSquare {a : C ⟶ C'} {b : D ⟶ D'}
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom) {d : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom)
    (hd : IsExchangeMap adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom) d) (y : D.obj _⦋0⦌) :
    IsIso (HoCat.component (f := G ≫ a) (g := b ≫ G') d d₀ d₁ y) ↔
      IsStronglyFinal
        ((overObjects.mapSquare a.hom b.hom w rfl).app _ (adj.counitObject y)) := by
  have hu : a ≫ F' = F ≫ b := ObjectProperty.hom_ext _ w.symm
  let ε : Edge (F'.hom.app _ (a.hom.app _ (G.hom.app _ y))) (b.hom.app _ y) :=
    ((adj.counitArrow y).map b.hom).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) (G.hom.app _ y)) rfl
  rw [counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
    overObjects.pointOfEdge_mapSquare (adj.counitArrow y) ε rfl]
  refine isIso_component_iff_isStronglyFinal adj adj' (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) d₀ d₁ hd y ε ?_
  rw [HoCat.component_fst_eqToHom hu]
  exact (eqToHom_comp_homMk ((adj.counitArrow y).map b.hom) _ _).symm

/-- **An exchange map is invertible when the images of the counits are final.** -/
theorem isExchangeEquivalence_of_isStronglyFinal (a : C ⟶ C') (b : D ⟶ D')
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom)
    (h : ∀ y : D.obj _⦋0⦌, IsStronglyFinal
      ((overObjects.mapSquare a.hom b.hom w rfl).app _ (adj.counitObject y))) :
    IsExchangeEquivalence adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom) := by
  have hu : a ≫ F' = F ≫ b := ObjectProperty.hom_ext _ w.symm
  obtain ⟨d, d₀, d₁, hd, -⟩ := exists_isExchangeMap_component adj adj' a b
    (fst _ Δ[1] ≫ (a ≫ F').hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  exact ⟨d, hd, (isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := b ≫ G') d d₀ d₁).2
    fun y => (isIso_component_iff_mapSquare adj adj' w d₀ d₁ hd y).2 (h y)⟩

/-- **The images of the counits are final when the exchange map is invertible.** -/
theorem isStronglyFinal_mapSquare_counitObject (a : C ⟶ C') (b : D ⟶ D')
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom)
    (h : IsExchangeEquivalence adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom)) (y : D.obj _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare a.hom b.hom w rfl).app _ (adj.counitObject y)) := by
  obtain ⟨d, hd, hi⟩ := h
  have d₀ : ι₀ ≫ d = (G ≫ a).hom := hd.2.2.1
  have d₁ : ι₁ ≫ d = (b ≫ G').hom := hd.2.2.2.1
  exact (isIso_component_iff_mapSquare adj adj' w d₀ d₁ hd y).1
    ((isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := b ≫ G') d d₀ d₁).1 hi y)

end Adjunction

end InfinityCat
