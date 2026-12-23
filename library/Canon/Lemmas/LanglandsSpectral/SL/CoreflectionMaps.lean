import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.LanglandsSpectral.SL.AdjunctionClasses
import Canon.Lemmas.LanglandsSpectral.SL.FibreOverInitial

/-!
# Maps out of the fibre over an initial object

Let `p : X ⟶ S` be an inner fibration and `s₀` strongly initial in `S`.  A restriction to the
fibre over `s₀` along Cartesian arrows is right adjoint to the inclusion, which is fully faithful
on homotopy categories, so it induces homotopy equivalences on the mapping spaces out of the
fibre.

## Main results

* `LanglandsSpectral.isStronglyFinal_pointOfEdge_fibre_point`: Cartesian arrows from the fibre.
* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_coreflection`: the equivalences.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An inner fibration stays one over the product with a point. -/
theorem innerFibration_lift_point [InnerFibration p] :
    InnerFibration (lift p (stdSimplex.isTerminalObj₀.from X)) := by
  refine ⟨?_⟩
  rintro _ _ i hi
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨⟨l⟩⟩ := ((inferInstance : InnerFibration p).mem i hi).sq_hasLift
    (⟨(congrArg (σ ≫ ·) (lift_fst _ (stdSimplex.isTerminalObj₀.from X))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) sq.w).trans
        (Category.assoc _ _ _)))⟩ : CommSq σ i p (τ ≫ fst _ _))
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans ((congrArg (l.l ≫ ·) (lift_fst _ _)).trans l.fac_right))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- A Cartesian edge stays Cartesian over the product with a point. -/
theorem isCartesianEdge_lift_fromPoint {e : X _⦋1⦌} (he : SSet.IsCartesianEdge p e) :
    SSet.IsCartesianEdge (lift p (stdSimplex.isTerminalObj₀.from X)) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n σ (τ ≫ fst _ _) hσ
    ⟨(congrArg (σ ≫ ·) (lift_fst _ (stdSimplex.isTerminalObj₀.from X))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) sq.w).trans
        (Category.assoc _ _ _)))⟩
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans ((congrArg (l.l ≫ ·) (lift_fst _ _)).trans l.fac_right))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

variable [InnerFibration p] {s₀ : S _⦋0⦌}

/-- A Cartesian edge from the fibre over a strongly initial object is final among the arrows from
the fibre to its target. -/
theorem isStronglyFinal_pointOfEdge_fibre_point (hs₀ : IsStronglyInitial s₀) {x : X _⦋0⦌}
    {a : (fibre p s₀ : SSet.{u}) _⦋0⦌} (ε : Edge ((fibre p s₀).ι.app _ a) x)
    (hε : SSet.IsCartesianEdge p ε.edge) :
    IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
  have := innerFibration_lift_point (p := p)
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  refine isStronglyFinal_pointOfEdge_fibre (q := stdSimplex.isTerminalObj₀.from X) hs₀ ε
    (isCartesianEdge_lift_fromPoint hε) ?_
  exact (isInvertibleEdge_iff_edge _).2
    ⟨(Edge.InvStruct.invStructId ((stdSimplex.isTerminalObj₀.from X).app _ x)).ofEq
      (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

/-- **Restriction to the fibre over a strongly initial object is an equivalence on the maps out
of this fibre.** -/
theorem isHomotopyEquivalence_mapSpaceMap_coreflection [Quasicategory X] [Quasicategory S]
    (hs₀ : IsStronglyInitial s₀) {U : X ⟶ (fibre p s₀ : SSet.{u})} {H : X ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ H = U ≫ (fibre p s₀).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ x, SSet.IsCartesianEdge p (homotopyTrace H x))
    (a : (fibre p s₀ : SSet.{u}) _⦋0⦌) (y : X _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U ((fibre p s₀).ι.app _ a) y) := by
  have := quasicategory_fibre p s₀
  let C : SSet.QCat.{u} := ⟨(fibre p s₀ : SSet.{u}), inferInstance⟩
  let D : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let F : C ⟶ D := ObjectProperty.homMk (fibre p s₀).ι
  have hsπ : arrowsFrom.mk U H h₀ ≫ arrowsFrom.π F.hom = 𝟙 _ :=
    (arrowsFrom.ι₁_homotopy _).symm.trans
      ((congrArg (ι₁ ≫ ·) (arrowsFrom.homotopy_mk _ _ _)).trans h₁)
  have hfin : ∀ d, IsFinalOver (arrowsFrom.π F.hom) ((arrowsFrom.mk U H h₀).app _ d) := fun d => by
    let ε : Edge ((fibre p s₀).ι.app _ (U.app _ d)) d := Edge.mk (homotopyTrace H d)
      ((δ_one_component _ _).trans (congrArg (fun φ => φ.app _ d) h₀))
      ((δ_zero_component _ _).trans (congrArg (fun φ => φ.app _ d) h₁))
    refine arrowsFrom.isFinalOver_of_isStronglyFinal (F := (fibre p s₀).ι) _ _
      (congrArg (fun φ => φ.app _ d) hsπ)
      (isStronglyFinal_pointOfEdge_fibre_point hs₀ ε (hH d)) ?_ ?_
    · rw [Equiv.symm_apply_apply, overObjects.pointOfEdge_base, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc, arrowsFrom.mk_base, SSet.yonedaEquiv_symm_comp]
    · rw [Equiv.symm_apply_apply, overObjects.homotopy_pointOfEdge]
      refine (congrArg arrowsFrom.homotopy (SSet.yonedaEquiv_symm_comp d _).symm).trans ?_
      refine (arrowsFrom.homotopy_comp _ _).trans
        ((congrArg (_ ≫ ·) (arrowsFrom.homotopy_mk _ _ _)).trans ?_)
      refine Eq.trans ?_ (congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·)
        (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm)
      rw [← Category.assoc, SSet.yonedaEquiv_symm_zero]
      congr 1
  obtain ⟨adj⟩ := nonempty_adjunction_of_section (F := F) (G := ObjectProperty.homMk U) hsπ hfin
    (arrowsFrom.mk_base _ _ _).symm
  -- the inclusion is fully faithful on homotopy categories
  have hbij : ∀ x z : C.obj _⦋0⦌, Function.Bijective
      fun g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
        Truncated.HomotopyCategory.mk z => (HoCat.functor F).map g := fun x z => by
    have hc : SSet.IsCartesianEdge p (Edge.id (F.hom.app _ z)).edge :=
      InfinityCat.isCartesianEdge_of_isInvertibleEdge inferInstance _
        (InfinityCat.isInvertibleEdge_id _)
    have h := overObjects.bijective_map_comp_of_isStronglyFinal
      (isStronglyFinal_pointOfEdge_fibre_point hs₀ (Edge.id (F.hom.app _ z)) hc) x
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) h
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  have hfull : (HoCat.functor F).Full := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact (hbij x z).2⟩
  have hfaith : (HoCat.functor F).Faithful := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact fun {g g'} h => (hbij x z).1 h⟩
  exact isHomotopyEquivalence_mapSpaceMap_rightAdjoint adj hfull hfaith a y

end LanglandsSpectral

end
