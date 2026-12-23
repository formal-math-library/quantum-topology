import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.OrderedElementsModule
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# The trivial action on a partial order

The one point acts trivially on a partial order `L`: the families over the finite sets with a
marked point are constant at `L`, and their functors are identities.  So every object, that is the
one object, acts by the identity.

## Main definitions and results

* `FurtherNotions.TrivialAction.points`, `FurtherNotions.TrivialAction.families`: the functors.
* `FurtherNotions.TrivialAction.areNaturallyEquivalent_act`: objects act by the identity.
* `FurtherNotions.TrivialAction.exists_isPresentable`: when the infinity-category is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions.TrivialAction

/-- An edge of a fibre of ordered elements goes up. -/
theorem fibreVal_le {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}} {b : B}
    {v w : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌}
    (e : Edge v w) : OrderedAction.fibreVal v ≤ OrderedAction.fibreVal w := by
  have h : OrderedAction.fibreVal ((fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) :
      SSet.{u}).δ 1 e.edge) ≤ OrderedAction.fibreVal ((fibre _ _ : SSet.{u}).δ 0 e.edge) := by
    rw [OrderedAction.fibreVal, OrderedAction.fibreVal, δ_naturality_apply, δ_naturality_apply]
    exact (ComposableArrows.hom ((OrderedElements.fibreIso F b).inv.app _ e.edge)).down
  exact (congrArg OrderedAction.fibreVal e.src_eq).symm.trans_le
    (h.trans_eq (congrArg OrderedAction.fibreVal e.tgt_eq))

/-- The one point as a family on the pointed finite sets. -/
abbrev points : FinPtd.{u} ⥤ PartOrd.{u} :=
  (Functor.const _).obj (PartOrd.of PUnit.{u + 1})

variable (L : Type u) [PartialOrder L]

/-- The partial order at every finite set with a marked point. -/
abbrev families : MarkedFin.{u} Unit ⥤ PartOrd.{u} :=
  (Functor.const _).obj (PartOrd.of L)

/-- The map to the point. -/
abbrev toPoints : families L ⟶ MarkedFin.collapse ⋙ points.{u} where
  app _ := PartOrd.ofHom ⟨fun _ => PUnit.unit, fun _ _ _ => le_rfl⟩

/-- The one point is a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_points :
    IsSymmetricMonoidal (nerveMap (OrderedElements.π points.{u})) :=
  OrderedElementsModule.isSymmetricMonoidal _ (fun _ _ _ _ => le_rfl)
    fun _ _ => ⟨PUnit.unit, fun _ => rfl⟩

/-- All edges of the one point are coCartesian. -/
theorem isCoCartesianEdge_points (e : (nerve (OrderedElements points.{u})) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (OrderedElements.π points.{u})) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (OrderedElements.isCoCartesianEdge_iff _ f).2 rfl

/-- An element of the partial order over `{1, …, n}` is one over the empty set. -/
theorem isIso_lift_fibres (n : ℕ)
    (f : (fibre (nerveMap (OrderedElements.π (families L))) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (nerveMap (OrderedElements.π points)) (NFin.pt n))
    (hf : f ≫ (fibre (nerveMap (OrderedElements.π points)) (NFin.pt n)).ι =
      (fibre (nerveMap (OrderedElements.π (families L))) (NMarked.pt n)).ι ≫
        nerveMap (OrderedElementsModule.toOrdered (toPoints L))) :
    IsIso (lift f (OrderedElements.pushMap (families L)
      (OrderedElementsModule.forgetAll.{u} n))) :=
  OrderedElementsModule.isIso_lift_fibres (toPoints L) n f hf (fun _ _ _ h => h)
    fun _ y => ⟨y, rfl, rfl⟩

/-- All maps to a fibre of the one point are equal. -/
theorem hom_fibre_points_ext {b : FinPtd.{u}} {K : SSet.{u}} (f f' : K ⟶
    (fibre (nerveMap (OrderedElements.π points.{u})) (nerveEquiv.symm b) : SSet.{u})) : f = f' :=
  (cancel_mono (OrderedElements.fibreIso points b).inv).1
    (nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ (OrderedElements.Fibre.ext rfl))

/-- All maps to the monoidal infinity-category of the one point are equal. -/
theorem hom_points_ext {K : SSet.{u}} (f f' : K ⟶
    (deltaUnderlying 1 (associativeMonoidal (nerveMap (OrderedElements.π points.{u}))) :
      SSet.{u})) : f = f' := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (OrderedElements.π points.{u})) (NDelta.cut.{u} 1))
    (s := NDelta.corolla 1) (v := NFin.pt 1) (ComposableArrows.ext₀ rfl)
  exact (cancel_mono e.hom).1 (hom_fibre_points_ext _ _)

/-- Functors associated to edges with the same ends are naturally equivalent, and equivalences. -/
theorem areNaturallyEquivalent_of_isAssociatedFunctor {v w : (NMarked.{u} Unit) _⦋0⦌}
    {φ ψ : Edge v w}
    {F G : (fibre (nerveMap (OrderedElements.π (families L))) v : SSet.{u}) ⟶
      fibre (nerveMap (OrderedElements.π (families L))) w}
    (hF : IsAssociatedFunctor (nerveMap (OrderedElements.π (families L))) φ F)
    (hG : IsAssociatedFunctor (nerveMap (OrderedElements.π (families L))) ψ G) :
    IsEquivalence F ∧ AreNaturallyEquivalent F G := by
  have hp := OrderedElements.isCoCartesianFibration_nerveMap_π (families L)
  have := hp.1
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective w
  have : Quasicategory (nerve (MarkedFin.{u} Unit)) := inferInstance
  have : Quasicategory (fibre (nerveMap (OrderedElements.π (families L))) (nerveEquiv.symm b) :
    SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (nerveMap (OrderedElements.π (families L))) (nerveEquiv.symm c) :
    SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨f, hf⟩ := exists_eq_mk₁ φ.edge φ.src_eq φ.tgt_eq
  obtain ⟨g, hg⟩ := exists_eq_mk₁ ψ.edge ψ.src_eq ψ.tgt_eq
  have h₁ := hF.areNaturallyEquivalent hp (f' := nerve.edgeMk f) hf
    (OrderedElements.isAssociatedFunctor_pushMap (families L) f)
  have h₂ := hG.areNaturallyEquivalent hp (f' := nerve.edgeMk g) hg
    (OrderedElements.isAssociatedFunctor_pushMap (families L) g)
  refine ⟨IsEquivalence.of_areNaturallyEquivalent ?_ h₁.symm, h₁.trans h₂.symm⟩
  have e : IsIso (nerveMap (OrderedElements.pushFunctor (families L) f)) :=
    ⟨nerveMap { obj := fun x => ⟨x.val⟩, map := fun h => ⟨h.down⟩ }, rfl, rfl⟩
  have : IsIso (OrderedElements.pushMap (families L) f) := by
    rw [OrderedElements.pushMap]
    infer_instance
  exact isEquivalence_of_isIso _

/-- **Objects act by the identity**, in every restriction of the trivial action to a left action. -/
theorem areNaturallyEquivalent_act {X Y : SSet.{u}} {p : Y ⟶ NDelta.{u} 1} {r : X ⟶ Y}
    {t : X ⟶ nerve (OrderedElements (families L))} {g : NDelta.{u} 1 ⟶ NMarked.{u} Unit}
    (sq : IsPullback t (r ≫ p) (nerveMap (OrderedElements.π (families L))) g)
    (hY : ∀ {K : SSet.{u}} (f f' : K ⟶ (deltaUnderlying 1 p : SSet.{u})), f = f')
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      tensoredUnderlying p r} (hT : IsActionFunctor p r T)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    AreNaturallyEquivalent (lift (SSet.const a) (𝟙 _) ≫ T) (𝟙 _) := by
  have hp := OrderedElements.isCoCartesianFibration_nerveMap_π (families L)
  have := hp.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun v => quasicategory_fibre (nerveMap (OrderedElements.π (families L))) v
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  have hdesc : ∀ e : X _⦋1⦌, IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge (nerveMap (OrderedElements.π (families L))) (t.app _ e) := fun e he =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq e).2 he
  let e₀ := fibreIsoOfIsPullback sq (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  let e₁ := fibreIsoOfIsPullback sq (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  have hQ₀ : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    quasicategory_of_iso e₀.symm
  obtain ⟨hE, hFD⟩ := areNaturallyEquivalent_of_isAssociatedFunctor L
    (hF.of_isPullback_of_forall sq hdesc) (hD.of_isPullback_of_forall sq hdesc)
  have e : ∀ G : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
      e₁.hom ≫ (e₁.inv ≫ G ≫ e₀.hom) ≫ e₀.inv = G := fun G => by simp
  have hFe : IsEquivalence F := e F ▸ hE.iso_comp_iso e₁ e₀.symm
  have hFD' : AreNaturallyEquivalent F D := by
    have := (hFD.comp_right e₀.inv).comp_left e₁.hom
    exact (congrArg₂ AreNaturallyEquivalent (e F) (e D)).mp this
  refine hFe.cancel_left ?_
  rw [Category.comp_id, ← Category.assoc, comp_lift, comp_const, Category.comp_id, hY (SSet.const a)
    (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))]
  exact hDT.symm.trans hFD'.symm

/-- The infinity-category acted on is the nerve of the partial order, so it is presentable if this
nerve is. -/
theorem exists_isPresentable {X Y : SSet.{u}} {p : Y ⟶ NDelta.{u} 1} {r : X ⟶ Y}
    {t : X ⟶ nerve (OrderedElements (families L))} {g : NDelta.{u} 1 ⟶ NMarked.{u} Unit}
    (sq : IsPullback t (r ≫ p) (nerveMap (OrderedElements.π (families L))) g)
    (h : InfinityCat.IsPresentable.{w} (nerve L)) :
    ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{u}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p r : SSet.{u}) := by
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (g.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq hb.symm
  let o : nerve L ≅ nerve (OrderedElements.Fibre (families L) b) :=
    { hom := OrderedAction.chainMap
        { obj := fun x => (⟨x⟩ : OrderedElements.Fibre (families L) b)
          map := fun h => (PLift.up h.le : PLift _) }
      inv := OrderedAction.chainMap'
        { obj := fun v : OrderedElements.Fibre (families L) b => (v.val : L)
          map := fun h => homOfLE (PLift.down h) }
      hom_inv_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
      inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl }
  let i : nerve L ≅ (tensoredUnderlying p r : SSet.{u}) :=
    o ≪≫ OrderedElements.fibreIso (families L) b ≪≫ e.symm
  have hQ : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_of_iso i
  exact ⟨hQ, (@isEquivalence_of_isIso _ _ i.hom i.isIso_hom inferInstance).isPresentable_iff.1 h⟩

end FurtherNotions.TrivialAction
