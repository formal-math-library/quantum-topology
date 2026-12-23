import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.AbsorbedObjects
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# Transport of absorbed objects

Let `M` be left tensored over the monoidal infinity-category underlying `q : V ⟶ N(Fin_*)`.  The
pairs of a family of objects of `V` and of an object of `M` over the products to which they are
absorbed depend, up to equivalence, on the first marked set of a chain alone: along an edge that
fixes first vertices they transport by an equivalence.

## Main results

* `InfinityCat.IsLeftTensored.isEquivalence_transport`
* `InfinityCat.ModuleExistence.absorbedObjects.isEquivalence_of_fixesFirst`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

namespace InfinityCat

/-- A coCartesian fibration transports along a degenerate edge by an equivalence. -/
theorem IsAssociatedFunctor.isEquivalence_of_degenerate {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {a b s : S _⦋0⦌} {f : Edge a b} (hf : f.edge = S.σ 0 s)
    {F : (fibre p a : SSet.{u}) ⟶ fibre p b} (hF : IsAssociatedFunctor p f F) :
    IsEquivalence F := by
  obtain rfl : a = s := f.src_eq.symm.trans ((congrArg (S.δ 1) hf).trans (Edge.id s).src_eq)
  obtain rfl : b = a := f.tgt_eq.symm.trans ((congrArg (S.δ 0) hf).trans (Edge.id a).tgt_eq)
  have := hp.1
  have := quasicategory_fibre p b
  exact (isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
    ((isAssociatedFunctor_id hp b).areNaturallyEquivalent hp (f := Edge.id b) hf.symm hF)

/-- Over an edge of parameters that fixes the starts, coCartesian arrows transport by an
equivalence. -/
theorem coCartesianArrowsOver.isEquivalence_of_start {X S W : SSet.{u}} {p : X ⟶ S}
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) {w w' : W _⦋0⦌} {e : Edge w w'} {s : S _⦋0⦌}
    (he : (g ≫ arrowEnd S 0).app _ e.edge = S.σ 0 s)
    {F : (fibre (proj p g) w : SSet.{u}) ⟶ fibre (proj p g) w'}
    (hF : IsAssociatedFunctor (proj p g) e F) : IsEquivalence F := by
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (e.map (g ≫ arrowEnd S 0))
  have := hp.1
  have := quasicategory_fibre p ((g ≫ arrowEnd S 0).app _ w')
  exact (isEquivalence_startFibre hp w').of_comp_right
    (((isEquivalence_startFibre hp w).comp
      (hG.isEquivalence_of_degenerate (f := e.map (g ≫ arrowEnd S 0)) hp
        he)).of_areNaturallyEquivalent (areNaturallyEquivalent_comp_start hp hF hG))

namespace IsLeftTensored

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} (hM : IsLeftTensored p r)

include hM

/-- An edge of `N(Δᵒᵖ)` that keeps the last vertex keeps the last entry of a family. -/
theorem exists_entries {a b : (NDelta.{u} 1) _⦋0⦌} (f : Edge a b) {m n : ℕ} {φ : ⦋m⦌ ⟶ ⦋n⦌}
    (hf : f.edge = (NDelta.edgeOf.{u} φ).edge) (hφ : φ.toOrderHom (Fin.last m) = Fin.last n)
    {H : (fibre (r ≫ p) a : SSet.{u}) ⟶ fibre (r ≫ p) b} (hH : IsAssociatedFunctor (r ≫ p) f H) :
    ∃ (F : (fibre (r ≫ p) a : SSet.{u}) ⟶ tensoredUnderlying p r)
      (G : (fibre (r ≫ p) b : SSet.{u}) ⟶ tensoredUnderlying p r),
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl a) F) ∧
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl b) G) ∧
          AreNaturallyEquivalent (H ≫ G) F := by
  obtain rfl : a = NDelta.pt fun _ => ⦋n⦌ :=
    f.src_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 1) hf).trans (Edge.src_eq _))
  obtain rfl : b = NDelta.pt fun _ => ⦋m⦌ :=
    f.tgt_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 0) hf).trans (Edge.tgt_eq _))
  obtain rfl := Edge.ext hf
  obtain ⟨F, hF, hE⟩ := hM.segal n
  obtain ⟨G, hG, hE'⟩ := hM.segal m
  refine ⟨F, G, hE, hE', hH.areNaturallyEquivalent_comp (C := (DeltaN.{u} 1)ᵒᵖ)
    hM.isCoCartesianFibration (Quiver.Hom.unop_inj (funext fun _ => ?_)) hG hF⟩
  ext i : 3
  exact hφ

/-- Let `f : X ⟶ A` be a map from a coCartesian fibration over `C` to a monoidal infinity-category
over which `M` is tensored.  Along an edge of `C` whose image keeps the last vertex the pullback of
`M` to `X` transports by an equivalence if `X` does. -/
theorem isEquivalence_transport {X C P : SSet.{u}} {π : X ⟶ C} {γ : C ⟶ NDelta.{u} 1} {f : X ⟶ A}
    {t : P ⟶ X} {s : P ⟶ M} (hX : IsCoCartesianFibration π) (hf : f ≫ p = π ≫ γ)
    (sq : IsPullback t s f r)
    (ht : ∀ e, IsCoCartesianEdge (t ≫ π) e → IsCoCartesianEdge π (t.app _ e))
    (hs : ∀ e, IsCoCartesianEdge (t ≫ π) e → IsCoCartesianEdge (r ≫ p) (s.app _ e))
    {c d : C _⦋0⦌} {e : Edge c d} {m n : ℕ} {φ : ⦋m⦌ ⟶ ⦋n⦌}
    (he : γ.app _ e.edge = (NDelta.edgeOf.{u} φ).edge)
    (hφ : φ.toOrderHom (Fin.last m) = Fin.last n)
    {G : (fibre π c : SSet.{u}) ⟶ fibre π d} (hG : IsAssociatedFunctor π e G)
    (hGe : IsEquivalence G) {F : (fibre (t ≫ π) c : SSet.{u}) ⟶ fibre (t ≫ π) d}
    (hF : IsAssociatedFunctor (t ≫ π) e F) : IsEquivalence F := by
  have hp := hM.isDeltaMonoidal.isCoCartesianFibration
  have hw : s ≫ r ≫ p = (t ≫ π) ≫ γ := by rw [← reassoc_of% sq.w, hf, Category.assoc]
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hM.isCoCartesianFibration (e.map γ)
  obtain ⟨a, b, ha, hb, hab⟩ := hM.exists_entries (e.map γ) he hφ hH
  have := hX.1
  have := hp.1
  have := hM.isCoCartesianFibration.1
  have := quasicategory_fibre π c
  have := quasicategory_fibre π d
  have := quasicategory_fibre (r ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  have := quasicategory_tensorObj (fibre π d : SSet.{u}) (tensoredUnderlying p r)
  have hi := fun x => isIsofibration_fibreMap p r hM.isIsofibration x
  have hc := ha.of_isPullback_lift (hi _) (isPullback_fibreMapOver sq.flip γ hw hf c)
  have hd := hb.of_isPullback_lift (hi _) (isPullback_fibreMapOver sq.flip γ hw hf d)
  refine hd.of_comp_right ((hc.comp (hGe.whiskerRight _)).of_areNaturallyEquivalent ?_)
  rw [comp_lift, lift_whiskerRight, ← Category.assoc F]
  have h := ((areNaturallyEquivalent_comp_fibreMapOver hM.isCoCartesianFibration γ s hw hs hF
    hH).comp_right b).trans (by rw [Category.assoc]; exact hab.comp_left _)
  exact ((hF.areNaturallyEquivalent_comp_fibreMap hX t rfl ht hG).symm.lift_left _).trans
    (h.symm.lift _)

end IsLeftTensored

namespace ModuleExistence.absorbedObjects

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {r : M ⟶ associativeMonoidalTotal q}

/-- **Transport along an edge that fixes first vertices is an equivalence.** -/
theorem isEquivalence_of_fixesFirst (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r)
    (σ : (nerve (NMarked.{u} Unit).Elements) _⦋1⦌) (hσ : FixesFirst (NMarked.{u} Unit) σ)
    (F : (fibre (proj q r) ((nerve (NMarked.{u} Unit).Elements).δ 1 σ) : SSet.{u}) ⟶
      fibre (proj q r) ((nerve (NMarked.{u} Unit).Elements).δ 0 σ))
    (hF : IsAssociatedFunctor (proj q r) (Edge.mk' σ) F) : IsEquivalence F := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨s, hs⟩ := firstVertex_app_of_fixesFirst hσ
  let θ := (ComposableArrows.hom σ).1.unop
  have h₀ : (reversedShapes _).app _ σ = (NDelta.edgeOf.{u} (SimplexCategory.rev.map θ)).edge := by
    obtain ⟨c, d, f, rfl⟩ := ComposableArrows.mk₁_surjective σ
    exact nerveMap_app_mk₁ (reversedShape _) f
  have h₁ : (SimplexCategory.rev.map θ).toOrderHom (Fin.last _) = Fin.last _ :=
    (congrArg Fin.rev ((congrArg θ.toOrderHom (Fin.rev_last _)).trans hσ)).trans (Fin.rev_zero _)
  have h₂ : (pointedAbsorption ≫ arrowEnd _ 0).app _ σ =
      NFin.{u}.σ 0 (NMarked.collapse.app _ s) := by
    rw [Category.assoc, map_arrowEnd, reassoc_of% absorptionArrows_start, NatTrans.comp_app_apply,
      hs, SSet.σ_naturality_apply]
  have hp := coCartesianArrowsOver.isCoCartesianFibration_proj (g := pointedAbsorption)
    hq.isCoCartesianFibration
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (Edge.mk' σ)
  have hGe := coCartesianArrowsOver.isEquivalence_of_start (e := Edge.mk' σ)
    hq.isCoCartesianFibration h₂ hG
  exact hr.isEquivalence_transport (e := Edge.mk' σ) hp (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
    (fun e he => coCartesianArrowsOver.isCoCartesianEdge_proj_of_start hq.isCoCartesianFibration
      ((isCoCartesianEdge_proj_iff hq hr e).1 he).1)
    (fun e he => ((isCoCartesianEdge_proj_iff hq hr e).1 he).2) h₀ h₁ hG hGe hF

end ModuleExistence.absorbedObjects

end InfinityCat
