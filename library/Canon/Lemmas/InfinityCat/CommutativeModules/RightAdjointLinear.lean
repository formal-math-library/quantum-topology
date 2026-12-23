import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation
import Canon.Lemmas.InfinityCat.LinearAdjoint.ColimitMate
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase

/-!
# Right adjoints of maps of modules are linear

Over a symmetric monoidal infinity-category generated under colimits by dualisable objects a
colimit-preserving right adjoint of a map of presentable modules keeps coCartesian edges: the
restriction to left modules does by the invertibility of the mates, and every map of finite sets
with a marked point to the empty one factors through one in the image of that restriction
(Gaitsgory–Rozenblyum, Chapter 1, Lemma 9.3.6; Lurie, *Higher algebra*, Example 7.3.2.8).

## Main results

* `InfinityCat.IsCommutativeModule.isTensored_homotopyOver`: Segal's condition on homotopy
  categories, over the algebra.
* `InfinityCat.IsCommutativeModule.isCoCartesianEdge_rightAdjoint`: the linearity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.SegalAction

namespace InfinityCat

/-- The arrows that forget all points. -/
def IsForgetPoints ⦃d : MarkedFin.{u} Unit⦄ (t : d ⟶ MarkedFin.of 0) : Prop :=
  ∀ i, t i = MarkedPos.base

/-- The first vertex of the interval with one step lets the step act. -/
theorem map_cut_firstVertex (i) :
    MarkedFin.cut.{u}.map (HomotopyAction.vertexHom.{u} 1 0) i = MarkedPos.marked () := by
  change MarkedFin.cutPos _ _ = _
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · exact if_pos (Nat.zero_le _)

/-- The last vertex of the interval with one step forgets the step. -/
theorem isForgetPoints_map_cut_lastVertex :
    IsForgetPoints (MarkedFin.cut.{u}.map (HomotopyAction.vertexHom.{u} 1 (Fin.last 1))) := by
  intro i
  change MarkedFin.cutPos _ _ = _
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · exact if_neg (not_le.2 (Fin.castSucc_lt_last _))

/-- Every map to the empty set factors through one point that acts, by a map that keeps
forgetting all points. -/
theorem exists_factor_cut {d : MarkedFin.{u} Unit} (s : d ⟶ MarkedFin.of 0) :
    ∃ ψ : d ⟶ MarkedFin.cut.{u}.obj (HomotopyAction.ordinal 1),
      ψ ≫ MarkedFin.cut.map (HomotopyAction.vertexHom 1 0) = s ∧
        IsForgetPoints (ψ ≫ MarkedFin.cut.map (HomotopyAction.vertexHom 1 (Fin.last 1))) := by
  refine ⟨fun i => match s i with
    | .base => .base
    | .marked _ => .elem ⟨0, Nat.zero_lt_one⟩
    | .elem j => j.elim0, funext fun i => ?_, fun i => ?_⟩
  · rw [MarkedFin.comp_apply]
    rcases s i with _ | _ | j
    · rfl
    · exact map_cut_firstVertex _
    · exact j.elim0
  · refine (MarkedFin.comp_apply _ _ i).trans ?_
    rcases s i with _ | _ | j
    · rfl
    · exact isForgetPoints_map_cut_lastVertex _
    · exact j.elim0

namespace IsCommutativeModule

variable {V M A : SSet.{u}} {q : V ⟶ NFin.{u}} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {t : A ⟶ V} {p : A ⟶ NMarked.{u} Unit} {r : M ⟶ A}

/-- Segal's condition, read over a fibre product of the bases. -/
theorem exists_segal_over (h : IsCommutativeModule q sM rM)
    (sq : IsPullback t p q NMarked.collapse) (hrp : r ≫ p = sM) (hrt : r ≫ t = rM) (n : ℕ) :
    ∃ F : (fibre (r ≫ p) (NMarked.pt n) : SSet.{u}) ⟶ fibre (r ≫ p) (NMarked.pt 0),
      IsAssociatedFunctor (r ≫ p) (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence (lift (fibreMap r rfl (NMarked.pt n)) F) := by
  subst hrp hrt
  obtain ⟨F, hF, hFe⟩ := h.segal n
  refine ⟨F, hF, ?_⟩
  let e := fibreIsoOfIsPullback sq (NMarked.pt.{u} (ι := Unit) n)
  have he : fibreMapOver NMarked.collapse (r ≫ t) h.comp_eq (NMarked.pt.{u} (ι := Unit) n) ≫
      e.inv = fibreMap r rfl _ := by
    rw [Iso.comp_inv_eq, ← cancel_mono (fibre q _).ι]
    simp [e, fibreMapOver, fibreMap, fibreIsoOfIsPullback_hom_ι, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc]
  have hc := hFe.iso_comp_iso (Iso.refl _) (whiskerRightIso e.symm _)
  simpa [he] using hc

/-- **Segal's condition on homotopy categories**, over the fibre product of the bases. -/
theorem isTensored_homotopyOver (h : IsCommutativeModule q sM rM)
    (sq : IsPullback t p q NMarked.collapse) (hrp : r ≫ p = sM) (hrt : r ≫ t = rM) :
    IsTensored (indexFunctor (D := MarkedFin.{u} Unit) p) (SegalFibration.mapHo r)
      (nerveEquiv (NMarked.pt.{u} (ι := Unit) 0)) IsForgetPoints := by
  have hp := h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  have hr : IsCoCartesianFibration (r ≫ p) := by rw [hrp]; exact h.isCoCartesianFibration
  refine SegalFibration.isTensored (D := MarkedFin.{u} Unit) hr hp (fun e he => ?_)
    fun d t ht => ?_
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, hrt]
    exact h.isCoCartesianEdge_map e (hrp ▸ he)
  · obtain ⟨F, hF, hFe⟩ := h.exists_segal_over sq hrp hrt d.card
    obtain rfl : t = fun _ => MarkedPos.base := funext ht
    exact ⟨NMarked.pt d.card, NMarked.forgetEdge Unit d.card, fun _ => MarkedPos.base, F, rfl,
      rfl, hF, hFe⟩

end IsCommutativeModule

namespace IsPresentableCommutativeModule

variable {C : SymmetricMonoidalInfinityCategory.{u}} {M N : SSet.QCat.{u}}
  {sM : M.obj ⟶ NMarked.{u} Unit} {rM : M.obj ⟶ C.total}
  {sN : N.obj ⟶ NMarked.{u} Unit} {rN : N.obj ⟶ C.total}

/-- **Right adjoints of maps of modules are linear.**  Over a symmetric monoidal infinity-category
generated under colimits by dualisable objects, a colimit-preserving right adjoint relative to the
algebra of a map of presentable modules keeps coCartesian edges. -/
theorem isCoCartesianEdge_rightAdjoint
    (hgen : IsCompactlyGenerated.{w} (InfinityCat.underlying C.proj : SSet.{u}))
    (hdual : ∀ x : (InfinityCat.underlying C.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable C.proj x)
    (hM : IsPresentableCommutativeModule.{w} C.proj sM rM)
    (hN : IsPresentableCommutativeModule.{w} C.proj sN rN) {F : M ⟶ N} {G : N ⟶ M}
    {adj : InfinityCat.Adjunction F G}
    (hadj : adj.IsOver (Limits.pullback.lift rM sM hM.1.comp_eq)
      (Limits.pullback.lift rN sN hN.1.comp_eq))
    (hF : ∀ e, IsCoCartesianEdge sM e → IsCoCartesianEdge sN (F.hom.app _ e))
    (hGs : G.hom ≫ sM = sN)
    (hG : PreservesSmallColimits.{w} (fibreMap G.hom hGs (NMarked.pt 0))) :
    ∀ e, IsCoCartesianEdge sN e → IsCoCartesianEdge sM (G.hom.app _ e) := by
  obtain ⟨hM₁, hM₂⟩ := hM
  obtain ⟨hN₁, hN₂⟩ := hN
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  let p : Limits.pullback C.proj (NMarked.collapse.{u} (ι := Unit)) ⟶
      nerve (MarkedFin.{u} Unit) := Limits.pullback.snd _ _
  have sq : IsPullback (Limits.pullback.fst C.proj NMarked.collapse) p C.proj NMarked.collapse :=
    IsPullback.of_hasPullback _ _
  have hp : IsCoCartesianFibration p :=
    C.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  let rM₀ := Limits.pullback.lift rM sM hM₁.comp_eq
  let rN₀ := Limits.pullback.lift rN sN hN₁.comp_eq
  have hrM : rM₀ ≫ p = sM := Limits.pullback.lift_snd _ _ _
  have hrN : rN₀ ≫ p = sN := Limits.pullback.lift_snd _ _ _
  have hr : IsCoCartesianFibration (rM₀ ≫ p) := by rw [hrM]; exact hM₁.isCoCartesianFibration
  have hr' : IsCoCartesianFibration (rN₀ ≫ p) := by rw [hrN]; exact hN₁.isCoCartesianFibration
  have hFc : ∀ e, IsCoCartesianEdge (rM₀ ≫ p) e →
      IsCoCartesianEdge (rN₀ ≫ p) (F.hom.app _ e) := by
    rw [hrM, hrN]; exact hF
  have hmap' : ∀ e, IsCoCartesianEdge (rN₀ ≫ p) e → IsCoCartesianEdge p (rN₀.app _ e) := by
    intro e he
    refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, Limits.pullback.lift_fst]
    exact hN₁.isCoCartesianEdge_map e (hrN ▸ he)
  -- the restrictions to left modules
  let p' : associativeMonoidalTotal C.proj ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := associativeMonoidal C.proj
  let rM' := commutativeModuleRestrictionToMonoidal C.proj sM rM hM₁.comp_eq
  let rN' := commutativeModuleRestrictionToMonoidal C.proj sN rN hN₁.comp_eq
  have hMq := hM₁.isLeftTensored.isCoCartesianFibration.quasicategory_nDelta
  have hNq := hN₁.isLeftTensored.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨F', G', adj', hadj', hFt, hGt, -⟩ := hadj.exists_of_isPullback
    (C' := ⟨_, hMq⟩) (D' := ⟨_, hNq⟩) (isPullback_restriction C.proj sM rM hM₁.comp_eq)
    (isPullback_restriction C.proj sN rN hN₁.comp_eq)
  have sM' : IsPullback (Limits.pullback.fst sM NMarked.cut.{u}) (rM' ≫ associativeMonoidal C.proj)
      sM NMarked.cut := by
    rw [show rM' ≫ associativeMonoidal C.proj = Limits.pullback.snd _ _ from
      Limits.pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have sN' : IsPullback (Limits.pullback.fst sN NMarked.cut.{u}) (rN' ≫ associativeMonoidal C.proj)
      sN NMarked.cut := by
    rw [show rN' ≫ associativeMonoidal C.proj = Limits.pullback.snd _ _ from
      Limits.pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hF' : IsLinearFunctor (associativeMonoidal C.proj) rM' rN' F'.hom := by
    refine ⟨hadj'.1, fun e he => IsCoCartesianEdge.of_isPullback sN' ?_⟩
    rw [← NatTrans.comp_app_apply, hFt, NatTrans.comp_app_apply]
    exact hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hM₁.isCoCartesianFibration sM' e).2 he)
  -- the underlying adjunction preserves colimits
  let v := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌
  have := hM₁.isLeftTensored.isCoCartesianFibration.1
  have := hN₁.isLeftTensored.isCoCartesianFibration.1
  have hM₀ := quasicategory_fibre (rM' ≫ associativeMonoidal C.proj) v
  have hN₀ := quasicategory_fibre (rN' ≫ associativeMonoidal C.proj) v
  obtain ⟨hF₁, hG₁, hη, hε, hσ, hτ⟩ := hadj'.comp_base (associativeMonoidal C.proj)
  obtain ⟨a⟩ := nonempty_adjunction_fibreMap hF₁ hG₁ adj' hη hε hσ hτ v
  obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sM' (s := v) (v := NMarked.pt 0)
    (ComposableArrows.ext₀ rfl)
  obtain ⟨eN, heN⟩ := exists_fibre_iso_of_isPullback sN' (s := v) (v := NMarked.pt 0)
    (ComposableArrows.ext₀ rfl)
  have hG' : PreservesSmallColimits.{w} (fibreMap G'.hom hG₁ v) := by
    have := hM₁.isCoCartesianFibration.1
    have := hN₁.isCoCartesianFibration.1
    have := quasicategory_fibre sM (NMarked.pt.{u} (ι := Unit) 0)
    have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
    have e : fibreMap G'.hom hG₁ v = (eN.hom ≫ fibreMap G.hom hGs (NMarked.pt 0)) ≫ eM.inv := by
      rw [Iso.eq_comp_inv, ← cancel_mono (fibre sM _).ι]
      calc (fibreMap G'.hom hG₁ v ≫ eM.hom) ≫ (fibre sM _).ι
          = (fibre (rN' ≫ associativeMonoidal C.proj) v).ι ≫ G'.hom ≫ Limits.pullback.fst _ _ := by
            rw [Category.assoc, heM, fibreMap, Subcomplex.lift_ι_assoc]
            exact Category.assoc _ _ _
        _ = eN.hom ≫ (fibre sN _).ι ≫ G.hom := by
            rw [hGt, reassoc_of% heN]
        _ = _ := by
            rw [Category.assoc, fibreMap, Subcomplex.lift_ι]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso eN.hom).preservesSmallColimits hG)
      (isEquivalence_of_isIso eM.inv).preservesSmallColimits
  -- the restriction of the right adjoint is linear
  have hlin : ∀ e, IsCoCartesianEdge (rN' ≫ p') e →
      IsCoCartesianEdge (rM' ≫ p') (G'.hom.app _ e) :=
    SegalFibration.isCoCartesianEdge_map_of_mates (D := (DeltaN.{u} 1)ᵒᵖ) (p := p') hadj'
      hM₁.isLeftTensored.isCoCartesianFibration
      hM₁.isLeftTensored.isDeltaMonoidal.isCoCartesianFibration
      hN₁.isLeftTensored.isCoCartesianFibration hN₁.isLeftTensored.isCoCartesianEdge_map hF'.2
      (o := v) HomotopyAction.exists_isLastVertex hM₁.isLeftTensored.isTensored_homotopy
      hN₁.isLeftTensored.isTensored_homotopy fun {d} s => by
        obtain ⟨ψ, hψ, hs⟩ := HomotopyAction.exists_factor s
        refine ⟨HomotopyAction.ordinal 1, ψ, HomotopyAction.vertexHom 1 0,
          HomotopyAction.vertexHom 1 (Fin.last 1), HomotopyAction.isLastVertex_vertexHom 1, hψ,
          hs, fun W hW Gh adjh m => ?_⟩
        obtain ⟨x, rfl⟩ := exists_eq_objectWord W hW
        exact hF'.isIso_rightMate hgen hdual hM₂ hN₂ a hG' x adjh m
  intro e he
  rw [← hrM]
  refine SegalFibration.isCoCartesianEdge_map_of_factor (D := MarkedFin.{u} Unit) hadj hr hp hr'
    hmap' hFc (o := NMarked.pt 0) (T := IsForgetPoints) (fun d => ⟨fun _ => .base, fun _ => rfl⟩)
    (hM₁.isTensored_homotopyOver sq hrM (Limits.pullback.lift_fst _ _ _))
    (hN₁.isTensored_homotopyOver sq hrN (Limits.pullback.lift_fst _ _ _))
    (fun {d} s => ?_) e (hrN.symm ▸ he)
  obtain ⟨ψ, hψ, hψt⟩ := exists_factor_cut s
  refine ⟨_, ψ, _, _, isForgetPoints_map_cut_lastVertex, hψt, hψ, fun c hc hcb => ?_⟩
  rw [hrM]
  rw [hrN] at hc hcb
  obtain ⟨c', hc₁, hc₂⟩ := exists_app_of_isPullback sN' c
    (ComposableArrows.mk₁ (HomotopyAction.vertexHom.{u} 1 0))
    (hcb.trans (nerveMap_app_mk₁ MarkedFin.cut _).symm)
  have h := hlin c' (IsCoCartesianEdge.of_isPullback sN' (hc₁.symm ▸ hc))
  have := (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    hM₁.isCoCartesianFibration sM' _).2 h
  rwa [← NatTrans.comp_app_apply, hGt, NatTrans.comp_app_apply, hc₁] at this

end IsPresentableCommutativeModule

end InfinityCat
