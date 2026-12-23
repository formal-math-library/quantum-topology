import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Edges
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.FurtherNotions.SelfModule.Segal

/-!
# Restriction of modules along symmetric monoidal functors

A module over a symmetric monoidal infinity-category pulls back along a symmetric monoidal functor
to a module over its source: the families of the source act through their images.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.5.1.

## Main results

* `FurtherNotions.isCommutativeModule_restrictAlong`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f : W ⟶ V}

/-- The fibre of a symmetric monoidal infinity-category over the set without points is
contractible. -/
theorem isEquivalence_fibre_zero (hq : IsSymmetricMonoidal q) :
    IsEquivalence (toUnit (fibre q (NFin.pt 0) : SSet.{u})) := by
  obtain ⟨F, -, hF⟩ := hq.segal 0
  let e : (∏ᶜ fun _ : Fin 0 => (fibre q (NFin.pt 1) : SSet.{u})) ≅ 𝟙_ SSet.{u} :=
    (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim0)
      fun _ _ => Pi.hom_ext _ _ fun i => i.elim0).uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit
  exact (congrArg IsEquivalence (toUnit_unique _ _)).mp (hF.iso_comp_iso (Iso.refl _) e)

/-- The fibres of a pullback square over a base form a pullback square. -/
theorem isPullback_fibreMap {P X Y Z S : SSet.{u}} {t : P ⟶ X} {w : P ⟶ Y} {a : X ⟶ Z}
    {b : Y ⟶ Z} (sq : IsPullback t w a b) {qP : P ⟶ S} {qX : X ⟶ S} {qY : Y ⟶ S} {qZ : Z ⟶ S}
    (ht : t ≫ qX = qP) (hw : w ≫ qY = qP) (ha : a ≫ qZ = qX) (hb : b ≫ qZ = qY) (s : S _⦋0⦌) :
    IsPullback (fibreMap t ht s) (fibreMap w hw s) (fibreMap a ha s) (fibreMap b hb s) := by
  have h := (isPullback_fibreMap_ι w hw s).paste_horiz sq
  have e₁ : (fibre qP s).ι ≫ t = fibreMap t ht s ≫ (fibre qX s).ι := (Subcomplex.lift_ι _ _).symm
  have e₂ : (fibre qY s).ι ≫ b = fibreMap b hb s ≫ (fibre qZ s).ι := (Subcomplex.lift_ι _ _).symm
  rw [e₁, e₂] at h
  refine h.of_right ((cancel_mono (fibre qZ s).ι).1 ?_) (isPullback_fibreMap_ι a ha s)
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.w]

/-- A product of an infinity-category with an equivalence is an equivalence. -/
theorem isEquivalence_id_tensorHom {X Y N : SSet.{u}} {F : X ⟶ Y} (h : IsEquivalence F)
    [Quasicategory N] : IsEquivalence (𝟙 N ⊗ₘ F) := by
  have := (h.whiskerRight N).iso_comp_iso (β_ N X) (β_ Y N)
  refine (congrArg IsEquivalence ?_).mp this
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The pullback to the marked sets of a functor over pointed finite sets. -/
noncomputable abbrev mapOverMarked (hf : f ≫ q = qW) :
    algebraOverMarked qW Unit ⟶ algebraOverMarked q Unit :=
  pullback.map qW NMarked.collapse q NMarked.collapse f (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hf.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (h : IsCommutativeModule q s r) (hf : f ≫ q = qW)

include h hf in
/-- The two projections of the restricted module to the pointed finite sets agree. -/
theorem restrictAlong_comp_eq :
    pullback.snd r f ≫ qW = (pullback.fst r f ≫ s) ≫ NMarked.collapse := by
  rw [← hf, ← Category.assoc, ← pullback.condition, Category.assoc, h.comp_eq, Category.assoc]

include h hf in
/-- The restricted module is the base change of the module over the pulled back algebras. -/
theorem isPullback_restrictAlong :
    IsPullback (pullback.fst r f)
      (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) (restrictAlong_comp_eq h hf) :
        pullback r f ⟶ algebraOverMarked qW Unit)
      h.toAlgebraOver (mapOverMarked hf) := by
  refine IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact pullback.condition
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · refine pullback.hom_ext h₁ ?_
    simpa only [Category.assoc, pullback.lift_fst] using h₂ =≫ pullback.fst _ _
  · have w₁ := w =≫ pullback.fst _ _
    have w₂ := w =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at w₁ w₂
    refine ⟨pullback.lift a (b ≫ pullback.fst _ _) (by rw [Category.assoc]; exact w₁),
      pullback.lift_fst _ _ _, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, w₂]

variable {hf} in
include h in
/-- An edge of the marked sets lifts to an edge of the restricted module with coCartesian
components. -/
theorem exists_edge_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hfc : ∀ e, IsCoCartesianEdge qW e → IsCoCartesianEdge q (f.app _ e))
    (x : (pullback r f) _⦋0⦌) (e : (NMarked.{u} Unit) _⦋1⦌)
    (hx : (NMarked.{u} Unit).δ 1 e = (pullback.fst r f ≫ s).app _ x) (hf' : f ≫ q = qW) :
    ∃ e', (pullback r f).δ 1 e' = x ∧ (pullback.fst r f ≫ s).app _ e' = e ∧
      IsCoCartesianEdge (pullback.fst r f ≫ s) e' ∧
      IsCoCartesianEdge qW ((pullback.snd r f).app _ e') ∧
      IsCoCartesianEdge s ((pullback.fst r f).app _ e') := by
  have hsrc : qW.app _ ((pullback.snd r f).app _ x) =
      (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}).app _ ((pullback.fst r f ≫ s).app _ x) :=
    congrArg (fun φ => φ.app _ x) (restrictAlong_comp_eq h hf')
  obtain ⟨eW, hW₁, hW₂, hWc⟩ := hW.isCoCartesianFibration.2 ((pullback.snd r f).app _ x)
    (NMarked.collapse.app _ e) (by rw [← δ_naturality_apply, hx, hsrc])
  obtain ⟨wW, hwW₁, hwW₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) eW e hW₂
  have sq := isPullback_restrictAlong h hf'
  have hg : ∀ {Δ} (z : (algebraOverMarked qW Unit).obj Δ),
      (pullback.fst q NMarked.collapse).app Δ ((mapOverMarked hf').app Δ z) =
        f.app Δ ((pullback.fst qW NMarked.collapse).app Δ z) := fun {Δ} z =>
    congrArg (fun φ => φ.app Δ z) (pullback.lift_fst _ _ _ :
      mapOverMarked hf' ≫ pullback.fst q NMarked.collapse = pullback.fst _ _ ≫ f)
  have hy : (algebraOverMarked qW Unit).δ 1 wW =
      (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) (restrictAlong_comp_eq h hf') :
        pullback r f ⟶ algebraOverMarked qW Unit).app _ x := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [δ_naturality_apply, hwW₁, hW₁, ← NatTrans.comp_app_apply, pullback.lift_fst]
    · rw [δ_naturality_apply, hwW₂, hx, ← NatTrans.comp_app_apply, pullback.lift_snd]
  obtain ⟨eM, hM₁, hM₂, hM₃, hM₄⟩ := h.exists_edge_lift ((pullback.fst r f).app _ x)
    ((mapOverMarked hf').app _ wW)
    (by rw [← δ_naturality_apply, hy]; exact (congrArg (fun φ => φ.app _ x) sq.w).symm)
    (by rw [hg, hwW₁]; exact hfc _ hWc)
  obtain ⟨e', he'₁, he'₂⟩ := exists_app_of_isPullback sq eM wW hM₂
  refine ⟨e', app_ext_of_isPullback sq (by rw [δ_naturality_apply, he'₁, hM₁])
    (by rw [δ_naturality_apply, he'₂, hy]), ?_, ?_, ?_, he'₁.symm ▸ hM₄⟩
  · have := congrArg (fun z => (pullback.snd qW
      (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})).app _ z) he'₂
    rw [hwW₂, ← NatTrans.comp_app_apply, pullback.lift_snd] at this
    exact this
  · have hc := (IsCoCartesianEdge.of_isPullback sq (e := e') (he'₁.symm ▸ hM₃)).comp_of_app
      (q := pullback.snd qW NMarked.collapse) (he'₂.symm ▸ IsCoCartesianEdge.of_isPullback
        (IsPullback.of_hasPullback _ _) (hwW₁.symm ▸ hWc))
    rwa [pullback.lift_snd] at hc
  · have := congrArg (fun z => (pullback.fst qW
      (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})).app _ z) he'₂
    rw [hwW₁, ← NatTrans.comp_app_apply, pullback.lift_fst] at this
    exact this.symm ▸ hWc

include h in
/-- The map of the restricted module to the marked sets is an inner fibration. -/
theorem innerFibration_restrictAlong (hW : IsSymmetricMonoidal qW) (hf : f ≫ q = qW) :
    InnerFibration (pullback.fst r f ≫ s) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have : Quasicategory (algebraOverMarked qW Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have := (h.isIsofibration.of_isPullback (isPullback_restrictAlong h hf)).2.2.1
  have hs' : (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s)
      (restrictAlong_comp_eq h hf) : pullback r f ⟶ algebraOverMarked qW Unit) ≫
        pullback.snd _ _ = pullback.fst r f ≫ s := pullback.lift_snd _ _ _
  exact hs' ▸ ⟨MorphismProperty.comp_mem _ _ _ InnerFibration.mem InnerFibration.mem⟩

include h in
/-- The map of the restricted module to the marked sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) : IsCoCartesianFibration (pullback.fst r f ≫ s) :=
  ⟨innerFibration_restrictAlong h hW hF.1, fun x e hx => by
    obtain ⟨e', h₁, h₂, h₃, -, -⟩ := exists_edge_restrictAlong h hW hF.2 x e hx hF.1
    exact ⟨e', h₁, h₂, h₃⟩⟩

include h in
/-- The components of a coCartesian edge of the restricted module are coCartesian. -/
theorem isCoCartesianEdge_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) {e : (pullback r f) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst r f ≫ s) e) :
    IsCoCartesianEdge s ((pullback.fst r f).app _ e) ∧
      IsCoCartesianEdge qW ((pullback.snd r f).app _ e) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hi := innerFibration_restrictAlong h hW hF.1
  constructor
  · refine FurtherTheory.ExteriorProduct.isCoCartesianEdge_app_of_exists_lift
      h.isCoCartesianFibration.1 hi _ (fun x e hx => ?_) he
    obtain ⟨e', h₁, h₂, h₃, -, h₅⟩ := exists_edge_restrictAlong h hW hF.2 x e hx hF.1
    exact ⟨e', h₁, h₂, h₃, h₅⟩
  · refine FurtherTheory.ExteriorProduct.isCoCartesianEdge_app_of_exists_lift
      hW.isCoCartesianFibration.1 hi _ (fun x e hx => ?_) he
    obtain ⟨e', h₁, h₂, h₃, h₄, -⟩ := exists_edge_restrictAlong h hW hF.2 x e hx hF.1
    exact ⟨e', h₁, h₂, h₃, h₄⟩

include h in
/-- The maps of marked sets act on the restricted module as on the module. -/
theorem areNaturallyEquivalent_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) {x y : (NMarked.{u} Unit) _⦋0⦌} {e : Edge x y}
    {F' : (fibre (pullback.fst r f ≫ s) x : SSet.{u}) ⟶ fibre (pullback.fst r f ≫ s) y}
    (hF' : IsAssociatedFunctor (pullback.fst r f ≫ s) e F')
    {F : (fibre s x : SSet.{u}) ⟶ fibre s y} (hFs : IsAssociatedFunctor s e F) :
    AreNaturallyEquivalent (F' ≫ fibreMap (pullback.fst r f) (q := s) rfl y)
      (fibreMap (pullback.fst r f) (q := s) rfl x ≫ F) :=
  hF'.areNaturallyEquivalent_comp_fibreMap h.isCoCartesianFibration _ rfl
    (fun _ he => (isCoCartesianEdge_restrictAlong h hW hF he).1) hFs

include h in
/-- Over `m` points the restricted module is, by its projection to the algebra and the functor
that forgets all points of the module, the product of the families and the underlying
infinity-category. -/
theorem isEquivalence_lift_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) (m : ℕ)
    (F : (fibre s (NMarked.pt m) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
    (hFm : IsAssociatedFunctor s (NMarked.forgetEdge Unit m) F) :
    IsEquivalence (lift
      (fibreMapOver NMarked.collapse (pullback.snd r f) (restrictAlong_comp_eq h hF.1)
        (NMarked.pt m))
      (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt m) ≫ F)) := by
  obtain ⟨hf, hfc⟩ := hF
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have hWm := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have sq := isPullback_restrictAlong h hf
  have hs' : (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s)
      (restrictAlong_comp_eq h hf) : pullback r f ⟶ algebraOverMarked qW Unit) ≫
        pullback.snd _ _ = pullback.fst r f ≫ s := pullback.lift_snd _ _ _
  have : Quasicategory (fibre (pullback.snd qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
      (NMarked.pt m) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F₁, hF₁, hE⟩ := h.segal m
  have := hE.2.1
  have hE' : IsEquivalence
      (lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt m)) F) :=
    hE.of_areNaturallyEquivalent ((AreNaturallyEquivalent.lift
      (IsAssociatedFunctor.areNaturallyEquivalent h.isCoCartesianFibration rfl hF₁ hFm) _))
  obtain ⟨iB, hiB⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (s := NMarked.pt m) rfl
  obtain ⟨iW, hiW⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (s := NMarked.pt m) rfl
  have hE'' : IsEquivalence
      (lift (fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt m)) F) := by
    have := hE'.iso_comp_iso (Iso.refl _)
      ((tensorRight (fibre s (NMarked.pt 0) : SSet.{u})).mapIso iB.symm)
    refine (congrArg IsEquivalence ?_).mp this
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono iB.hom).1 ?_
      refine (cancel_mono (fibre q _).ι).1 ?_
      simp [fibreMapOver, fibreMap, hiB]
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    · simp
  have hiso' : InfinityCat.IsIsofibration
      (fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt m)) := by
    have := (h.isCoCartesianFibration_algebraOver Unit).1
    have := quasicategory_fibre
      (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) (NMarked.pt m)
    exact h.isIsofibration.of_isPullback (isPullback_fibreMap_ι _ h.toAlgebraOver_snd _)
  have sq' := isPullback_fibreMap sq (qP := pullback.fst r f ≫ s) rfl hs' h.toAlgebraOver_snd
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) (NMarked.pt m)
  have hP := hE''.of_isPullback_lift hiso' sq'
  have := hP.iso_comp_iso (Iso.refl _)
    ((tensorRight (fibre s (NMarked.pt 0) : SSet.{u})).mapIso iW)
  refine (congrArg IsEquivalence ?_).mp this
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (cancel_mono (fibre qW _).ι).1 ?_
    simp [fibreMapOver, fibreMap, hiW]
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  · simp

include h in
/-- The underlying infinity-category of a restricted module is that of the module. -/
theorem isEquivalence_fibreMap_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) :
    IsEquivalence
      (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt.{u} (ι := Unit) 0)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have hid : IsAssociatedFunctor s (NMarked.forgetEdge.{u} Unit 0)
      (𝟙 (fibre s (NMarked.pt 0) : SSet.{u})) := by
    have e : (Edge.id (NMarked.pt.{u} (ι := Unit) 0)).edge =
        (NMarked.forgetEdge.{u} Unit 0).edge :=
      ComposableArrows.ext₁ rfl rfl (funext fun i => i.elim0)
    obtain ⟨g₁, hg₁', hg₁₀, hg₁₁⟩ := isAssociatedFunctor_id h.isCoCartesianFibration _
    exact ⟨g₁, e ▸ hg₁', hg₁₀, hg₁₁⟩
  have hz : IsEquivalence (snd (fibre qW ((NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}).app _
      (NMarked.pt 0)) : SSet.{u}) (fibre s (NMarked.pt 0) : SSet.{u})) := by
    have := (isEquivalence_fibre_zero hW).2.1
    have := quasicategory_tensorObj (𝟙_ SSet.{u})
      (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
    have := (isEquivalence_fibre_zero hW).whiskerRight (fibre s (NMarked.pt 0) : SSet.{u})
    exact (congrArg IsEquivalence (whiskerRight_snd _ _)).mp
      (this.comp (isEquivalence_of_isIso (λ_ _).hom))
  have := (isEquivalence_lift_restrictAlong h hW hF 0 _ hid).comp hz
  simpa using this

include h in
/-- **Restriction along a symmetric monoidal functor.**  A module pulls back to a module over the
source of the functor. -/
theorem isCommutativeModule_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) :
    IsCommutativeModule qW (pullback.fst r f ≫ s) (pullback.snd r f) := by
  have hc := isCoCartesianFibration_restrictAlong h hW hF
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have : Quasicategory (algebraOverMarked qW Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  refine ⟨hW, restrictAlong_comp_eq h hF.1, h.isIsofibration.of_isPullback
    (isPullback_restrictAlong h hF.1), hc,
    fun e he => (isCoCartesianEdge_restrictAlong h hW hF he).2, fun n => ?_⟩
  have := hc.1
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have := fun m => quasicategory_fibre (pullback.fst r f ≫ s) (NMarked.pt.{u} (ι := Unit) m)
  have h₀ := isEquivalence_fibreMap_restrictAlong h hW hF
  obtain ⟨F', hF'⟩ := hc.exists_isAssociatedFunctor (NMarked.forgetEdge Unit n)
  refine ⟨F', hF', ?_⟩
  obtain ⟨F, hFn, -⟩ := h.segal n
  let P := fibreMapOver NMarked.collapse (pullback.snd r f) (restrictAlong_comp_eq h hF.1)
    (NMarked.pt n)
  have hlast := (isEquivalence_lift_restrictAlong h hW hF n F hFn).of_areNaturallyEquivalent
    ((areNaturallyEquivalent_restrictAlong h hW hF hF' hFn).symm.lift P)
  refine IsEquivalence.of_comp_right (F' := 𝟙 _ ⊗ₘ fibreMap (pullback.fst r f) (q := s) rfl
    (NMarked.pt.{u} (ι := Unit) 0)) (isEquivalence_id_tensorHom h₀) ?_
  rw [lift_map, Category.comp_id]
  exact hlast

end FurtherNotions
