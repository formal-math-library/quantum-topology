import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# The point as a module over the trivial symmetric monoidal infinity-category

The identity of the sets with a marked point, with the forgetful map to pointed finite sets, is
a module in presentable infinity-categories over the identity of pointed finite sets: all its
fibres are points.

## Main results

* `InfinityCat.PointModule.isPresentable`.
* `InfinityCat.PointModule.isHomInitial_fibre`: the point of a fibre is initial.
* `InfinityCat.IsPresentableCommutativeModule.exists_isHomInitial`: the fibre over the empty set
  of a module in presentable infinity-categories has small colimits and an initial object.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The fibre over the empty set of a module in presentable infinity-categories has small
colimits and an initial object. -/
theorem IsPresentableCommutativeModule.exists_isHomInitial {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsPresentableCommutativeModule.{w} q s r) :
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
        HasColimitsOfShape K (fibre s (NMarked.pt 0) : SSet.{u})) ∧
      ∃ y, IsHomInitial (fibre s (NMarked.pt 0) : SSet.{u}) y := by
  obtain ⟨h, -, ⟨hQ, hP⟩, -⟩ := h
  have sq : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    (v := NMarked.pt.{u} (ι := Unit) 0) (ComposableArrows.ext₀ rfl)
  refine ⟨fun K hK => (hP.hasColimitsOfShape hK).of_iso e, ?_⟩
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have hE : Limits.IsInitial E := SSet.Subcomplex.isInitialBot
  obtain ⟨c, hc⟩ := hP.1 E (fun n => by
    have : IsEmpty (E.obj n) := ⟨fun x => x.2⟩
    infer_instance) (hE.to _)
  exact ⟨_, (isHomInitial_iff_of_iso e _).2
    ((isColimitCocone_iff_isHomInitial_of_isInitial hE _ c).1 hc)⟩

namespace PointModule

variable {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] (s : S _⦋0⦌)

/-- A fibre of an isomorphism is the nerve of the one-element order. -/
noncomputable def fibreIso : nerve PUnit.{u + 1} ≅ (fibre π s : SSet.{u}) where
  hom := SSet.const ⟨(inv π).app _ s, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv π s)⟩
  inv := SSet.const (nerveEquiv.symm PUnit.unit)
  hom_inv_id := nerve_hom_ext_of_isThin fun _ => nerveEquiv.injective (Subsingleton.elim _ _)
  inv_hom_id := fibre_iso_hom_ext π s _ _ _

/-- The point of a fibre of an isomorphism is initial. -/
theorem isHomInitial_fibre (v : (fibre π s : SSet.{u}) _⦋0⦌) :
    IsHomInitial (fibre π s : SSet.{u}) v := by
  obtain ⟨x, rfl⟩ : ∃ x, (fibreIso π s).hom.app _ x = v :=
    ⟨_, (fibreIso π s).inv_hom_id_app_apply (op ⦋0⦌) v⟩
  refine (isHomInitial_iff_of_iso _ _).2 ?_
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isHomInitial_nerve_iff_isInitial y).2
    ⟨IsInitial.ofUniqueHom (fun _ => homOfLE le_rfl) fun _ _ => Subsingleton.elim _ _⟩

/-- A map out of a fibre of an isomorphism is constant. -/
theorem eq_const {Y : SSet.{u}} (f : (fibre π s : SSet.{u}) ⟶ Y)
    (v : (fibre π s : SSet.{u}) _⦋0⦌) : f = SSet.const (f.app _ v) := by
  rw [← SSet.const_comp, ← fibre_iso_hom_ext π s _ (𝟙 _) (SSet.const v), Category.id_comp]

/-- A fibre of an isomorphism is presentable. -/
theorem isPresentable_fibre : IsPresentable.{w} (fibre π s : SSet.{u}) := by
  obtain ⟨hc, hl, κ, S', hκ, hS, hcomp, hgen⟩ :=
    isPresentable_nerve_of_forall_exists_le.{w} (P := PUnit.{u + 1})
      (fun _ => ⟨PUnit.unit, fun _ _ => le_rfl, fun _ _ => le_rfl⟩)
      (fun _ _ _ hS _ _ => hS.imp fun _ h => ⟨h, le_rfl⟩)
  obtain ⟨T, hT, hcomp', hgen'⟩ := exists_generators_of_iso (fibreIso π s) ⟨S', hS, hcomp, hgen⟩
  exact ⟨exists_isColimitCocone_of_iso (fibreIso π s) hc,
    exists_small_isWeakEquivalence_homSpace_of_iso (fibreIso π s) hl, κ, T, hκ, hT, hcomp', hgen'⟩

/-- The point is a module in presentable infinity-categories over the trivial symmetric monoidal
infinity-category. -/
theorem isPresentable :
    IsPresentableCommutativeModule.{w} (𝟙 NFin.{u}) (𝟙 (NMarked.{u} Unit)) NMarked.collapse := by
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  have hfib : ∀ {Y T : SSet.{u}} (p : Y ⟶ T) [IsIso p] (t : T _⦋0⦌),
      Quasicategory (fibre p t : SSet.{u}) := fun p _ t => by
    obtain ⟨-, h⟩ := isPresentable_fibre.{w} p t
    exact quasicategory_fibre p t
  have h : IsCommutativeModule (𝟙 NFin.{u}) (𝟙 (NMarked.{u} Unit)) NMarked.collapse := by
    refine ⟨inferInstance, by simp, ?_, ?_, fun e _ => isCoCartesianEdge_id _, fun n => ?_⟩
    · let P : NMarked.{u} Unit ⟶ pullback (𝟙 NFin.{u}) NMarked.collapse :=
        pullback.lift NMarked.collapse (𝟙 _) (by simp)
      have : IsIso P := ⟨pullback.snd _ _, pullback.lift_snd _ _ _, pullback.hom_ext
          (by rw [Category.assoc, pullback.lift_fst, ← pullback.condition, Category.comp_id,
            Category.id_comp])
          (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])⟩
      have : Quasicategory (pullback (𝟙 NFin.{u}) NMarked.collapse) :=
        quasicategory_of_iso (asIso P)
      exact (SSet.isIsofibration_iff_infinityCat P).1 (SSet.isIsofibration_of_isIso P)
    · exact ⟨inferInstance, fun _ f hf => ⟨f, hf, rfl, isCoCartesianEdge_id f⟩⟩
    · refine ⟨SSet.const ⟨NMarked.pt 0, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, ?_, ?_⟩
      · refine ⟨snd _ _ ≫ yonedaEquiv.symm (NMarked.forgetEdge Unit n).edge,
          ⟨Category.comp_id _, fun k => isCoCartesianEdge_id _⟩, ?_, ?_⟩
        · rw [ι₀_snd_yonedaEquiv_symm, (NMarked.forgetEdge Unit n).src_eq]
          exact (fibre_ι_comp (𝟙 (NMarked.{u} Unit)) _).symm.trans (Category.comp_id _)
        · rw [ι₁_snd_yonedaEquiv_symm, (NMarked.forgetEdge Unit n).tgt_eq]
          exact (SSet.const_comp (⟨NMarked.pt 0, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ :
            (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
            (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0)).ι).symm
      · let F := lift (fibreMapOver NMarked.collapse NMarked.collapse
          (show NMarked.collapse.{u} ≫ 𝟙 _ = 𝟙 (NMarked.{u} Unit) ≫ NMarked.collapse by simp)
          (NMarked.pt n)) (SSet.const (X := (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt n) : SSet.{u}))
            (Y := (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0) : SSet.{u})) (⟨NMarked.pt 0, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ :
              (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0) : SSet.{u}) _⦋0⦌))
        have : IsIso F := ⟨SSet.const ⟨NMarked.pt n, (vertex_mem_fibre_iff _ _ _).2 rfl⟩,
          fibre_iso_hom_ext _ _ _ _ _,
          CartesianMonoidalCategory.hom_ext _ _ (fibre_iso_hom_ext _ _ _ _ _)
            (fibre_iso_hom_ext _ _ _ _ _)⟩
        have : Quasicategory (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt n) : SSet.{u}) := hfib _ _
        exact isEquivalence_of_isIso F
  have hL := h.isLeftTensored
  let r := commutativeModuleRestrictionToMonoidal _ _ _ h.comp_eq
  have : IsIso (r ≫ associativeMonoidal (𝟙 NFin.{u})) := by
    rw [show r ≫ associativeMonoidal (𝟙 NFin.{u}) = pullback.snd _ _ from pullback.lift_snd _ _ _]
    infer_instance
  refine ⟨h, hL, ⟨hfib _ _, isPresentable_fibre _ _⟩, fun T _ => ⟨fun y => ?_, fun x => ?_⟩⟩ <;>
  · have := hfib (r ≫ associativeMonoidal (𝟙 NFin.{u}))
      (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    let z : (fibre (r ≫ associativeMonoidal (𝟙 NFin.{u})) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :
      SSet.{u}) _⦋0⦌ := (fibreIso _ _).hom.app _ (nerveEquiv.symm PUnit.unit)
    intro K hK p c hc
    exact (congrArg (MapsToColimit · c) (fibre_iso_hom_ext
      (r ≫ associativeMonoidal (𝟙 NFin.{u})) _ _ _ (SSet.const z))).mpr
      (preservesSmallColimits_const_of_isHomInitial (isHomInitial_fibre _ _ z) K hK p c hc)

end PointModule

end InfinityCat
