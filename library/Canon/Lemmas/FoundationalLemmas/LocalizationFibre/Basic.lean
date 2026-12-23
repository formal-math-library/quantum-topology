import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# The fibre over `⟨1⟩` of a symmetric monoidal localization

Let `F : D ⥤ Fin∗` be a category over the finite pointed sets with coCartesian lifts, such as the
category of operators of a symmetric monoidal category, and let the morphisms in `W^⊗` be stable
under coCartesian transport. Then every `C[W⁻¹]^⊗` of the nerve of `D` is a coCartesian fibration
over `N(Fin∗)`, and its fibre over `⟨1⟩` is the localization `C[W⁻¹]` of the underlying category
(Hinich, *Dwyer–Kan localization revisited*, 2.1.4; Nikolaus–Scholze, Proposition A.5).

## Main results

* `FoundationalLemmas.LocalizationFibre.isLocalizationAt_underlyingMap`: the map on fibres over
  `⟨1⟩` is the localization at `W`.
* `FoundationalLemmas.LocalizationFibre.isCocartesianEdge_loc`: the map to it keeps coCartesian
  edges.
* `FoundationalLemmas.LocalizationFibre.isCocartesianFibration_proj`: `C[W⁻¹]^⊗ ⟶ N(Fin∗)` is a
  coCartesian fibration.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.RelativeLocalization

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

universe u

/-- On a small opfibration, the restriction of a localization to a fibre is a localization. -/
theorem isLocalizationAt_fibreLift_small {D I : Type u} [SmallCategory D] [SmallCategory I]
    {p : D ⥤ I} {W : MorphismProperty D} {E : SSet.{u}} [Quasicategory E] {L : nerve D ⟶ E}
    {q : E ⟶ nerve I} (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (InfinityCat.nerveEdges W) L) :
    InfinityCat.IsCoCartesianFibration q ∧ (∀ i : I,
      IsLocalizationAt (InfinityCat.nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
        (fibreLift hLq i)) ∧
      ∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
        InfinityCat.IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, hcc, hfib⟩ :=
    exists_localization_over_fibres hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hq := isCoCartesianFibration_of_isLocalizationAt.{u, u} hq₀ hL₀ hL hL₀q hLq
    fun d j α => by
      obtain ⟨d', φ, hφ⟩ := hp d α.hom
      have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso p α.hom φ
      exact ⟨d', asIso φ, hφ.toIsHomLift⟩
  obtain ⟨T, hT, hTq, hover⟩ := InfinityCat.exists_equivalence_over_of_isLocalizationAt hq hL₀ hL
    (hL₀q.trans hLq.symm)
  refine ⟨hq, fun i => ?_, fun {a b} φ hφ => ?_⟩
  · have := hq₀.1
    have := hq.1
    obtain ⟨l₀, hl₀, hloc⟩ := hfib i
    have hT₀ : (L₀ ≫ T) ≫ q = nerveMap p := by rw [Category.assoc, hTq, hL₀q]
    have e : l₀ ≫ InfinityCat.fibreMap T hTq (nerveEquiv.symm i) =
        nerveFiberLift p i ≫ InfinityCat.fibreMap (L₀ ≫ T) hT₀ (nerveEquiv.symm i) := by
      apply (cancel_mono (InfinityCat.fibre q (nerveEquiv.symm i)).ι).1
      exact (Category.assoc _ _ _).trans
        ((congrArg (l₀ ≫ ·) (InfinityCat.Straightening.fibreMap_ι T hTq _)).trans
          (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) hl₀).trans
            (Category.assoc _ _ _))).trans
            (((Category.assoc _ _ _).trans
              ((congrArg (nerveFiberLift p i ≫ ·)
                (InfinityCat.Straightening.fibreMap_ι (L₀ ≫ T) hT₀ _)).trans
                (nerveFiberLift_ι_assoc _ _))).symm)))
    have := InfinityCat.quasicategory_fibre q (nerveEquiv.symm i)
    exact CobordismGeneral.Localisation.isLocalizationAt_of_natEquiv inferInstance inferInstance
      (InfinityCat.isLocalizationAt_comp_of_isEquivalence hloc
        ((hT.isEquivalenceOver hq₀ hq hTq).isEquivalence_fibreMap _))
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
        (e ▸ (hover.fibreMap (hF := hT₀) (hG := hLq) (nerveEquiv.symm i)).comp_left
          (nerveFiberLift p i)))
  · obtain ⟨H, h₀, h₁, -, hH⟩ := hover.exists_invertibleTransformation
    rw [← h₁]
    refine InfinityCat.isCoCartesianEdge_app_end hq.1 H _ ?_
      (InfinityCat.isCoCartesianEdge_component_of_isInvertibleTransformation hq hH)
    rw [h₀]
    refine InfinityCat.IsEquivalence.isCoCartesianEdge_app.{u, u} hT (fun x => eqToIso ?_)
      (fun e => ?_) (hcc φ hφ)
    · exact congrArg (fun ψ : E₀ ⟶ nerve I => nerveEquiv (ψ.app _ x)) hTq.symm
    · subst hTq
      exact (Category.comp_id _).trans (Category.id_comp _).symm

attribute [local instance] mono_underlyingι

section Nerve

/-- The image of a morphism conjugated by equalities. -/
theorem map_eqToHom_conj {C E : Type*} [Category C] [Category E] (G : C ⥤ E) {a b c d : C}
    (h : a = b) (h' : c = d) (f : b ⟶ c) :
    G.map (eqToHom h ≫ f ≫ eqToHom h') =
      eqToHom (congrArg G.obj h) ≫ G.map f ≫ eqToHom (congrArg G.obj h') := by
  simp [eqToHom_map]

variable {D : Type} [SmallCategory D] (F : D ⥤ FinPointed)

/-- The map of nerves over `N(Fin∗)` of a functor to the finite pointed sets. -/
abbrev overFin : SSet.uliftFunctor.{0}.obj (nerve D) ⟶ finPointedNerve.{0} :=
  SSet.uliftFunctor.{0}.map (nerveMap F)

/-- A simplicial set and its lift to the same universe are isomorphic. -/
def liftIso (X : SSet.{0}) : X ≅ SSet.uliftFunctor.{0}.obj X where
  hom := { app := fun _ => ↾ULift.up }
  inv := { app := fun _ => ↾ULift.down }

variable (W : (underlyingCategory (overFin F)) _⦋1⦌ → Prop)

/-- The morphisms of `D` whose edges lie in `W^⊗`. -/
def tensorClass : MorphismProperty D := fun _ _ f =>
  IsTensorWeakEquivalence (overFin F) W (ULift.up (ComposableArrows.mk₁ f))

/-- The nerve of the fibre category over `⟨1⟩`, in the underlying category. -/
def fiberNerveι : nerve (F.Fiber (FinPointed.of 1)) ⟶ underlyingCategory (overFin F) :=
  pullback.lift (nerveMap (Functor.Fiber.fiberInclusion : F.Fiber (FinPointed.of 1) ⥤ D) ≫
      (liftIso (nerve D)).hom)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      ext k x
      exact congrArg ULift.up (congrArg
        (fun G : nerve (F.Fiber (FinPointed.of 1)) ⟶ nerve FinPointed => G.app k x)
        ((congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans
          (InfinityCat.nerveMap_const (FinPointed.of 1)))))

/-- The nerve of the fibre category in the underlying category is the nerve of the inclusion. -/
theorem fiberNerveι_ι : fiberNerveι F ≫ underlyingι (overFin F) =
    nerveMap (Functor.Fiber.fiberInclusion : F.Fiber (FinPointed.of 1) ⥤ D) ≫
      (liftIso (nerve D)).hom :=
  pullback.lift_fst _ _ _

/-- The underlying category is the nerve of the fibre category. -/
theorem isIso_fiberNerveι : IsIso (fiberNerveι F) := by
  have hinj : ∀ k, Function.Injective ((fiberNerveι F).app k) := fun k a b h => by
    have h' := congrArg ((underlyingι (overFin F)).app k) h
    replace h' : ((fiberNerveι F ≫ underlyingι (overFin F)).app k) a =
        ((fiberNerveι F ≫ underlyingι (overFin F)).app k) b := h'
    rw [fiberNerveι_ι] at h'
    have h'' : a ⋙ Functor.Fiber.fiberInclusion = b ⋙ Functor.Fiber.fiberInclusion :=
      congrArg ULift.down h'
    refine CategoryTheory.Functor.ext (fun j => Subtype.ext (Functor.congr_obj h'' j))
      fun i j f => ?_
    refine Functor.Fiber.hom_ext ?_
    exact (Functor.congr_hom h'' f).trans
      (map_eqToHom_conj (Functor.Fiber.fiberInclusion : F.Fiber (FinPointed.of 1) ⥤ D) _ _ _).symm
  have hsurj : ∀ k, Function.Surjective ((fiberNerveι F).app k) := fun k t => by
    obtain ⟨k⟩ := k
    induction k using SimplexCategory.rec with | _ n => ?_
    let c : ComposableArrows D n := ((underlyingι (overFin F)).app _ t).down
    have hc : c ⋙ F = (Functor.const _).obj (FinPointed.of 1) := by
      have h := congrArg ULift.down (app_underlyingι (overFin F) t)
      exact h.trans (ComposableArrows.ext (fun _ => rfl) fun _ _ => by simp; rfl)
    refine ⟨(Functor.Fiber.inducedFunctor hc : ComposableArrows (F.Fiber (FinPointed.of 1)) n), ?_⟩
    refine (CategoryTheory.mono_iff_injective ((underlyingι (overFin F)).app _)).1 inferInstance ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberNerveι_ι F) _) _).trans rfl
  have : ∀ k, IsIso ((fiberNerveι F).app k) := fun k =>
    (CategoryTheory.isIso_iff_bijective _).2 ⟨hinj k, hsurj k⟩
  exact NatIso.isIso_of_isIso_app _

variable {F} {W}
variable (hp : ∀ (d : D) {i : FinPointed} (f : F.obj d ⟶ i),
    ∃ (d' : D) (φ : d ⟶ d'), F.IsStronglyCocartesian f φ)
  (hV : IsStableVertical F (tensorClass F W)) (L : SymmetricMonoidalLocalization (overFin F) W)

/-- The edges of the nerve in `W^⊗` are those of the morphisms in `W^⊗`. -/
theorem nerveEdges_tensorClass_iff (x : (nerve D) _⦋1⦌) :
    IsTensorWeakEquivalence (overFin F) W (ULift.up x) ↔
      InfinityCat.nerveEdges (tensorClass F W) x := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  rfl

include hp hV in
/-- The structure map of a localization is a coCartesian fibration over the nerve of the finite
pointed sets in the universe of the category, and the map on the fibres over `⟨1⟩` is the
localization of the underlying category at `W`; coCartesian morphisms go to coCartesian
edges. -/
theorem isCoCartesianFibration_and_isLocalizationAt_underlyingMap :
    InfinityCat.IsCoCartesianFibration (L.proj ≫ (liftIso (nerve FinPointed)).inv) ∧
      IsLocalizationAt W (underlyingMap L.loc L.loc_proj) ∧
      ∀ {a b : D} (φ : a ⟶ b), F.IsStronglyCocartesian (F.map φ) φ →
        InfinityCat.IsCoCartesianEdge (L.proj ≫ (liftIso (nerve FinPointed)).inv)
          (L.loc.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ))) := by
  have : Quasicategory finPointedNerve.{0} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  have : InnerFibration L.proj := ⟨L.isIsofibration.1⟩
  have : Quasicategory L.total := quasicategory_of_innerFibration L.proj
  have : Quasicategory (SSet.uliftFunctor.{0}.obj (nerve D)) :=
    InfinityCat.quasicategory_of_iso (liftIso (nerve D))
  have hLq : ((liftIso (nerve D)).hom ≫ L.loc) ≫ (L.proj ≫ (liftIso (nerve FinPointed)).inv) =
      nerveMap F := by
    rw [Category.assoc, ← Category.assoc L.loc, L.loc_proj]
    rfl
  have hL : IsLocalizationAt (InfinityCat.nerveEdges (tensorClass F W))
      ((liftIso (nerve D)).hom ≫ L.loc) :=
    InfinityCat.isLocalizationAt_iso_comp (liftIso (nerve D))
      (fun x => nerveEdges_tensorClass_iff x) L.isLocalization
  obtain ⟨hq, hfib, hedge⟩ := isLocalizationAt_fibreLift_small hp hV hLq hL
  refine ⟨hq, ?_, fun φ hφ => hedge φ hφ⟩
  let q' := L.proj ≫ (liftIso (nerve FinPointed)).inv
  let s : (nerve FinPointed) _⦋0⦌ := nerveEquiv.symm (FinPointed.of 1)
  let j : (InfinityCat.fibre q' s : SSet.{0}) ⟶ underlyingCategory L.proj :=
    pullback.lift (InfinityCat.fibre q' s).ι (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        rw [← cancel_mono (liftIso (nerve FinPointed)).inv, Category.assoc, Category.assoc]
        exact (InfinityCat.fibre_ι_comp q' s).trans (by ext; rfl))
  let j' : underlyingCategory L.proj ⟶ (InfinityCat.fibre q' s : SSet.{0}) :=
    Subcomplex.lift (underlyingι L.proj) (InfinityCat.range_le_fibre _ _ _ (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ (liftIso (nerve FinPointed)).inv) pullback.condition).trans
        (by ext; rfl)))
  have hj' : j' ≫ (InfinityCat.fibre q' s).ι = underlyingι L.proj := Subcomplex.lift_ι _ _
  have hj : j ≫ underlyingι L.proj = (InfinityCat.fibre q' s).ι := pullback.lift_fst _ _ _
  have : IsIso j := ⟨j', by rw [← cancel_mono (InfinityCat.fibre q' s).ι, Category.assoc, hj', hj,
    Category.id_comp], by rw [← cancel_mono (underlyingι L.proj), Category.assoc, hj, hj',
    Category.id_comp]⟩
  have := isIso_fiberNerveι F
  have := hq.1
  have := InfinityCat.quasicategory_fibre q' s
  have : Quasicategory (underlyingCategory (overFin F)) :=
    InfinityCat.quasicategory_of_iso (asIso (fiberNerveι F))
  have key : (asIso (fiberNerveι F)).hom ≫ underlyingMap L.loc L.loc_proj =
      fibreLift hLq (FinPointed.of 1) ≫ j := by
    rw [← cancel_mono (underlyingι L.proj), Category.assoc, Category.assoc, hj,
      underlyingMap_comp_underlyingι,
      fibreLift_ι, asIso_hom, ← Category.assoc (fiberNerveι F), fiberNerveι_ι, Category.assoc]
  have hloc := InfinityCat.isLocalizationAt_comp_of_isEquivalence (hfib (FinPointed.of 1))
    (InfinityCat.isEquivalence_of_isIso j)
  rw [← key] at hloc
  have hloc' := InfinityCat.isLocalizationAt_iso_comp (asIso (fiberNerveι F)).symm
    (S := fun e => IsTensorWeakEquivalence (overFin F) W ((underlyingι (overFin F)).app _ e))
    (fun e => ?_) hloc
  · rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at hloc'
    have := InfinityCat.innerFibration_of_quasicategory_nerve
      (overFin F ≫ (liftIso (nerve FinPointed)).inv)
    exact isLocalizationAt_underlying
      ((MorphismProperty.cancel_right_of_respectsIso _ _ (liftIso (nerve FinPointed)).inv).1 this.1)
      hloc'
  · obtain ⟨a, ha⟩ : ∃ a, (fiberNerveι F).app _ a = e :=
      ⟨(inv (fiberNerveι F)).app _ e, by rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl⟩
    subst ha
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective a
    refine iff_of_eq ((congrArg (InfinityCat.nerveEdges _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (fiberNerveι F)) _) _)).trans
        (Eq.trans ?_ (congrArg (IsTensorWeakEquivalence (overFin F) W) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (fiberNerveι_ι F) _) _)).symm))
    exact propext (nerveEdges_tensorClass_iff (F := F) (W := W)
      ((nerveMap (Functor.Fiber.fiberInclusion : F.Fiber (FinPointed.of 1) ⥤ D)).app _
        (ComposableArrows.mk₁ f))).symm

include hp hV in
/-- **The fibre over `⟨1⟩` of `C[W⁻¹]^⊗` is `C[W⁻¹]`.** -/
theorem isLocalizationAt_underlyingMap : IsLocalizationAt W (underlyingMap L.loc L.loc_proj) :=
  (isCoCartesianFibration_and_isLocalizationAt_underlyingMap hp hV L).2.1

include hp hV in
/-- **`C[W⁻¹]^⊗ ⟶ N(Fin∗)` is a coCartesian fibration.** -/
theorem isCocartesianFibration_proj : IsCocartesianFibration L.proj := by
  refine ⟨L.isIsofibration.1, fun x g hg => ?_⟩
  obtain ⟨hq, hlift⟩ := (isCoCartesianFibration_and_isLocalizationAt_underlyingMap hp hV L).1
  obtain ⟨e, he, hg', hc⟩ := hlift x g.down (congrArg ULift.down hg)
  refine ⟨e, he, congrArg ULift.up hg', (isCocartesianEdge_iff _ _).2 ?_⟩
  have := InfinityCat.Monadicity.isCoCartesianEdge_comp_iso (liftIso (nerve FinPointed)).hom hc
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this

include hp hV in
/-- **`C^⊗ ⟶ C[W⁻¹]^⊗` is symmetric monoidal**: it sends coCartesian morphisms to coCartesian
edges. -/
theorem isCocartesianEdge_loc {a b : D} (φ : a ⟶ b)
    (hφ : F.IsStronglyCocartesian (F.map φ) φ) :
    IsCocartesianEdge L.proj (L.loc.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ))) := by
  refine (isCocartesianEdge_iff _ _).2 ?_
  have := InfinityCat.Monadicity.isCoCartesianEdge_comp_iso (liftIso (nerve FinPointed)).hom
    ((isCoCartesianFibration_and_isLocalizationAt_underlyingMap hp hV L).2.2 φ hφ)
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this

end Nerve

end FoundationalLemmas.LocalizationFibre
