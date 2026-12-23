import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.LocalObjects.InvertingFunctors
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.LocalObjects.Restriction
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.PresentableTensor.InvertedColimit
import Canon.Lemmas.InfinityCat.PresentableTensor.Proofs.Localised
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Presentations of reflective parts

A left adjoint `L` of the inclusion of a full part of a presentable `P` inverts the units and
preserves small colimits.  A colimit preserving map out of `P` inverts all units as soon as it
inverts those at a small set of objects when the inclusion is accessible, and as soon as it
inverts `S` when the part consists of the `S`-local objects.  So in both cases a free `y : J ⟶ P`
gives a presentation of the part.

See more: Lurie, *Higher topos theory*, Propositions 5.5.4.2 and 5.5.4.20.

## Main results

* `InfinityCat.IsLeftAdjoint.exists_reflection`: the units.
* `InfinityCat.exists_small_invertsUnit`: a small set of units that suffices.
* `InfinityCat.isPresentedBy_of_reflection`: the presentation.
* `InfinityCat.exists_isPresentedBy_fullSubcomplex`: accessible reflective parts.
* `InfinityCat.isPresentedBy_localSubcategory`: local objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityCat.LocalizationExistence (InvertsEdges)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C E J P : SSet.{u}} [Quasicategory P]

/-- The edge of a transformation at a vertex. -/
abbrev unitComponent (η : P ⊗ Δ[1] ⟶ P) (x : P _⦋0⦌) : P _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)

/-- A left adjoint of the inclusion of a full part preserves small colimits, is inverse to the
inclusion on the part and inverts the units. -/
theorem IsLeftAdjoint.exists_reflection {Q : Set (P _⦋0⦌)}
    [Quasicategory (fullSubcomplex P Q : SSet.{u})] {L : P ⟶ (fullSubcomplex P Q : SSet.{u})}
    (hL : IsLeftAdjoint L (fullSubcomplex P Q).ι) :
    ∃ η : P ⊗ Δ[1] ⟶ P, IsUnitTransformation L (fullSubcomplex P Q).ι η ∧
      AreNaturallyEquivalent ((fullSubcomplex P Q).ι ≫ L) (𝟙 _) ∧
      PreservesSmallColimits.{w} L ∧
      ∀ x, (fullSubcomplex P Q : SSet.{u}).IsInvertibleEdge (L.app _ (unitComponent η x)) := by
  let P' : SSet.QCat.{u} := ⟨P, inferInstance⟩
  let Q' : SSet.QCat.{u} := ⟨(fullSubcomplex P Q : SSet.{u}), inferInstance⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk L : P' ⟶ Q'))
    (G := (ObjectProperty.homMk (fullSubcomplex P Q).ι : Q' ⟶ P')) hL
  let G' := HoCat.functor (ObjectProperty.homMk (fullSubcomplex P Q).ι : Q' ⟶ P')
  have hb : ∀ a b, Function.Bijective (G'.map (X := a) (Y := b)) := fun a b => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    exact bijective_map_ι_fullSubcomplex a b
  have : G'.Full := ⟨fun {a b} => (hb a b).2⟩
  have : G'.Faithful := ⟨fun {a b} _ _ h => (hb a b).1 h⟩
  have hc := adj.isInvertibleTransformation_counit_iff_fullyFaithful.2
    ⟨Functor.FullyFaithful.ofFullyFaithful G'⟩
  refine ⟨adj.unit, adj.isUnitTransformation, ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, hc⟩,
    (preservesSmallColimits_iff _).2 fun K _ h x hh => adj.isColimitCocone_comp hh, fun x => ?_⟩
  have := adj.isInvertibleTransformation_counit_iff.1 hc
  have key := adj.homotopyCategoryAdjunction.left_triangle_components (HomotopyCategory.mk x)
  have hiso : IsIso ((HoCat.functor (ObjectProperty.homMk L : P' ⟶ Q')).map
      (adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk x))) :=
    IsIso.inv_eq_of_inv_hom_id key ▸ inferInstance
  exact (isInvertibleEdge_iff_isIso_homMk
    ((TwoCells.componentEdge (f := 𝟙 P') (g := _ ≫ _) adj.unit adj.ι₀_unit adj.ι₁_unit x).map
      L)).2 hiso

/-- **A small set of units suffices.**  If the right adjoint is accessible, colimit preserving maps
inverting the units at a small set of objects invert all of them. -/
theorem exists_small_invertsUnit [Quasicategory C] (hP : IsPresentable.{w} P) {L : P ⟶ C}
    {i : C ⟶ P} {η : P ⊗ Δ[1] ⟶ P} (h₀ : ι₀ ≫ η = 𝟙 P) (h₁ : ι₁ ≫ η = L ≫ i)
    (hL : PreservesSmallColimits.{w} L) (hi : IsAccessibleFunctor.{w} i) :
    ∃ W : Set (P _⦋1⦌), Small.{w} W ∧ (∀ e ∈ W, ∃ x, e = unitComponent η x) ∧
      ∀ (E : SSet.{u}) [Quasicategory E] (F : P ⟶ E), PreservesSmallColimits.{w} F →
        (∀ e ∈ W, E.IsInvertibleEdge (F.app _ e)) →
          ∀ x, E.IsInvertibleEdge (F.app _ (unitComponent η x)) := by
  obtain ⟨hcol, hloc, κ, S, hκ, hS, hcpt, hgen⟩ := hP
  obtain ⟨κ', hκ', hi⟩ := hi
  have hτ : (max κ κ').IsRegular := by rcases max_choice κ κ' with h | h <;> rw [h] <;> assumption
  have hdet : DetectsInvertible S := DetectsInvertible.of_generates fun x => by
    obtain ⟨K, -, p, c, -, hp, hc, hx⟩ := hgen x
    refine ⟨K, coconeCylinder c, hx ▸ isColimitCocone_of_sset hc, fun k => ?_⟩
    rw [ι₀_coconeCylinder]
    exact hp k
  have := hS
  obtain ⟨G, hG, -, -, -, hGgen⟩ := exists_filteredGenerators hcol hloc hτ S
    (fun s hs => isCardinalCompact_of_le (le_max_left _ _) (hcpt s hs)) hdet
  refine ⟨unitComponent η '' G, inferInstance, fun e ⟨x, _, hx⟩ => ⟨x, hx.symm⟩,
    fun E _ F hF hW x => ?_⟩
  obtain ⟨K, hK, h, hKf, hh, hhG⟩ := hGgen x
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := h ▷ Δ[1] ≫ η ≫ F
  have hH₀ : IsColimitCocone (ι₀ ≫ H) (F.app _ x) := by
    have e : ι₀ ≫ H = h ≫ F := by
      simp only [H]
      rw [ι₀_comp_assoc, ← Category.assoc ι₀ η F, h₀, Category.id_comp]
    rw [e]
    exact (preservesSmallColimits_iff F).1 hF K hK h x hh
  have hH₁ : IsColimitCocone (ι₁ ≫ H) (F.app _ (i.app _ (L.app _ x))) := by
    have e : ι₁ ≫ H = ((h ≫ L) ≫ i) ≫ F := by
      simp only [H]
      rw [ι₁_comp_assoc, ← Category.assoc ι₁ η F, h₁]
      simp only [Category.assoc]
    rw [e]
    refine (preservesSmallColimits_iff F).1 hF K hK _ _ ?_
    have hL' := (preservesSmallColimits_iff L).1 hL K hK h x hh
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h ≫ L) (h ≫ L) (L.app _ x) rfl
      hL'.choose
    have := (mapsToColimit_iff_isColimitCocone i c).1 (hi K hK _ c
      ⟨hKf.1, fun A p hA => hKf.2 A p (hA.trans_le (Cardinal.lift_le.2 (le_max_right κ κ')))⟩
      (by rw [← hc, ← ha] at hL'; exact hL'.sset))
    rwa [hc, ha] at this
  let P' : SSet.QCat.{u} := ⟨P, inferInstance⟩
  let E' : SSet.QCat.{u} := ⟨E, inferInstance⟩
  let a : Edge (F.app _ x) (F.app _ (i.app _ (L.app _ x))) :=
    TwoCells.componentEdge (C := P') (D := E') (f := ObjectProperty.homMk F)
      (g := ObjectProperty.homMk (L ≫ i ≫ F)) (η ≫ F)
      (by rw [← Category.assoc, h₀, Category.id_comp]; rfl)
      (by rw [← Category.assoc, h₁, Category.assoc]; rfl) x
  have hiso := isIso_of_isColimitCocone_ends H hH₀ hH₁ (fun k => ?_) a ?_
  · exact (isInvertibleEdge_iff_isIso_homMk a).2 hiso
  · refine CobordismGeneral.Localisation.isInvertibleEdge_mk' ?_
    have e : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ H) =
        F.app _ (unitComponent η ((ι₀ ≫ h).app _ k)) := by
      simp only [H, unitComponent]
      rw [← comp_whiskerRight_assoc, lift_whiskerRight_assoc, const_comp,
        ← Category.assoc _ η F, SSet.yonedaEquiv_comp]
    rw [e]
    exact hW _ ⟨_, hhG k, rfl⟩
  · simp only [H, constEdge]
    rw [← comp_whiskerRight_assoc, hh.choose]
    change _ = snd K Δ[1] ≫ SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η ≫ F))
    rw [Equiv.symm_apply_apply, ← Category.assoc (snd K Δ[1]), comp_lift, comp_const,
      Category.comp_id]
    congr 1

/-- The ends of a small set of edges of a presentable quasicategory are compact for one regular
cardinal. -/
theorem exists_isCardinalCompact_ends (hP : IsPresentable.{w} P) (S : Set (P _⦋1⦌))
    [Small.{w} S] : ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ s ∈ S, ∀ j,
      SSet.IsCardinalCompact.{w} κ ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j) := by
  obtain ⟨hcol, hloc, κ₀, G, hκ₀, hG, hcpt, hgen⟩ := id hP
  have hP' : SSet.IsPresentable.{w} P := ⟨inferInstance, hcol, hloc, κ₀, G, hκ₀, hG, hcpt,
    fun y => let ⟨K, hK, p, c, _, hp, hc, hy⟩ := hgen y; ⟨K, hK, p, c, hp, hc, hy⟩⟩
  obtain ⟨κ, hκ, -, hκ'⟩ := exists_cardinal_isCardinalCompact hP'
    (fun si : S × Fin 2 => (SSet.yonedaEquiv.symm si.1.1).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm si.2)) 0
  refine ⟨κ, hκ, fun s hs j => ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  exact hκ' (⟨s, hs⟩, i)

/-- The local objects of a small set of edges of a presentable quasicategory are reflective. -/
theorem exists_isLeftAdjoint_localSubcategory_of_isPresentable (hP : IsPresentable.{w} P)
    (S : Set (P _⦋1⦌)) [Small.{w} S] : ∃ L, IsLeftAdjoint L (localSubcategory S).ι := by
  obtain ⟨κ, hκ, hκS⟩ := exists_isCardinalCompact_ends hP S
  exact exists_isLeftAdjoint_localSubcategory hκ
    (fun U hU => hasColimitsOfShape_of_isCocomplete hP.1 hU)
    (hasSmallFillers_of_locallySmall hP.2.1) hκS

/-- A colimit preserving map that inverts `S` inverts the units of the local objects. -/
theorem isInvertibleEdge_app_localUnit (hP : IsPresentable.{w} P) {S : Set (P _⦋1⦌)}
    [Small.{w} S] [Quasicategory E] [Quasicategory (localSubcategory S : SSet.{u})]
    {L : P ⟶ (localSubcategory S : SSet.{u})}
    {η : P ⊗ Δ[1] ⟶ P} (hη : IsUnitTransformation L (localSubcategory S).ι η) {F : P ⟶ E}
    (hF : PreservesSmallColimits.{w} F) (hS : ∀ s ∈ S, E.IsInvertibleEdge (F.app _ s))
    (x : P _⦋0⦌) : E.IsInvertibleEdge (F.app _ (unitComponent η x)) := by
  have hfill : HasSmallFillers.{w} P := hasSmallFillers_of_locallySmall hP.2.1
  have hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U P :=
    fun U hU => hasColimitsOfShape_of_isCocomplete hP.1 hU
  obtain ⟨κ, hκ, hκS⟩ := exists_isCardinalCompact_ends hP S
  obtain ⟨z, e, he₀, he₁, he, hz⟩ := exists_localEquiv_isLocalObject hκ hC hfill hκS x
  let d : (localSubcategory S : SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
  have hend : ∀ i j : Fin 2, stdSimplex.δ j =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) →
      P.δ j (SSet.yonedaEquiv e) = e.app _ (stdSimplex.obj₀Equiv.symm i) := fun i j hij => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hij, const_comp, yonedaEquiv_const]
  let ε : Edge x ((localSubcategory S).ι.app _ d) := Edge.mk (SSet.yonedaEquiv e)
    ((hend 0 1 KanHomotopy.const_zero_eq_δ_one.symm).trans he₀)
    ((hend 1 0 KanHomotopy.const_one_eq_δ_zero.symm).trans he₁)
  have he' : IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm ε.edge) := by
    change IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
    rwa [Equiv.symm_apply_apply]
  obtain ⟨-, -, hu⟩ := hη
  obtain ⟨ηx, hηx, hu'⟩ := hu x
  obtain ⟨γ, hγ, hcomp⟩ := (IsLocalEquiv.isUniversalArrow ε he').exists_iso hu'
  have h₁ := (isInvertibleEdge_iff_isIso_homMk (ε.map F)).1
    (IsLocalEquiv.isInvertibleEdge_map hF hS ε he')
  have h₂ := (isInvertibleEdge_iff_isIso_homMk ((γ.map (localSubcategory S).ι).map F)).1
    (LocalizationExistence.isInvertibleEdge_app ((localSubcategory S).ι ≫ F)
      ((isInvertibleEdge_iff_isIso_homMk γ).2 hγ))
  rw [unitComponent, ← hηx]
  refine (isInvertibleEdge_iff_isIso_homMk (ηx.map F)).2 ?_
  have h := congrArg (Truncated.mapHomotopyCategory ((truncation 2).map F)).map hcomp
  rw [Functor.map_comp] at h
  exact Eq.subst (motive := fun m => IsIso m) h (IsIso.comp_isIso' h₁ h₂)

/-- **Presentations of reflective parts.** -/
theorem isPresentedBy_of_reflection [Quasicategory C] {y : J ⟶ P} (hy : IsGenerating.{w} y)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f)
    (hP : HasSmallColimits.{w} P) {L : P ⟶ C} {i : C ⟶ P} {η : P ⊗ Δ[1] ⟶ P}
    (h₀ : ι₀ ≫ η = 𝟙 P) (h₁ : ι₁ ≫ η = L ≫ i) (hiL : AreNaturallyEquivalent (i ≫ L) (𝟙 C))
    (hL : PreservesSmallColimits.{w} L) {W : Set (P _⦋1⦌)}
    (hLW : ∀ e ∈ W, C.IsInvertibleEdge (L.app _ e))
    (hW : ∀ (E : SSet.{u}) [Quasicategory E] (F : P ⟶ E), PreservesSmallColimits.{w} F →
      (∀ e ∈ W, E.IsInvertibleEdge (F.app _ e)) →
        ∀ x, E.IsInvertibleEdge (F.app _ (unitComponent η x))) :
    IsPresentedBy.{w} (y ≫ L) y (· ∈ W) := by
  refine isPresentedBy_of_localisation hy hext fun E _ hE => ?_
  obtain ⟨h, he⟩ := exists_isEquivalence_restriction_of_reflection h₀ h₁ hiL hP hL W hLW
    (hW E)
  have hU : cocontinuousInvertingFunctors.{w} W E =
      fullSubcomplex _ (invertingCocontinuousMaps.{w} (· ∈ W) E) := by
    rw [cocontinuousInvertingFunctors, invertingFunctors_eq]
    ext n σ
    exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩
  suffices key : ∀ U, U = cocontinuousInvertingFunctors.{w} W E →
      ∃ R : (cocontinuousFunctors.{w} C E : SSet.{u}) ⟶ (U : SSet.{u}),
        R ≫ U.ι = (cocontinuousFunctors.{w} C E).ι ≫ (pre L).app E ∧ IsEquivalence R from
    key _ hU.symm
  rintro U rfl
  exact ⟨_, Subcomplex.lift_ι _ _, he⟩

/-- **Accessible reflective parts are presented by small sets.** -/
theorem exists_isPresentedBy_fullSubcomplex (hP : IsPresentable.{w} P) {y : J ⟶ P}
    (hy : IsGenerating.{w} y)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f)
    {Q : Set (P _⦋0⦌)} [Quasicategory (fullSubcomplex P Q : SSet.{u})]
    (hι : IsAccessibleFunctor.{w} (fullSubcomplex P Q).ι)
    {L : P ⟶ (fullSubcomplex P Q : SSet.{u})} (hL : IsLeftAdjoint L (fullSubcomplex P Q).ι) :
    ∃ W : Set (P _⦋1⦌), Small.{w} W ∧ IsPresentedBy.{w} (y ≫ L) y (· ∈ W) := by
  obtain ⟨η, hη, hiL, hLc, hLη⟩ := hL.exists_reflection
  obtain ⟨W, hWs, hWη, hW⟩ := exists_small_invertsUnit hP hη.1 hη.2.1 hLc hι
  refine ⟨W, hWs, isPresentedBy_of_reflection hy hext hP.1 hη.1 hη.2.1 hiL hLc
    (fun e he => ?_) fun E _ => hW E⟩
  obtain ⟨x, rfl⟩ := hWη e he
  exact hLη x

/-- **The local objects of a small set are presented by it.** -/
theorem isPresentedBy_localSubcategory (hP : IsPresentable.{w} P) {y : J ⟶ P}
    (hy : IsGenerating.{w} y)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f)
    {S : Set (P _⦋1⦌)} [Small.{w} S] [Quasicategory (localSubcategory S : SSet.{u})]
    {L : P ⟶ (localSubcategory S : SSet.{u})} (hL : IsLeftAdjoint L (localSubcategory S).ι) :
    IsPresentedBy.{w} (y ≫ L) y (· ∈ S) := by
  have : Quasicategory (fullSubcomplex P {Z | IsLocalObject S Z} : SSet.{u}) :=
    ‹Quasicategory (localSubcategory S : SSet.{u})›
  obtain ⟨η, hη, hiL, hLc, -⟩ := IsLeftAdjoint.exists_reflection.{w} hL
  exact isPresentedBy_of_reflection hy hext hP.1 hη.1 hη.2.1 hiL hLc
    (fun s hs => hL.isInvertibleEdge_app_of_mem hs)
    fun E _ F hF hS x => isInvertibleEdge_app_localUnit hP hη hF hS x

end InfinityCat
