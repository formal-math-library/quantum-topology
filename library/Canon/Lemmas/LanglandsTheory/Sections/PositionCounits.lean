import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsAlong
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.PositionClasses
import Canon.Lemmas.LanglandsTheory.Sections.PositionValues

/-!
# Readings of counits at a position

A family of points at a position along which coCartesian sections descend reads a counit of
pullback on the sections at the position as a counit between sections along the parameters.  At a
position where pullback is an equivalence the reading of a counit is invertible.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main definitions and results

* `LanglandsTheory.Sections.positionLift`: the points at the position.
* `LanglandsTheory.Sections.isCounitAt_readingFunctor`: the counit.
* `LanglandsTheory.Sections.isIso_readingFunctor_map`: the invertible case.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

section Colours

variable {B E K : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}} (a : K ⟶ B)

/-- Pullback of sections with one position. -/
abbrev sectionsAtPullback (a : K ⟶ B) :
    (MarkedPair.sectionsAt p (𝟙 B ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}) ⟶
      (MarkedPair.sectionsAt p (a ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}) :=
  fibreMap (sectionsPullback p a (Category.comp_id a)) (sectionsPullback_proj p a _) (NFin.pt 1)

/-- An arrow of sections with one position through which arrows from pulled-back ones factor once
is a counit between colours. -/
theorem isCounitAt_of_bijective (hq : IsCoCartesianFamily p)
    {m : ((truncation 2).obj
      (MarkedPair.sectionsAt p (𝟙 B ▷ NFin.{w}) (NFin.pt 1) : SSet.{w})).HomotopyCategory}
    {d : ((truncation 2).obj
      (MarkedPair.sectionsAt p (a ▷ NFin.{w}) (NFin.pt 1) : SSet.{w})).HomotopyCategory}
    (f : (mapHomotopyCategory ((truncation 2).map (sectionsAtPullback a))).obj m ⟶ d)
    (hf : ∀ v, Function.Bijective fun t : v ⟶ m =>
      (mapHomotopyCategory ((truncation 2).map (sectionsAtPullback a))).map t ≫ f)
    (z : Operators.Colour (sectionsIndex p (𝟙 B)))
    (hz : z.1 = (mapHomotopyCategory ((truncation 2).map
      (fibre (coCartesianSectionsProj p (𝟙 B ▷ NFin.{w})) (NFin.pt 1)).ι)).obj m)
    (h : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 = _) :
    IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z (eqToHom h ≫
      (mapHomotopyCategory ((truncation 2).map
        (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι)).map f) := by
  let pB : _ ⟶ nerve FinPtd.{w} := coCartesianSectionsProj p (𝟙 B ▷ NFin.{w})
  let pK : _ ⟶ nerve FinPtd.{w} := coCartesianSectionsProj p (a ▷ NFin.{w})
  have : InnerFibration pB := (sectionsCategory hq (𝟙 B)).isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration pK := (sectionsCategory hq a).isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration pB
  have := quasicategory_of_innerFibration pK
  have := isEquivalence_fibreToFiber (D := FinPtd.{w}) pB (NFin.pt 1)
  have := isEquivalence_fibreToFiber (D := FinPtd.{w}) pK (NFin.pt 1)
  let IB := mapHomotopyCategory ((truncation 2).map (fibre pB (NFin.pt 1)).ι)
  let IK := mapHomotopyCategory ((truncation 2).map (fibre pK (NFin.pt 1)).ι)
  let G := mapHomotopyCategory ((truncation 2).map (sectionsAtPullback (p := p) a))
  let R := sectionsFunctor p a (Category.comp_id a)
  have hsq : G ⋙ IK = IB ⋙ R := by
    exact (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun f => mapHomotopyCategory
      ((truncation 2).map f)) (Subcomplex.lift_ι _ _)).trans (mapHomotopyCategory_comp _ _))
  obtain ⟨z, hz'⟩ := z
  subst hz
  intro V s hs
  obtain ⟨v, hv⟩ := V
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  let v' : ((truncation 2).obj (fibre pB (NFin.pt 1) : SSet.{w})).HomotopyCategory :=
    HomotopyCategory.mk ⟨v, (vertex_mem_fibre_iff pB (NFin.pt 1) v).2
      ((nerveEquiv (C := FinPtd.{w})).injective hv)⟩
  obtain ⟨e', hs⟩ := hs
  have hlift : (sectionsIndex p a).IsHomLift (𝟙 (FinPtd.of.{w} 1))
      (eqToHom (Functor.congr_obj hsq v') ≫ s) :=
    IsHomLift.of_fac' _ _ _ ((Functor.congr_obj (indexFunctor_fibre pK (NFin.pt 1)) (G.obj v')))
      ((Functor.congr_obj (indexFunctor_fibre pK (NFin.pt 1)) d))
      (((sectionsIndex p a).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (eqToHom_map _ _) hs).trans (by
        rw [Category.id_comp, eqToHom_trans]; exact (eqToHom_trans _ _).symm)))
  obtain ⟨s', hs'⟩ := (fibreToFiber (D := FinPtd.{w}) pK (NFin.pt 1)).map_surjective
    (⟨_, hlift⟩ : (fibreToFiber (D := FinPtd.{w}) pK (NFin.pt 1)).obj (G.obj v') ⟶
      (fibreToFiber (D := FinPtd.{w}) pK (NFin.pt 1)).obj d)
  have hs'' : IK.map s' = eqToHom (Functor.congr_obj hsq v') ≫ s := congrArg Subtype.val hs'
  have key : ∀ t' : v' ⟶ m, IK.map (G.map t' ≫ f) =
      eqToHom (Functor.congr_obj hsq v') ≫ R.map (IB.map t') ≫ eqToHom h ≫ IK.map f := fun t' =>
    (IK.map_comp _ _).trans ((congrArg (· ≫ IK.map f) (Functor.congr_hom hsq t')).trans (by
      simp only [Category.assoc]; rfl))
  obtain ⟨t', ht'⟩ := (hf v').2 s'
  refine ⟨(fibreToFiber (D := FinPtd.{w}) pB (NFin.pt 1)).map t', ?_,
    fun (t : (fibreToFiber (D := FinPtd.{w}) pB (NFin.pt 1)).obj v' ⟶
      (fibreToFiber (D := FinPtd.{w}) pB (NFin.pt 1)).obj m) ht => ?_⟩
  · exact (cancel_epi (eqToHom (Functor.congr_obj hsq v'))).1
      ((key t').symm.trans ((congrArg IK.map ht').trans hs''))
  · obtain ⟨t'', rfl⟩ := (fibreToFiber (D := FinPtd.{w}) pB (NFin.pt 1)).map_surjective t
    refine congrArg _ ((hf v').1 ((fibreToFiber (D := FinPtd.{w}) pK (NFin.pt 1)).map_injective
      (Functor.Fiber.hom_ext ?_)))
    exact ((key t'').trans ((congrArg (eqToHom _ ≫ ·) ht).trans hs''.symm)).trans
      (congrArg IK.map ht'.symm)

end Colours

/-- Identifications inside images collect outside. -/
theorem eqToHom_map_map_conj {C D G : Type*} [Category* C] [Category* D] [Category* G]
    (Q : C ⥤ D) (I : D ⥤ G) {c c' d : C} {w : D} {x : G} {e₁ : w = Q.obj c} {e₂ : c = c'}
    {h₁ : x = I.obj w} {h₂ : x = I.obj (Q.obj c')} (φ : c' ⟶ d) :
    eqToHom h₁ ≫ I.map (eqToHom e₁ ≫ Q.map (eqToHom e₂ ≫ φ)) =
      eqToHom h₂ ≫ I.map (Q.map φ) := by
  subst e₁ e₂ h₁
  simp

/-- A counit through a composite functor, read in an equal functor. -/
theorem IsCounitAt.of_functor_eq {C C₁ C₂ G C' : Type*} [Category* C] [Category* C₁]
    [Category* C₂] [Category* G] [Category* C'] {PG : G ⥤ FinPtd.{w}} {PQ : C' ⥤ FinPtd.{w}}
    {R : Operators.OperatorMap PQ PG} {z : Operators.Colour PQ} {F : C ⥤ G} {P : C ⥤ C₁}
    {Q : C₁ ⥤ C₂} {I : C₂ ⥤ G} (hF : F = (P ⋙ Q) ⋙ I) {c d : C} (f : c ⟶ d)
    {h' : R.functor.obj z.1 = I.obj (Q.obj (P.obj c))}
    (hc : IsCounitAt R z (eqToHom h' ≫ I.map (Q.map (P.map f))))
    (h₀ : R.functor.obj z.1 = F.obj c) : IsCounitAt R z (eqToHom h₀ ≫ F.map f) := by
  subst hF
  exact hc

section Reading

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {σ₀ : ComposableArrows O 0}
  {r : Fin (π.obj (σ₀.obj 0)).card} (h : K ⟶ W)
  (hω : h ≫ ω = SSet.const (nerveEquiv.symm (positionOperation σ₀ r))) (hβ : h ≫ β = a)

/-- The family of points among the points at the position. -/
def positionLift : K ⟶ positionPoints ω σ₀ r :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from K) h ((SSet.comp_const _ _).trans hω.symm)

/-- They are the points among those over the parts. -/
theorem positionLift_toParts : positionLift h hω ≫ toParts ω σ₀ r = readingPoints h hω := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toParts, pullback.lift_fst, pullback.lift_fst]
    exact SSet.comp_const _ _
  · rw [Category.assoc, toParts, pullback.lift_snd, positionLift, pullback.lift_snd,
      pullback.lift_snd]

include hβ in
/-- The reading factors through the sections at the position, by an equivalence if sections
descend. -/
theorem exists_positionSections [InnerFibration p] :
    ∃ F : MarkedPair.sectionsOver p (positionBase ω β σ₀ r) ⟶
        (MarkedPair.sectionsAt p (a ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}),
      positionReading (p := p) h hω hβ = MarkedPair.restriction p (toParts ω σ₀ r) rfl ≫ F ∧
      K ◁ F ≫ MarkedPair.sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1) =
        positionLift h hω ▷ _ ≫ MarkedPair.sectionFamily p _ _ ∧
      (MarkedPair.Descends p (positionBase ω β σ₀ r) (positionLift h hω) →
        InfinityCat.IsEquivalence F) := by
  have hb : positionLift h hω ≫ positionBase ω β σ₀ r =
      MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) := by
    rw [← Category.assoc, positionLift_toParts]
    exact readingPoints_base h hω hβ
  obtain ⟨F, hF⟩ := MarkedPair.exists_restrict (q := p)
    (g := fst (positionPoints ω σ₀ r) Δ[0] ≫ positionBase ω β σ₀ r)
    (t := stdSimplex.obj₀Equiv.symm 0) (positionLift h hω) (by rw [MarkedPair.baseAt_fst, hb])
  refine ⟨F, MarkedPair.sectionsAt_hom_ext ?_, hF, fun hd =>
    (MarkedPair.Descends.iff_isEquivalence inferInstance (MarkedPair.baseAt_fst _) hb.symm hF).2 hd⟩
  rw [MarkedPair.whiskerLeft_comp_sectionFamily (MarkedPair.restriction_family _ _) hF,
    positionLift_toParts, positionReading_family]

omit [Category.{0} O] in
/-- An arrow from an image under an equivalence is invertible if arrows from images factor once
through it. -/
theorem isIso_of_bijective_map_comp {C D : Type*} [Category* C] [Category* D] (M : C ⥤ D)
    [M.IsEquivalence] {z : C} {d : D} (c : M.obj z ⟶ d)
    (hc : ∀ v, Function.Bijective fun t : v ⟶ z => M.map t ≫ c) : IsIso c := by
  let i := M.objObjPreimageIso d
  obtain ⟨t, ht⟩ := (hc _).2 i.hom
  obtain ⟨u, hu⟩ := M.map_surjective (c ≫ i.inv ≫ M.map t)
  have h : u = 𝟙 z := (hc z).1 (by simp [hu, show M.map t ≫ c = i.hom from ht])
  refine ⟨i.inv ≫ M.map t, by rw [← hu, h, M.map_id], ?_⟩
  rw [Category.assoc, show M.map t ≫ c = i.hom from ht, Iso.inv_hom_id]

variable (g : W ⟶ W') (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β) (h' : B ⟶ W')
  (hω' : h' ≫ ω' = SSet.const (nerveEquiv.symm (positionOperation σ₀ r))) (hβ' : h' ≫ β' = 𝟙 B)

include hω hω' in
/-- Readings commute with pullback, at the position. -/
theorem positionLift_mapPosition (hh : h ≫ g = a ≫ h') :
    positionLift h hω ≫ mapPosition σ₀ g hgω r = a ≫ positionLift h' hω' := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, mapPosition, pullback.lift_snd, positionLift, pullback.lift_snd_assoc,
    Category.assoc, positionLift, pullback.lift_snd, hh]

variable [Quasicategory B] [InnerFibration p]

include hgβ in
/-- **Readings of counits at a position are counits.** -/
theorem isCounitAt_readingFunctor (hq : IsCoCartesianFamily p) (hh : h ≫ g = a ≫ h')
    (hd : MarkedPair.Descends p (positionBase ω β σ₀ r) (positionLift h hω))
    (hd' : MarkedPair.Descends p (positionBase ω' β' σ₀ r) (positionLift h' hω'))
    {m : ((truncation 2).obj (vertexSections ω' β' p σ₀)).HomotopyCategory}
    {d : ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory}
    (f : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).obj m ⟶ d)
    (hf : ∀ v h₀, Function.Bijective fun t : v ⟶ (mapHomotopyCategory ((truncation 2).map
        (MarkedPair.restriction p (toParts ω' σ₀ r) rfl))).obj m =>
      (mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (mapPosition σ₀ g hgω r)
          (mapPosition_base σ₀ g hgω hgβ r)))).map t ≫ eqToHom h₀ ≫
        (mapHomotopyCategory ((truncation 2).map
          (MarkedPair.restriction p (toParts ω σ₀ r) rfl))).map f)
    (z : Operators.Colour (sectionsIndex p (𝟙 B)))
    (hz : z.1 = (readingFunctor h' hω' hβ').obj m)
    (h₀ : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 =
      (readingFunctor h hω hβ).obj
        ((mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).obj m)) :
    IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z
      (eqToHom h₀ ≫ (readingFunctor h hω hβ).map f) := by
  obtain ⟨F, hr, hF, hFe⟩ := exists_positionSections (p := p) h hω hβ
  obtain ⟨F', hr', hF', hFe'⟩ := exists_positionSections (p := p) h' hω' hβ'
  let M := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p
    (mapPosition σ₀ g hgω r) (mapPosition_base σ₀ g hgω hgβ r)))
  let P := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω σ₀ r)
    (rfl : toParts ω σ₀ r ≫ vertexBase ω β σ₀ = _)))
  let P' := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω' σ₀ r)
    (rfl : toParts ω' σ₀ r ≫ vertexBase ω' β' σ₀ = _)))
  let Q := mapHomotopyCategory ((truncation 2).map F)
  let Q' := mapHomotopyCategory ((truncation 2).map F')
  let G := mapHomotopyCategory ((truncation 2).map (sectionsAtPullback (p := p) a))
  let M₀ := mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))
  have hsq : Q' ⋙ G = M ⋙ Q := by
    refine (mapHomotopyCategory_comp _ _).symm.trans
      ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) ?_).trans
        (mapHomotopyCategory_comp _ _))
    exact (MarkedPair.restriction_comp_restrict (mapPosition_base σ₀ g hgω hgβ r) a
      (positionLift_mapPosition h hω g hgω h' hω' hh) hF' hF _
      (by rw [← Category.assoc, sectionsPullback_ι, Category.assoc, whiskerRight_fst]; rfl)
      (Subcomplex.lift_ι _ _)).symm
  have hsqP : P' ⋙ M = M₀ ⋙ P := by
    refine (mapHomotopyCategory_comp _ _).symm.trans
      ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) ?_).trans
        (mapHomotopyCategory_comp _ _))
    rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
    congr 1
    exact mapPosition_toParts σ₀ g hgω r
  have : Q.IsEquivalence := isEquivalence_hoFunctor_map (hFe hd)
  have : Q'.IsEquivalence := isEquivalence_hoFunctor_map (hFe' hd')
  have hb := (bijective_comp_iff_of_square Q' Q M G hsq
    (eqToHom (Functor.congr_obj hsqP m) ≫ P.map f)).2 fun v => hf v _
  let I := mapHomotopyCategory ((truncation 2).map
    (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι)
  have hread : readingFunctor (p := p) h hω hβ = (P ⋙ Q) ⋙ I := by
    rw [readingFunctor, hr, mapHomotopyCategory_comp, mapHomotopyCategory_comp]
  have hread' : readingFunctor (p := p) h' hω' hβ' = (P' ⋙ Q') ⋙ mapHomotopyCategory
      ((truncation 2).map (fibre (coCartesianSectionsProj p (𝟙 B ▷ NFin.{w})) (NFin.pt 1)).ι) := by
    rw [readingFunctor, hr', mapHomotopyCategory_comp, mapHomotopyCategory_comp]
  have h₁ : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 =
      I.obj (G.obj (Q'.obj (P'.obj m))) :=
    (h₀.trans (Functor.congr_obj hread _)).trans (congrArg I.obj ((congrArg Q.obj
      (Functor.congr_obj hsqP m).symm).trans (Functor.congr_obj hsq (P'.obj m)).symm))
  have hc := isCounitAt_of_bijective a hq _ hb z
    (hz.trans (Functor.congr_obj hread' m)) h₁
  have h₂ : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 =
      I.obj (Q.obj (P.obj (M₀.obj m))) := h₀.trans (Functor.congr_obj hread _)
  exact IsCounitAt.of_functor_eq hread f (h' := h₂)
    ((congrArg (fun φ => IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z φ)
      (eqToHom_map_map_conj (h₁ := h₁) (e₁ := Functor.congr_obj hsq (P'.obj m))
        (e₂ := Functor.congr_obj hsqP m) (h₂ := h₂) Q I (P.map f))).mp hc) h₀

omit [Quasicategory B] in
include hgβ in
/-- **Where pullback is an equivalence, readings of counits are invertible.** -/
theorem isIso_readingFunctor_map
    (hd : MarkedPair.Descends p (positionBase ω' β' σ₀ r) (mapPosition σ₀ g hgω r))
    {m : ((truncation 2).obj (vertexSections ω' β' p σ₀)).HomotopyCategory}
    {d : ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory}
    (f : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).obj m ⟶ d)
    (hf : ∀ v h₀, Function.Bijective fun t : v ⟶ (mapHomotopyCategory ((truncation 2).map
        (MarkedPair.restriction p (toParts ω' σ₀ r) rfl))).obj m =>
      (mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (mapPosition σ₀ g hgω r)
          (mapPosition_base σ₀ g hgω hgβ r)))).map t ≫ eqToHom h₀ ≫
        (mapHomotopyCategory ((truncation 2).map
          (MarkedPair.restriction p (toParts ω σ₀ r) rfl))).map f) :
    IsIso ((readingFunctor h hω hβ).map f) := by
  obtain ⟨F, hr, -⟩ := exists_positionSections (p := p) h hω hβ
  let M := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p
    (mapPosition σ₀ g hgω r) (mapPosition_base σ₀ g hgω hgβ r)))
  let P := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω σ₀ r)
    (rfl : toParts ω σ₀ r ≫ vertexBase ω β σ₀ = _)))
  let P' := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω' σ₀ r)
    (rfl : toParts ω' σ₀ r ≫ vertexBase ω' β' σ₀ = _)))
  let M₀ := mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))
  have : M.IsEquivalence := isEquivalence_hoFunctor_map
    ((MarkedPair.descends_iff_isEquivalence (mapPosition_base σ₀ g hgω hgβ r)).1 hd)
  have hsqP : P' ⋙ M = M₀ ⋙ P := by
    refine (mapHomotopyCategory_comp _ _).symm.trans
      ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) ?_).trans
        (mapHomotopyCategory_comp _ _))
    rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
    congr 1
    exact mapPosition_toParts σ₀ g hgω r
  have h₁ : IsIso (eqToHom (Functor.congr_obj hsqP m) ≫ P.map f) :=
    isIso_of_bijective_map_comp M _ fun v => hf v _
  have : IsIso (P.map f) := IsIso.of_isIso_comp_left (eqToHom (Functor.congr_obj hsqP m)) _
  have key : ∀ (R : _ ⥤ _) (_ : readingFunctor (p := p) h hω hβ = R), IsIso (R.map f) →
      IsIso ((readingFunctor (p := p) h hω hβ).map f) := by
    rintro R rfl h'
    exact h'
  refine key ((P ⋙ mapHomotopyCategory ((truncation 2).map F)) ⋙ _)
    (by rw [readingFunctor, hr, mapHomotopyCategory_comp, mapHomotopyCategory_comp]) ?_
  let I := mapHomotopyCategory ((truncation 2).map
    (fibre (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1)).ι)
  have h₂ : IsIso ((P ⋙ mapHomotopyCategory ((truncation 2).map F)).map f) :=
    Functor.map_isIso (mapHomotopyCategory ((truncation 2).map F)) (P.map f)
  exact @Functor.map_isIso _ _ _ _ _ _ I _ h₂

end Reading

end LanglandsTheory.Sections

end
