import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.FibreAdjoints
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.SectionClasses
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.SummandClasses

/-!
# Counits of pullback at the positions of a tuple

An edge of the fibre over a tuple from a pulled-back object, through which every arrow from a
pulled-back object factors once in the homotopy category, is at every position of the tuple an
arrow of sections with the same property.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4; Lurie,
*Higher algebra*, Proposition 7.3.2.6.

## Main definitions and results

* `LanglandsTheory.Sections.bijective_comp_iff_of_square`: counits across equivalences.
* `LanglandsTheory.Sections.stepClass`: the arrow between the values at the two middle levels.
* `LanglandsTheory.Sections.bijective_sections_of_fibre`: the counits on sections over the tuple.
* `LanglandsTheory.Sections.bijective_position_of_sections`: the counits at the positions.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk mapHomotopyCategory)
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

/-- **Counits across a square of equivalences**: an arrow from an image has unique factorisations
exactly when its image in the equivalent categories has. -/
theorem bijective_comp_iff_of_square {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] (T : C ⥤ C') (T' : D ⥤ D') [T.IsEquivalence] [T'.Full]
    [T'.Faithful] (M : C ⥤ D) (Φ : C' ⥤ D') (hsq : T ⋙ Φ = M ⋙ T') {m : C} {d : D}
    (e : M.obj m ⟶ d) :
    (∀ v', Function.Bijective fun t : v' ⟶ T.obj m =>
        Φ.map t ≫ eqToHom (Functor.congr_obj hsq m) ≫ T'.map e) ↔
      ∀ v, Function.Bijective fun t : v ⟶ m => M.map t ≫ e := by
  have key : ∀ v : C, (Function.Bijective fun t : T.obj v ⟶ T.obj m =>
      Φ.map t ≫ eqToHom (Functor.congr_obj hsq m) ≫ T'.map e) ↔
        Function.Bijective fun t : v ⟶ m => M.map t ≫ e := fun v => by
    rw [← Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective v m)]
    have h : ((fun t : T.obj v ⟶ T.obj m => Φ.map t ≫ eqToHom (Functor.congr_obj hsq m) ≫
        T'.map e) ∘ T.map) = (fun a => eqToHom (Functor.congr_obj hsq v) ≫ a) ∘ T'.map ∘
          fun t : v ⟶ m => M.map t ≫ e := funext fun t => by
      simp only [Function.comp_apply]
      rw [← Functor.comp_map T Φ, Functor.congr_hom hsq t]
      simp
    rw [h, Function.Bijective.of_comp_iff' ⟨fun a b h => (cancel_epi _).1 h,
        fun s => ⟨eqToHom (Functor.congr_obj hsq v).symm ≫ s, by simp⟩⟩,
      Function.Bijective.of_comp_iff'
        ((Functor.FullyFaithful.ofFullyFaithful T').map_bijective _ _)]
  refine ⟨fun h v => (key v).1 (h _), fun h v' => ?_⟩
  let i := T.objObjPreimageIso v'
  have := (key (T.objPreimage v')).2 (h _)
  refine ⟨fun a b hab => (cancel_epi i.hom).1 (this.1 ?_), fun s => ?_⟩
  · simpa using congrArg (Φ.map i.hom ≫ ·) hab
  · obtain ⟨t, ht⟩ := this.2 (Φ.map i.hom ≫ s)
    exact ⟨i.inv ≫ t, by simp [ht, ← Φ.map_comp_assoc]⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0} (g : W' ⟶ W) (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β')

/-- Points placed along triples are mapped to placed points. -/
theorem map_insertParts {m n : ℕ} (F : Fin (m + 1) →o LevelTriple n) :
    partPoints.map g hω (constantChain σ₀ 0) ▷ _ ≫ insertParts ω σ₀ F =
      insertParts ω' σ₀ F ≫ partPoints.map g hω (constantChain σ₀ n) := by
  refine pullback.hom_ext ?_ ?_
  · simp only [insertParts, partPoints.map, Category.assoc, pullback.lift_fst,
      ← comp_whiskerRight_assoc]
  · simp only [insertParts, partPoints.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, whiskerRight_fst_assoc]

/-- The values of a pulled-back section are restricted values. -/
theorem valueSimplex_pullbackSections {m n : ℕ} {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    (F : Fin (m + 1) →o LevelTriple n) :
    valueSimplex ω β p σ₀ hs F ≫ pullbackSections p σ₀ g hω hβ =
      valueSimplex ω' β' p σ₀ (hs.comp_map p g hω hβ) F := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [whiskerLeft_valueSimplex, MarkedPair.whiskerLeft_restrict_sectionFamily
    (MarkedPair.restriction_family _ _)]
  rw [whiskerLeft_valueSimplex, ← Category.assoc, map_insertParts, Category.assoc]

/-- An object of the fibre over a tuple has one section over the tuple above it. -/
theorem toFibre_injective {v v' : (vertexSections ω β p σ₀) _⦋0⦌}
    (h : (toFibre ω β p σ₀).app _ v = (toFibre ω β p σ₀).app _ v') : v = v' := by
  obtain ⟨s, hs, e⟩ := exists_sectionSimplex_eq ((toFibre ω β p σ₀).app _ v)
  exact (eq_valueVertex hs e.symm).trans (eq_valueVertex hs (h.symm.trans e.symm)).symm

variable {s : partPoints ω' (constantChain σ₀ 1) ⟶ E}
  (hs : IsCorrespondenceSection ω' β' p (constantChain σ₀ 1) s)

/-- A pulled-back source of a section is a pulled-back value. -/
theorem exists_pullbackSections_eq {z : (tupleFibre ω β p σ₀) _⦋0⦌}
    (h : (fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)).app _ z =
      (toFibre ω' β' p σ₀).app _ (valueVertex hs (mkTriple 0 0 0))) :
    ∃ m, (toFibre ω β p σ₀).app _ m = z ∧
      (pullbackSections p σ₀ g hω hβ).app _ m = valueVertex hs (mkTriple 0 0 0) := by
  obtain ⟨m, rfl⟩ := exists_toFibre_eq z
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toFibre_fibreMap p σ₀ g hω hβ) (op ⦋0⦌)) m
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, h] at e
  exact ⟨m, rfl, toFibre_injective e.symm⟩

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- **The arrow between the values at the two middle levels** of a section over a constant chain of
one step. -/
def stepClass : (valueFunctor hs).obj (mkTriple (n := 1) 0 0 0 ⟨by decide, by decide⟩) ⟶
    (valueFunctor hs).obj (mkTriple (n := 1) 1 1 1 ⟨by decide, by decide⟩) :=
  have := isIso_valueFunctor_map hs
    (homOfLE (show mkTriple (n := 1) 0 0 1 ⟨by decide, by decide⟩ ≤ mkTriple (n := 1) 0 0 0 ⟨by decide, by decide⟩ by decide)) rfl
  inv ((valueFunctor hs).map
      (homOfLE (show mkTriple (n := 1) 0 0 1 ⟨by decide, by decide⟩ ≤ mkTriple (n := 1) 0 0 0 ⟨by decide, by decide⟩ by decide))) ≫
    (valueFunctor hs).map (homOfLE (show mkTriple (n := 1) 0 0 1 ⟨by decide, by decide⟩ ≤ mkTriple (n := 1) 1 1 1 ⟨by decide, by decide⟩ by decide))

/-- The class of the edge of the section is the image of that arrow. -/
theorem toFibre_map_stepClass [Quasicategory (tupleFibre ω' β' p σ₀)] :
    (mapHomotopyCategory ((truncation 2).map (toFibre ω' β' p σ₀))).map (stepClass hs) =
      HomotopyCategory.homMk (sectionEdge hs).toTruncated := by
  have := isIso_valueFunctor_map hs
    (homOfLE (show mkTriple (n := 1) 0 0 1 ≤ mkTriple (n := 1) 0 0 0 by decide)) rfl
  let T := mapHomotopyCategory ((truncation 2).map (toFibre ω' β' p σ₀))
  let F := valueFunctor hs
  refine (cancel_epi (T.map (F.map
    (homOfLE (show mkTriple (n := 1) 0 0 1 ≤ mkTriple (n := 1) 0 0 0 by decide))))).1 ?_
  refine (T.map_comp _ _).symm.trans ((congrArg T.map (IsIso.hom_inv_id_assoc _ _)).trans ?_)
  refine Eq.trans ?_ (toFibre_map_valueFunctor_comp hs).symm
  exact ((congrArg T.map (F.map_comp
    (homOfLE (show mkTriple (n := 1) 0 0 1 ≤ mkTriple (n := 1) 0 1 1 by decide))
    (homOfLE (show mkTriple (n := 1) 0 1 1 ≤ mkTriple (n := 1) 1 1 1 by decide)))).trans (T.map_comp _ _))

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- A counit on sections over the tuple is one at every position. -/
theorem bijective_position_of_sections {m : ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory}
    {d : ((truncation 2).obj (vertexSections ω' β' p σ₀)).HomotopyCategory}
    (e : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))).obj m ⟶ d)
    (he : ∀ v, Function.Bijective fun t : v ⟶ m =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))).map t ≫ e)
    (r : Fin (π.obj (σ₀.obj 0)).card)
    (v : ((truncation 2).obj
      (MarkedPair.sectionsOver p (positionBase ω β σ₀ r))).HomotopyCategory) (h : _ = _) :
    Function.Bijective fun t : v ⟶ (mapHomotopyCategory ((truncation 2).map
        (MarkedPair.restriction p (toParts ω σ₀ r) rfl))).obj m =>
      (mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (mapPosition σ₀ g hω r)
          (mapPosition_base σ₀ g hω hβ r)))).map t ≫ eqToHom h ≫
        (mapHomotopyCategory ((truncation 2).map
          (MarkedPair.restriction p (toParts ω' σ₀ r) rfl))).map e := by
  let M := mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))
  let N := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map
    (MarkedPair.restriction p (toParts ω σ₀ i) (rfl : toParts ω σ₀ i ≫ vertexBase ω β σ₀ = _)))
  let N' := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map
    (MarkedPair.restriction p (toParts ω' σ₀ i) (rfl : toParts ω' σ₀ i ≫ vertexBase ω' β' σ₀ = _)))
  let Mi := fun i => mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p
    (mapPosition σ₀ g hω i) (mapPosition_base σ₀ g hω hβ i)))
  have : N.IsEquivalence := isEquivalence_pi'_restriction _ (toParts_bijective ω σ₀)
  have : N'.IsEquivalence := isEquivalence_pi'_restriction _ (toParts_bijective ω' σ₀)
  have hsqN : N ⋙ Functor.pi Mi = M ⋙ N' := Functor.pi_ext _ _ fun i => by
    refine (mapHomotopyCategory_comp (MarkedPair.restriction p (toParts ω σ₀ i) rfl)
      (MarkedPair.restriction p (mapPosition σ₀ g hω i) (mapPosition_base σ₀ g hω hβ i))).symm.trans
      ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) ?_).trans
        (mapHomotopyCategory_comp _ _))
    rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
    congr 1
    exact mapPosition_toParts σ₀ g hω i
  have hpi := (bijective_comp_iff_of_square N N' M (Functor.pi Mi) hsqN e).2 he
  have hr := bijective_comp_of_pi Mi (z := N.obj m) (d := N'.obj d)
    (fun i => (eqToHom (Functor.congr_obj hsqN m) ≫ N'.map e) i) hpi r v
  simp only [Pi.comp_apply, N', Mi, Functor.pi'_map, Functor.eqToHom_proj] at hr
  exact hr

variable [Quasicategory (tupleFibre ω β p σ₀)] [Quasicategory (tupleFibre ω' β' p σ₀)]

/-- **The counit on sections**: if every arrow from a pulled-back object of the fibre factors once
through the edge of a section, the same holds for the sections over the tuple. -/
theorem bijective_sections_of_fibre (hp : IsCoCartesianFibration p)
    (m : (vertexSections ω β p σ₀) _⦋0⦌)
    (hbij : ∀ (x : ((truncation 2).obj (tupleFibre ω β p σ₀)).HomotopyCategory) h,
      Function.Bijective fun t : x ⟶ HomotopyCategory.mk ((toFibre ω β p σ₀).app _ m) =>
        (mapHomotopyCategory ((truncation 2).map (fibreMap (correspondenceFamily.pullback p g hω hβ)
          (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)))).map t ≫
          eqToHom h ≫ HomotopyCategory.homMk (sectionEdge hs).toTruncated)
    (h : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))).obj
      (HomotopyCategory.mk m) = (valueFunctor hs).obj (mkTriple 0 0 0))
    (v : ((truncation 2).obj (vertexSections ω β p σ₀)).HomotopyCategory) :
    Function.Bijective fun t : v ⟶ HomotopyCategory.mk m =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))).map t ≫
        eqToHom h ≫ stepClass hs := by
  let T := mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))
  let T' := mapHomotopyCategory ((truncation 2).map (toFibre ω' β' p σ₀))
  let M := mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))
  let Φ := mapHomotopyCategory ((truncation 2).map (fibreMap
    (correspondenceFamily.pullback p g hω hβ)
    (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)))
  have hT : T.IsEquivalence := isEquivalence_hoFunctor_map
    (LevelFibre.isEquivalence_toFibre ω β p σ₀ hp)
  have hT' : T'.IsEquivalence := isEquivalence_hoFunctor_map
    (LevelFibre.isEquivalence_toFibre ω' β' p σ₀ hp)
  have hsq : T ⋙ Φ = M ⋙ T' := (mapHomotopyCategory_comp _ _).symm.trans
    ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f))
      (toFibre_fibreMap p σ₀ g hω hβ)).trans (mapHomotopyCategory_comp _ _))
  refine (bijective_comp_iff_of_square T T' M Φ hsq (eqToHom h ≫ stepClass hs)).1 (fun x => ?_) v
  have e : eqToHom (Functor.congr_obj hsq (HomotopyCategory.mk m)) ≫
      T'.map (eqToHom h ≫ stepClass hs) =
        eqToHom ((Functor.congr_obj hsq _).trans (congrArg T'.obj h)) ≫
          HomotopyCategory.homMk (sectionEdge hs).toTruncated := by
    refine (congrArg (eqToHom _ ≫ ·) ((T'.map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (eqToHom_map T' h) (toFibre_map_stepClass hs)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))
  exact (congrArg Function.Bijective (funext fun t => congrArg (Φ.map t ≫ ·) e)).mpr (hbij x _)

end LanglandsTheory.Sections

end
