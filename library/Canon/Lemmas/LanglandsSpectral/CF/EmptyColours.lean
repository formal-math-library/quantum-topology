import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsStatement.LanglandsLaws
import Canon.Lemmas.SatakeTheory.HeckeAction.Laws

/-!
# Colours of the module alone, and intertwining from an action

A family on correspondences has one simplex over a chain of tuples without positions, so over the
module alone a crystal on bundles has a unique preimage of its colours under a Satake map.  When
the family with the sources of a Satake map as colours is an action, the conditions on values and
units in being a Langlands functor hold.

## Main results

* `LanglandsSpectral.hom_ext_of_card_eq_zero`: maps over a tuple without positions agree.
* `LanglandsSpectral.existsUnique_moduleVertex_lift`: the lift over the module alone.
* `LanglandsSpectral.hasLanglandsLaws_of_isHeckeAction`: Langlands functors from actions.
-/

universe u w

open CategoryTheory Simplicial Opposite Limits MonoidalCategory AlgebraicGeometry InfinityCat
  DerivedGeometry ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section Family

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- There are no points over the parts of a chain of tuples without positions. -/
theorem isEmpty_partPoints {n : ℕ} {σ : ComposableArrows O n}
    (hσ : ∀ i, (π.obj (σ.obj i)).card = 0) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((partPoints ω σ).obj d) := by
  refine ⟨fun z => ?_⟩
  let x := ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).obj 0
  exact Fin.elim0 (Fin.cast (hσ x.last) x.root)

/-- Two simplices over a chain of tuples without positions are equal. -/
theorem correspondenceSimplex_ext_of_card_eq_zero {d : SimplexCategoryᵒᵖ}
    {x y : CorrespondenceSimplex ω β p d} (h : x.1 = y.1)
    (hσ : ∀ i, (π.obj (x.1.obj i)).card = 0) : x = y :=
  CorrespondenceSimplex.ext ω β p h
    (InfinityCat.hom_ext_of_forall_isEmpty (isEmpty_partPoints hσ) _ _)

/-- Two maps to the family over a tuple without positions are equal. -/
theorem hom_ext_of_card_eq_zero {X : O} (hX : (π.obj X).card = 0)
    {f g : K ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = SSet.const (ComposableArrows.mk₀ X))
    (hg : g ≫ correspondenceFamily.proj ω β p = SSet.const (ComposableArrows.mk₀ X)) :
    f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have h₁ : (correspondenceFamily.proj ω β p).app d (f.app d z) =
      (SSet.const (ComposableArrows.mk₀ X) : K ⟶ nerve O).app d z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf d) z
  have h₂ : (correspondenceFamily.proj ω β p).app d (g.app d z) =
      (SSet.const (ComposableArrows.mk₀ X) : K ⟶ nerve O).app d z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg d) z
  refine correspondenceSimplex_ext_of_card_eq_zero (h₁.trans h₂.symm) fun i => ?_
  rw [show (f.app d z).1 = _ from h₁]
  exact hX

variable (ω β p) in
/-- Over a tuple without positions the family has a vertex. -/
theorem exists_proj_eq_of_card_eq_zero {X : O} (hX : (π.obj X).card = 0) :
    ∃ v : (correspondenceFamily ω β p) _⦋0⦌,
      (correspondenceFamily.proj ω β p).app _ v = ComposableArrows.mk₀ X := by
  have h : ∀ d, IsEmpty ((partPoints ω (ComposableArrows.mk₀ X)).obj d) :=
    isEmpty_partPoints fun _ => hX
  let s : partPoints ω (ComposableArrows.mk₀ X) ⟶ E :=
    { app := fun d => ↾fun z => (h d).elim z
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun z => (h d).elim z }
  exact ⟨⟨ComposableArrows.mk₀ X, s, InfinityCat.hom_ext_of_forall_isEmpty h _ _,
    fun z => (h _).elim z⟩, rfl⟩

end Family

section Langlands

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The module alone has no colour of the factorisation part. -/
theorem card_algebraPart_moduleObject (n : ℕ) :
    (FactorisationOperad.toFinPtd.obj
      (HeckeActionOperad.algebraPart.obj (HeckeActionOperad.moduleObject.{u + 1} n))).card = 0 :=
  rfl

variable (hχ S) in
/-- **The lift over the module alone**: for a map over the operators, the half-twisted crystals
on bundles lift in exactly one way to the family with the sources of the map as colours. -/
theorem existsUnique_moduleVertex_lift
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    ∃! e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex,
      e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫
          (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι := by
  let X₀ := HeckeActionOperad.algebraPart.obj (HeckeActionOperad.moduleObject.{u + 1} 0)
  obtain ⟨v, hv⟩ : ∃ v : (representationFamily X BG) _⦋0⦌,
      (representationFamily.proj X BG).app _ v = ComposableArrows.mk₀ X₀ :=
    exists_proj_eq_of_card_eq_zero _ _ _ (card_algebraPart_moduleObject.{u} 0)
  let a := globalAutomorphicFamily.fromBunSheaves χ hχ ≫
    (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι
  have ha : a ≫ globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X =
      SSet.const (ComposableArrows.mk₀ X₀) := by
    refine ((a ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (globalAutomorphicFamily.fromBunSheaves χ hχ ≫=
      ((reassoc_of% (fibre_ι_comp (globalAutomorphicFamily.proj χ hχ) moduleVertex))
        (nerveMap HeckeActionOperad.algebraPart))).trans (by
          erw [SSet.const_comp, SSet.comp_const]
          rfl)
  have hr : (SSet.const v : (halfTwisted L : SSet.{u + 1}) ⟶ representationFamily X BG) ≫
      representationFamily.proj X BG = SSet.const (ComposableArrows.mk₀ X₀) := by
    rw [SSet.const_comp, hv]
  have hsq : a ≫ globalAutomorphicFamily.keepColours χ hχ = SSet.const v ≫ S := by
    rw [← cancel_mono (automorphicFamily k H X).ι]
    refine hom_ext_of_card_eq_zero (card_algebraPart_moduleObject.{u} 0) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ha)
    · exact (Category.assoc _ _ _).trans ((_ ≫= (Category.assoc _ _ _).trans hS).trans hr)
  let m : (halfTwisted L : SSet.{u + 1}) ⟶ satakeFamily hχ S := pullback.lift a (SSet.const v) hsq
  have hm : m ≫ satakeFamily.proj hχ S = SSet.const moduleVertex := by
    rw [show m ≫ satakeFamily.proj hχ S = a ≫ globalAutomorphicFamily.proj χ hχ from
      pullback.lift_fst_assoc _ _ _ _]
    exact (Category.assoc _ _ _).trans
      ((_ ≫= fibre_ι_comp _ moduleVertex).trans (SSet.comp_const _ _))
  refine ⟨SSet.Subcomplex.lift m (range_le_fibre _ _ _ hm), ?_, fun e' he' => ?_⟩
  · simp only [SSet.Subcomplex.lift_ι_assoc, m, pullback.lift_fst]
    rfl
  · rw [← cancel_mono (fibre (satakeFamily.proj hχ S) moduleVertex).ι, SSet.Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, he', m, pullback.lift_fst]
      rfl
    · simp only [m, pullback.lift_snd]
      refine hom_ext_of_card_eq_zero (card_algebraPart_moduleObject.{u} 0) ?_ hr
      have h := (e' ≫= (fibre_ι_comp (satakeFamily.proj hχ S) moduleVertex))
      have h' := congrArg (· ≫ nerveMap HeckeActionOperad.algebraPart) h
      refine Eq.trans ?_ (h'.trans ?_)
      · have hsnd : pullback.snd _ S ≫ representationFamily.proj X BG =
            satakeFamily.proj hχ S ≫ nerveMap HeckeActionOperad.algebraPart :=
          (pullback.snd _ S ≫= hS.symm).trans ((Category.assoc _ _ _).symm.trans
            ((pullback.condition.symm =≫ _).trans ((Category.assoc _ _ _).trans
              ((pullback.fst _ S ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans
                (Category.assoc _ _ _).symm))))
        refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
        refine (e' ≫= ((fibre _ moduleVertex).ι ≫= hsnd)).trans ?_
        simp only [Category.assoc]
      · erw [SSet.comp_const, SSet.const_comp]
        rfl

/-- An action has values of every operation. -/
theorem hasActionValues_of_isCoCartesianFibration {A : SSet.{u + 1}}
    {q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q) :
    HasActionValues q := fun x f _ _ hf _ => by
  obtain ⟨e, h₁, h₂, h₃⟩ := hq.2 x f hf
  exact ⟨e, h₁, h₂, (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq e).1 h₃⟩

/-- **Langlands functors from actions**: when the family with the sources of the Satake map as
colours is an action with the trivial representations as units, a map of families that keeps
colours and scalars, with the coefficient as its sections, makes `c` a Langlands functor. -/
theorem hasLanglandsLaws_of_isHeckeAction
    (hact : IsHeckeAction (satakeFamily.proj hχ S) (representationFamily.proj X BG)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    {Φ : satakeFamily hχ S ⟶ spectralFamily X BG}
    {e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}
    (he : e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι)
    (hΦ : IsHeckeMap (satakeFamily.proj hχ S) (spectralFamily.proj X BG) Φ)
    (hcolours : Φ ≫ spectralFamily.keepColours X BG = pullback.snd _ S)
    (hscalars : Φ ≫ spectralFamily.keepScalars X BG =
      pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ)
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ hΦ.proj moduleVertex)
      (c ≫ spectralFamily.fromSheaves X BG))
    (hsec : HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
      (spectralFamily.keepScalars X BG) (satakeFamily.proj hχ S)
      (pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
      (pointFamily.fromComplexes k) coeff) :
    HasLanglandsLaws η S coeff c :=
  have := (isCoCartesianFibration_representationFamily X BG).1
  ⟨χ, hχ, Φ, e, ⟨hΦ, hcolours ▸ CatTransfer.areNaturallyEquivalentOver_rfl _, hscalars,
    hasActionValues_of_isCoCartesianFibration hact.isCoCartesianFibration, hact.unit, he, hc⟩, hsec⟩

end Langlands

end LanglandsSpectral
