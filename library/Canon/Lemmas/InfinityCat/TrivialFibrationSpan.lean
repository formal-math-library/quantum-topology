/-
Trivial fibrations as equivalences of infinity-categories, and spans of them.
-/
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Lemmas.Export.Higher.TrivialFibration
import Canon.Lemmas.InfinityCat.BaseChange
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Spans of trivial fibrations

A trivial fibration has a section, two lifts of the same map along it are naturally equivalent,
and functors into it form a trivial fibration again.
So a span `A ⟵ W ⟶ B` of trivial fibrations gives an equivalence `A ⟶ B`, namely a section of
the left leg followed by the right leg.  It commutes up to natural equivalence with every map
of spans that commutes strictly with the legs, and agrees up to natural equivalence with
`g ≫ q` for every section `g` of the left leg `p`.

## Main results

* `SSet.trivialFibrations_ihom_map`: functors into a trivial fibration form one.
* `InfinityCat.areNaturallyEquivalent_of_comp_eq`: lifts along a trivial fibration are unique up
  to natural equivalence.
* `InfinityCat.isEquivalence_spanMap`, `InfinityCat.areNaturallyEquivalent_spanMap_square`,
  `InfinityCat.areNaturallyEquivalent_spanMap`: the equivalence given by a span.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace SSet

variable {X Y : SSet.{u}} {p : X ⟶ Y}

/-- A trivial fibration has a section. -/
theorem exists_section_of_trivialFibrations (hp : trivialFibrations p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  have := hp _ (MorphismProperty.monomorphisms.infer_property ((⊥ : Y.Subcomplex).ι))
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- A chosen section of a trivial fibration. -/
noncomputable def trivialFibrationSection (hp : trivialFibrations p) : Y ⟶ X :=
  (exists_section_of_trivialFibrations hp).choose

/-- The chosen section is a section. -/
@[reassoc (attr := simp)]
theorem trivialFibrationSection_comp (hp : trivialFibrations p) :
    trivialFibrationSection hp ≫ p = 𝟙 Y :=
  (exists_section_of_trivialFibrations hp).choose_spec

/-- The source of a trivial fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_of_trivialFibrations (hp : trivialFibrations p) [Quasicategory Y] :
    Quasicategory X where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ p)
    have := hp _ (MorphismProperty.monomorphisms.infer_property (Λ[n + 2, i].ι))
    have sq : CommSq σ₀ Λ[n + 2, i].ι p τ := ⟨hτ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩

/-- The target of a trivial fibration from a quasicategory is a quasicategory. -/
theorem quasicategory_target_of_trivialFibrations (hp : trivialFibrations p) [Quasicategory X] :
    Quasicategory Y where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ trivialFibrationSection hp)
    exact ⟨τ ≫ p, by rw [← reassoc_of% hτ, trivialFibrationSection_comp, Category.comp_id]⟩

/-- The product of a simplicial set with a monomorphism is a monomorphism. -/
theorem mono_whiskerLeft (K : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (K ◁ i) :=
  have : ∀ Δ, Mono ((K ◁ i).app Δ) := fun Δ => by
    rw [CategoryTheory.mono_iff_injective]
    rintro ⟨k, a⟩ ⟨k', a'⟩ h
    exact Prod.ext (congrArg Prod.fst h :)
      ((CategoryTheory.mono_iff_injective _).1 inferInstance (congrArg Prod.snd h :))
  NatTrans.mono_of_mono_app _

/-- Functors from a simplicial set into a trivial fibration form a trivial fibration. -/
theorem trivialFibrations_ihom_map (hp : trivialFibrations p) (K : SSet.{u}) :
    trivialFibrations ((ihom K).map p) := by
  intro A B i hi
  have : Mono i := hi
  exact ((ihom.adjunction K).hasLiftingProperty_iff i p).1
    (hp _ (mono_whiskerLeft K i))

/-- Trivial fibrations are stable under base change. -/
theorem trivialFibrations_of_isPullback {X' Y' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ Y'}
    {g : Y' ⟶ Y} (sq : IsPullback t p' p g) (hp : trivialFibrations p) : trivialFibrations p' :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq hp

/-- Composites of trivial fibrations are trivial fibrations. -/
theorem trivialFibrations_comp {Z : SSet.{u}} {q : Y ⟶ Z} (hp : trivialFibrations p)
    (hq : trivialFibrations q) : trivialFibrations (p ≫ q) :=
  MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _ hp hq

/-- Isomorphisms are trivial fibrations. -/
theorem trivialFibrations_of_isIso (e : X ⟶ Y) [IsIso e] : trivialFibrations e :=
  MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp e

end SSet

namespace InfinityCat

variable {X Y A B W : SSet.{u}}

/-- Two maps into the source of a trivial fibration with the same image are the ends of an
invertible transformation over the constant one at their image. -/
theorem exists_invertibleTransformation_of_comp_eq {p : X ⟶ Y} (hp : trivialFibrations p)
    {f g : A ⟶ X} (h : f ≫ p = g ≫ p) :
    ∃ H : A ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ p = fst _ _ ≫ f ≫ p ∧
      IsInvertibleTransformation H := by
  obtain ⟨H, h₀, h₁, hH⟩ :=
    Export.exists_interval_homotopy hp Export.coherentIso_x₀_ne_x₁ f g h
  let e : Δ[1] ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have e₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ :=
    (yonedaEquiv_symm_app_zero _).trans coherentIso.hom.src_eq
  have e₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ :=
    (yonedaEquiv_symm_app_one _).trans coherentIso.hom.tgt_eq
  refine ⟨lift (snd A Δ[1] ≫ e) (fst A Δ[1]) ≫ H, ?_, ?_,
    by rw [Category.assoc, hH, lift_snd_assoc], fun k => ?_⟩
  · rw [comp_lift_assoc, ι₀_fst, ← Category.assoc ι₀, ι₀_snd, const_comp, e₀, h₀]
  · rw [comp_lift_assoc, ι₁_fst, ← Category.assoc ι₁, ι₁_snd, const_comp, e₁, h₁]
  · let F : coherentIso.{u} ⟶ X := lift (𝟙 _) (const k) ≫ H
    let I := (coherentIso.invStructHom.{u}).map F
    have hk : lift (const k) (𝟙 Δ[1]) ≫ lift (snd A Δ[1] ≫ e) (fst A Δ[1]) ≫ H = e ≫ F := by
      simp only [F, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.comp_id, Category.id_comp,
        comp_const]
    refine isInvertibleEdge_of_edge_eq (f := coherentIso.hom.map F) ?_
      ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    change F.app _ coherentIso.hom.edge = SSet.yonedaEquiv _
    rw [hk, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Two maps into the source of a trivial fibration with the same image are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_comp_eq {p : X ⟶ Y} (hp : trivialFibrations p)
    {f g : A ⟶ X} (h : f ≫ p = g ≫ p) : AreNaturallyEquivalent f g :=
  let ⟨H, h₀, h₁, _, hi⟩ := exists_invertibleTransformation_of_comp_eq hp h
  ⟨H, h₀, h₁, hi⟩

variable {p : W ⟶ A} {q : W ⟶ B}

/-- The map given by a span whose left leg is a trivial fibration: a section of the left leg
followed by the right leg. -/
noncomputable def spanMap (hp : trivialFibrations p) (q : W ⟶ B) : A ⟶ B :=
  trivialFibrationSection hp ≫ q

/-- A span of trivial fibrations between quasicategories gives an equivalence. -/
theorem isEquivalence_spanMap [Quasicategory A] (hp : trivialFibrations p)
    (hq : trivialFibrations q) : IsEquivalence (spanMap hp q) := by
  have := quasicategory_of_trivialFibrations hp
  refine ⟨inferInstance, quasicategory_target_of_trivialFibrations hq,
    trivialFibrationSection hq ≫ p, ?_, ?_⟩
  · have := ((areNaturallyEquivalent_of_comp_eq hq (f := 𝟙 W) (g := q ≫ trivialFibrationSection hq)
      (by simp)).comp_left (trivialFibrationSection hp)).comp_right p
    simpa [spanMap] using this
  · have := ((areNaturallyEquivalent_of_comp_eq hp (f := p ≫ trivialFibrationSection hp) (g := 𝟙 W)
      (by simp)).comp_left (trivialFibrationSection hq)).comp_right q
    simpa [spanMap] using this

/-- A map of spans that commutes with the legs gives a square of span maps that commutes up to
natural equivalence. -/
theorem areNaturallyEquivalent_spanMap_square {A' B' W' : SSet.{u}} {p' : W' ⟶ A'}
    {q' : W' ⟶ B'} (hp : trivialFibrations p) (hp' : trivialFibrations p') {a : A ⟶ A'}
    {b : B ⟶ B'} {w : W ⟶ W'} (ha : w ≫ p' = p ≫ a) (hb : w ≫ q' = q ≫ b) :
    AreNaturallyEquivalent (spanMap hp q ≫ b) (a ≫ spanMap hp' q') := by
  have := (areNaturallyEquivalent_of_comp_eq hp' (f := trivialFibrationSection hp ≫ w)
    (g := a ≫ trivialFibrationSection hp') (by simp [ha])).comp_right q'
  simpa [spanMap, hb] using this

/-- The span map is naturally equivalent to the right leg after any section of the left leg. -/
theorem areNaturallyEquivalent_spanMap (hp : trivialFibrations p) (g : A ⟶ W)
    (hg : g ≫ p = 𝟙 A) : AreNaturallyEquivalent (spanMap hp q) (g ≫ q) :=
  (areNaturallyEquivalent_of_comp_eq hp (by rw [trivialFibrationSection_comp, hg])).comp_right q

end InfinityCat
