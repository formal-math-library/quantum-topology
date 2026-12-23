import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges
import Canon.Lemmas.InfinityCat.Straightening.MarkedMapping
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence

/-!
# Equivalences of mapping complexes over a base

Let `q` be a coCartesian fibration.  Two maps to the complex of maps over the base that preserve
marked edges are homotopic as soon as the families that they classify are naturally equivalent over
the base.  So composition with equivalences over the base is a weak equivalence of these mapping
complexes.  Maps to a base change of `q` are maps to `q`.

## Main results

* `FurtherNotions.homotopyClass_mk_eq_of_areNaturallyEquivalentOver`
* `FurtherNotions.isWeakEquivalence_mapMarkedConj`
* `FurtherNotions.exists_iso_mapMarked_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat InfinityCat.CatTransfer InfinityCat.Straightening

namespace FurtherNotions

variable {P P' Y Y' S Z : SSet.{u}} {b : P ⟶ S} {b' : P' ⟶ S} {q : Y ⟶ S} {q' : Y' ⟶ S}
  {M : Set (P _⦋1⦌)} {M' : Set (P' _⦋1⦌)}

/-- Maps to a mapping complex are homotopic when their families are naturally equivalent over the
base. -/
theorem homotopyClass_mk_eq_of_areNaturallyEquivalentOver (hq : IsCoCartesianFibration q)
    {z z' : Z ⟶ (mapMarked b M q : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (P ◁ z ≫ mapMarked.ev b q M)
      (P ◁ z' ≫ mapMarked.ev b q M)) :
    HomotopyClass.mk z = HomotopyClass.mk z' := by
  obtain ⟨H, hH, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  have hM : PreservesMarked M q ((α_ P Z Δ[1]).inv ≫ H) := fun e he => by
    refine hH.isCoCartesianEdge_app hq (e.1, e.2.1) ?_ e.2.2
    rw [h₀]
    exact mapMarked.ev_preserves M (e.1, z.app _ e.2.1) he
  refine HomotopyClass.mk_eq_of_homotopy
    { h := mapMarked.curry b q M ((α_ P Z Δ[1]).inv ≫ H) (by
        rw [Category.assoc, hH.comp_eq, Category.assoc, mapMarked.ev_comp,
          whiskerLeft_fst_assoc]
        rfl) hM
      h₀ := mapMarked.hom_ext ?_
      h₁ := mapMarked.hom_ext ?_
      rel := ?_ }
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, mapMarked.whiskerLeft_curry_ev]
    exact h₀
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, mapMarked.whiskerLeft_curry_ev]
    exact h₁
  · ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Composition on both sides with maps over the base. -/
noncomputable def mapMarkedConj (a : P' ⟶ P) (ha : a ≫ b = b') (haM : ∀ e ∈ M', a.app _ e ∈ M)
    (c : Y ⟶ Y') (hc : c ≫ q' = q)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (c.app _ e)) :
    (mapMarked b M q : SSet.{u}) ⟶ mapMarked b' M' q' :=
  mapMarked.curry b' q' M' (a ▷ _ ≫ mapMarked.ev b q M ≫ c)
    (by rw [Category.assoc, Category.assoc, hc, mapMarked.ev_comp, whiskerRight_fst_assoc, ha])
    (fun e he => hcc _ (((mapMarked.ev_preserves M).whiskerRight a haM) e he))

/-- The family of maps that composition on both sides classifies. -/
theorem whiskerLeft_mapMarkedConj_ev (a : P' ⟶ P) (ha : a ≫ b = b')
    (haM : ∀ e ∈ M', a.app _ e ∈ M) (c : Y ⟶ Y') (hc : c ≫ q' = q)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (c.app _ e)) :
    P' ◁ mapMarkedConj a ha haM c hc hcc ≫ mapMarked.ev b' q' M' =
      a ▷ _ ≫ mapMarked.ev b q M ≫ c :=
  mapMarked.whiskerLeft_curry_ev _ _ _ _

/-- Composition with maps over the base and then with inverses of them is homotopic to the
identity. -/
theorem homotopyClass_mk_mapMarkedConj (hq : IsCoCartesianFibration q) {a : P' ⟶ P}
    (ha : a ≫ b = b') (haM : ∀ e ∈ M', a.app _ e ∈ M) {c : Y ⟶ Y'} (hc : c ≫ q' = q)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (c.app _ e)) {a' : P ⟶ P'}
    (ha' : a' ≫ b' = b) (haM' : ∀ e ∈ M, a'.app _ e ∈ M') {c' : Y' ⟶ Y} (hc' : c' ≫ q = q')
    (hcc' : ∀ e, IsCoCartesianEdge q' e → IsCoCartesianEdge q (c'.app _ e))
    (hP : AreNaturallyEquivalentOver b (a' ≫ a) (𝟙 P))
    (hY : AreNaturallyEquivalentOver q (c ≫ c') (𝟙 Y)) :
    HomotopyClass.mk (mapMarkedConj a ha haM c hc hcc ≫ mapMarkedConj a' ha' haM' c' hc' hcc') =
      HomotopyClass.mk (𝟙 _) := by
  have := hq.1
  refine homotopyClass_mk_eq_of_areNaturallyEquivalentOver hq ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_mapMarkedConj_ev,
    whisker_exchange_assoc, reassoc_of% (whiskerLeft_mapMarkedConj_ev a ha haM c hc hcc),
    ← comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine areNaturallyEquivalentOver_trans hq (hP.whiskerRight_comp (mapMarked.ev b q M ≫ c ≫ c')
    (fst _ _) ?_) ?_
  · rw [Category.assoc, Category.assoc, hc', hc, mapMarked.ev_comp, whiskerRight_fst]
  · rw [id_whiskerRight, Category.id_comp]
    have h := areNaturallyEquivalentOver_comp_left (mapMarked.ev b q M) hY
    rwa [Category.comp_id] at h

/-- **Composition with equivalences over the base is a weak equivalence** of mapping complexes. -/
theorem isWeakEquivalence_mapMarkedConj (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration q') {a : P' ⟶ P} (ha : a ≫ b = b')
    (haM : ∀ e ∈ M', a.app _ e ∈ M) {c : Y ⟶ Y'} (hc : c ≫ q' = q)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (c.app _ e)) {a' : P ⟶ P'}
    (ha' : a' ≫ b' = b) (haM' : ∀ e ∈ M, a'.app _ e ∈ M') {c' : Y' ⟶ Y} (hc' : c' ≫ q = q')
    (hcc' : ∀ e, IsCoCartesianEdge q' e → IsCoCartesianEdge q (c'.app _ e))
    (hP : AreNaturallyEquivalentOver b (a' ≫ a) (𝟙 P))
    (hP' : AreNaturallyEquivalentOver b' (a ≫ a') (𝟙 P'))
    (hY : AreNaturallyEquivalentOver q (c ≫ c') (𝟙 Y))
    (hY' : AreNaturallyEquivalentOver q' (c' ≫ c) (𝟙 Y')) :
    HigherCat.IsWeakEquivalence (mapMarkedConj a ha haM c hc hcc) :=
  isWeakEquivalence_of_homotopyInverse _ (mapMarkedConj a' ha' haM' c' hc' hcc')
    (homotopyClass_mk_mapMarkedConj hq ha haM hc hcc ha' haM' hc' hcc' hP hY)
    (homotopyClass_mk_mapMarkedConj hq' ha' haM' hc' hcc' ha haM hc hcc hP' hY')

/-- **Maps to a base change are maps to the fibration**, over the composite with the map of
bases. -/
theorem exists_iso_mapMarked_of_isPullback {X T : SSet.{u}} {p : X ⟶ T} {t : Y ⟶ X} {f : S ⟶ T}
    (sq : IsPullback t q p f) (hp : IsCoCartesianFibration p) (b : P ⟶ S) (M : Set (P _⦋1⦌)) :
    Nonempty ((mapMarked b M q : SSet.{u}) ≅ mapMarked (b ≫ f) M p) := by
  have h₁ : (mapMarked.ev b q M ≫ t) ≫ p = fst _ _ ≫ b ≫ f := by
    rw [Category.assoc, sq.w, reassoc_of% (mapMarked.ev_comp (b := b) (q := q) M)]
  have h₂ : PreservesMarked M p (mapMarked.ev b q M ≫ t) := fun e he =>
    (isCoCartesianEdge_app_iff_of_isPullback hp sq _).2 (mapMarked.ev_preserves M e he)
  have h₃ : mapMarked.ev (b ≫ f) p M ≫ p = (fst _ _ ≫ b) ≫ f := by
    rw [mapMarked.ev_comp, Category.assoc]
  obtain ⟨g, hg, hg'⟩ : ∃ g, g ≫ t = mapMarked.ev (b ≫ f) p M ∧ g ≫ q = fst _ _ ≫ b :=
    ⟨sq.lift _ _ h₃, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have h₄ : PreservesMarked M q g := fun e he =>
    (isCoCartesianEdge_app_iff_of_isPullback hp sq _).1 (by
      rw [← NatTrans.comp_app_apply, hg]
      exact mapMarked.ev_preserves M e he)
  have e₁ := mapMarked.whiskerLeft_curry_ev M _ h₁ h₂
  have e₂ := mapMarked.whiskerLeft_curry_ev M _ hg' h₄
  refine ⟨⟨mapMarked.curry _ p M _ h₁ h₂, mapMarked.curry b q M g hg' h₄,
    mapMarked.hom_ext (sq.hom_ext ?_ ?_), mapMarked.hom_ext ?_⟩⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, e₂, Category.assoc, hg, e₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, mapMarked.ev_comp, whiskerLeft_fst_assoc,
      whiskerLeft_fst_assoc]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, e₁, reassoc_of% e₂, hg,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

end FurtherNotions
