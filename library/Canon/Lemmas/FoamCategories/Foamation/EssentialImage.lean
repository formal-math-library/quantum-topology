/-
A foamation reaches every summand of a sum of webs between weights with enough room.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.HomogeneousLift
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram
import Canon.Lemmas.FoamCategories.Invariance.WebTerms
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.KacMoody.Peeling.EssentialImage
import Canon.Lemmas.KacMoody.Peeling.Generation

/-!
# The essential image of a foamation

Between weights with enough room every web is a retract of a ladder, and all foams between webs come
from diagrams between the words of the ladders. Over a field the endomorphisms of summands of words
are algebraic, so that a foamation reaches all summands of sums of webs.

* `Supplements.exists_retracts_of_words`: the retracts.
* `Supplements.exists_iso_completedFunctor_obj`: the essential image.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KacMoody
  Idempotents FoamCat FoamCat.FoamHomogeneous

namespace Supplements

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- Every 2-morphism between two shifted webs is a homogeneous foam. -/
theorem exists_eq_foamMatrix {a b : NFoam k n} {w w' : List WebStep} {s s' : ℤ}
    (h : LeadsTo a b w) (h' : LeadsTo a b w') (η : webSum a b w s ⟶ webSum a b w' s') :
    ∃ ρ ∈ foamCells k n (eraseObject (underObj a)) w w', IsDeg ρ (s - s') ∧
      η = foamMatrix ρ (webSum a b w s) (webSum a b w' s') := by
  revert η
  rw [webSum_of_leadsTo s h, webSum_of_leadsTo s' h']
  intro η
  obtain ⟨ρ, hρ, e⟩ := FoamTwoCategory.exists_foam (η PUnit.unit PUnit.unit).1
  have hd : FoamTwoCategory.foam _ _ ρ ∈ Grading.deg _ _ (s - s') :=
    e ▸ (η PUnit.unit PUnit.unit).2
  refine ⟨proj k FoamGen.degree (s - s') ρ, proj_mem_cells _ hρ _,
    ⟨proj_mem_homogeneousPart hρ _⟩, matrix_ext_of_index fun p q => ?_⟩
  cases p
  cases q
  rw [foamMatrix_oneSum_apply (proj_mem_homogeneousPart hρ _), e]
  exact (FoamTwoCategory.foam_eq_foam_iff hρ (proj_mem_cells _ hρ _)).2
    (sub_proj_mem_ideal_of_mem_deg hρ hd)

/-- Every object of the completed category of webs is a summand of a sum of shifted webs. -/
theorem isSumRetract_webSum {a b : FormalSums (Shifted (NFoamDiagrams k n))}
    (X : Karoubi (a ⟶ b)) :
    IsSumRetract (fun j : {w : List WebStep // LeadsTo a b w} × ℤ =>
      (toKaroubi (a ⟶ b)).obj (webSum a b j.1 j.2)) X := by
  refine IsSumRetract.mono (fun f => ?_) (isSumRetract_completion (a := a.as) (b := b.as) X)
  by_cases hf : LeadsTo a b (FoamTwoCategory.word f.1)
  · have e : (toKaroubi (a ⟶ b)).obj (webSum a b (FoamTwoCategory.word f.1) f.2) =
        (completion a.as b.as).obj f := by
      rw [webSum_of_leadsTo f.2 hf]
      rfl
    rw [← e]
    exact IsSumRetract.of_mem (fun j : {w : List WebStep // LeadsTo a b w} × ℤ =>
      (toKaroubi (a ⟶ b)).obj (webSum a b j.1 j.2)) (⟨_, hf⟩, f.2)
  · have h0 : IsZero f.1 := FoamTwoCategory.isZero_of_wordAct
      ((FoamTwoCategory.wordAct_word f.1).elim (fun h => by_contra fun h' => hf ⟨h, h ▸ h'⟩) id)
    have h1 : 𝟙 f = 0 := Subtype.ext (h0.eq_of_src _ _)
    refine ⟨PEmpty, inferInstance, PEmpty.elim, nofun, nofun, ?_⟩
    rw [← (completion a.as b.as).map_id, h1, Functor.map_zero]
    rfl

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} {s t : List ℕ}

/-- **Webs as retracts of ladders.** Between the images of weights with enough room, each shifted
web is a retract of the image of a shifted word, and all 2-morphisms between webs come from
2-morphisms between the words. -/
theorem exists_retracts_of_words (hΦ : IsFoamation n Φ) (hs : FitLabels n m s)
    (ht : FitLabels n m t) :
    let a := Φ.obj (glWeight k (spreadWeight m s))
    let b := Φ.obj (glWeight k (spreadWeight m t))
    ∃ (Z : {w : List WebStep // LeadsTo a b w} × ℤ →
        (glWeight k (spreadWeight m s) ⟶ glWeight k (spreadWeight m t)))
      (i : ∀ j, webSum a b j.1 j.2 ⟶ Φ.map (Z j)) (p : ∀ j, Φ.map (Z j) ⟶ webSum a b j.1 j.2),
      (∀ j, i j ≫ p j = 𝟙 _) ∧ ∀ j l (η : webSum a b j.1 j.2 ⟶ webSum a b l.1 l.2),
        ∃ f, Φ.map₂ f = p j ≫ η ≫ i l := by
  intro a b
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  have ha : eraseObject (underObj a) = some s := hι.eraseObject_obj.trans hs.weightLabels_eq
  have hb : eraseObject (underObj b) = some t := hι.eraseObject_obj.trans ht.weightLabels_eq
  have hw (w : {w : List WebStep // LeadsTo a b w}) :
      wordAct (webAct n) w.1 (some s) = some t := by
    have := w.2.1
    rwa [ha, hb] at this
  have hx (w : {w : List WebStep // LeadsTo a b w}) :
      wordAct (act (glRoot m)) (webLift k n m w.1 s).word (spreadWeight m s) = spreadWeight m t :=
    (isWordLift_webLift (k := k) hs (hw w)).2.act
  choose d hd using fun w => exists_isDeg_incl (k := k) hs (hw w)
  choose v hv dv hr hF using fun w =>
    exists_homogeneous_lift (k := k) hs (hw w) (d := -d w) (by rw [neg_neg]; exact hd w)
  have hu (w : {w : List WebStep // LeadsTo a b w}) := (webLift_spec (k := k) hs (hw w)).1
  rw [← ha] at hu hv hr hF
  let T (j : {w : List WebStep // LeadsTo a b w} × ℤ) : ℤ := j.2 - d j.1
  have du (j : {w : List WebStep // LeadsTo a b w} × ℤ) :
      (webLift k n m j.1.1 s).incl ∈ PreCell.homogeneousPart k FoamGen.degree (j.2 - T j) := by
    rw [sub_sub_cancel]
    exact (hd j.1).mem
  have dv' (j : {w : List WebStep // LeadsTo a b w} × ℤ) :
      v j.1 ∈ PreCell.homogeneousPart k FoamGen.degree (T j - j.2) := by
    rw [sub_sub_cancel_left]
    exact (dv j.1).mem
  refine ⟨fun j => glWord k (webLift k n m j.1.1 s).word _ _ (hx j.1) (T j),
    fun j => foamMatrix (webLift k n m j.1.1 s).incl _ _ ≫ (ι _ _ _ (hx j.1) (T j)).inv,
    fun j => (ι _ _ _ (hx j.1) (T j)).hom ≫ foamMatrix (v j.1) _ _, fun j => ?_, fun j l η => ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, foamMatrix_comp (hu j.1) (du j) (hv j.1) (dv' j),
      ← foamMatrix_one]
    exact foamMatrix_eq_of_foamEq (mul_mem_cells (hu j.1) (hv j.1)) (one_mem_cells _ _)
      (by rw [← sub_add_sub_cancel j.2 (T j) j.2]; exact mul_mem_homogeneousPart (du j) (dv' j))
      (one_mem_homogeneousPart_sub _) (hr j.1)
  · obtain ⟨ρ, hρ, dρ, rfl⟩ := exists_eq_foamMatrix j.1.2 l.1.2 η
    obtain ⟨γ, hγ, dγ, e⟩ := hF j.1 (by rw [ha]; exact hw l.1) hρ dρ (hd l.1)
    have dγ' : γ ∈ PreCell.homogeneousPart k (glDegree m) (T j - T l) := by
      rwa [show T j - T l = -d j.1 + (j.2 - l.2 + d l.1) by
        change j.2 - d j.1 - (l.2 - d l.1) = _
        ring]
    refine ⟨glMatrix γ _ _, ?_⟩
    obtain ⟨hc, hd', he⟩ := isImage_diagramFoam hι (hx j.1) (hx l.1) hγ dγ'
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at he
    have hm := foamMatrix_comp (b := b) hρ dρ.mem (hu l.1) (du l)
    have hm' := foamMatrix_comp (b := b) (hv j.1) (dv' j) (mul_mem_cells hρ (hu l.1))
      (by rw [← sub_add_sub_cancel j.2 l.2 (T l)]; exact mul_mem_homogeneousPart dρ.mem (du l))
    dsimp only
    rw [he, reassoc_of% hm, Category.assoc, Category.assoc, reassoc_of% hm']
    refine congrArg ((ι _ _ _ (hx j.1) (T j)).hom ≫ · ≫ (ι _ _ _ (hx l.1) (T l)).inv) ?_
    refine foamMatrix_eq_of_foamEq hc (mul_mem_cells (hv j.1) (mul_mem_cells hρ (hu l.1))) hd' ?_
      e.symm
    rw [← sub_add_sub_cancel (T j) j.2 (T l), ← sub_add_sub_cancel j.2 l.2 (T l)]
    exact mul_mem_homogeneousPart (dv' j) (mul_mem_homogeneousPart dρ.mem (du l))

section Field

variable {k : Type u} [Field k] {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- **A foamation reaches every summand of a sum of webs**: over a field, between weights with
enough room, every object of the completed category of webs is the image of a summand of a sum of
words. -/
theorem exists_iso_completedFunctor_obj (hΦ : IsFoamation n Φ) (hs : FitLabels n m s)
    (ht : FitLabels n m t)
    (X : Karoubi (Φ.obj (glWeight k (spreadWeight m s)) ⟶ Φ.obj (glWeight k (spreadWeight m t)))) :
    ∃ Z, Nonempty ((completedFunctor Φ (spreadWeight m s) (spreadWeight m t)).obj Z ≅ X) := by
  obtain ⟨Z, i, p, hip, hF⟩ := exists_retracts_of_words hΦ hs ht
  have := hΦ.additive (glWeight k (spreadWeight m s)) (glWeight k (spreadWeight m t))
  exact exists_iso_obj_of_words (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (glQ_self k)
    (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
    (Φ.mapFunctor (glWeight k (spreadWeight m s)) (glWeight k (spreadWeight m t))) i p hip hF
    (isSumRetract_webSum X)

end Field

end Supplements
