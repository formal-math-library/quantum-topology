import Canon.Bridge.Proofs.InfinityCat.CatLimits.LimitFormula
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FamilySheaves.Setup

/-!
# Limits of infinity-categories as sections over a presentation of the shape

Let `D` be a diagram of infinity-categories on `A`, and let a map `L : C ⟶ A` present its objects,
so that the elements of `D` pull back to a coCartesian fibration `q` over `C`.  A limit of `D` over
a shape `π : K ⟶ A` is then the infinity-category of coCartesian sections of `q` over every
presentation of the shape along which coCartesian sections restrict by an equivalence.

## Main results

* `InfinityCat.exists_isEquivalence_sections_of_isPullback`: sections over a presentation.
* `InfinityCat.exists_isEquivalence_sections_of_limit`: limits as sections over a presentation.
* `InfinityCat.exists_isIso_sections_underlying`: the underlying infinity-category of the sections
  of a symmetric monoidal family.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

/-- The value of a section after composition with a map of families. -/
theorem coCartesianSectionsEval_of_map {K M X B B' T : SSet.{u}} {p : M ⟶ B'} {q : X ⟶ B}
    {g : K ⊗ T ⟶ B'} {g' : K ⊗ T ⟶ B} {j : M ⟶ X}
    {Φ : (coCartesianSections p g : SSet.{u}) ⟶ coCartesianSections q g'}
    (h : Φ ≫ (coCartesianSections q g').ι = (coCartesianSections p g).ι ≫ (ihom K).map j ▷ T)
    (k : K _⦋0⦌) :
    Φ ≫ coCartesianSectionsEval q g' k = coCartesianSectionsEval p g k ≫ j := by
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    reassoc_of% h, whiskerRight_fst, ← Category.assoc, MonoidalClosed.uncurry_natural_right,
    coCartesianSectionsEval, Category.assoc]

/-- The values of sections over equal maps to the base. -/
theorem homOfLE_comp_coCartesianSectionsEval {K X B T : SSet.{u}} {q : X ⟶ B} {g g' : K ⊗ T ⟶ B}
    (h : coCartesianSections q g ≤ coCartesianSections q g') (k : K _⦋0⦌) :
    Subcomplex.homOfLE h ≫ coCartesianSectionsEval q g' k = coCartesianSectionsEval q g k :=
  rfl

/-- Edges of infinity-categories with one simplex, to the values of a diagram at equal vertices,
give one functor to the elements. -/
theorem functor_comp_inclusion_congr {K : SSet.{u}}
    (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) {x : CatInfty.{u} _⦋0⦌} {a b : K _⦋0⦌}
    (h : a = b) (l : Edge x (D.app _ ⟨a⟩)) (m : Edge x (D.app _ ⟨b⟩)) (hl : l.edge = m.edge) :
    (CatInfty.functor l).hom ≫ catElements.inclusion D a =
      (CatInfty.functor m).hom ≫ catElements.inclusion D b := by
  subst h
  rw [Edge.ext hl]

section Presentation

variable {A C K P : SSet.{u}} {L : C ⟶ A} {π : K ⟶ A} {a : P ⟶ K} {b : P ⟶ C} [Quasicategory C]

/-- **CoCartesian sections over a presentation.** Let `p` be a coCartesian fibration over `A` whose
base change along `L : C ⟶ A` is equivalent over `C` to `q`.  Its sections over `π : K ⟶ A` are
those of `q` over a presentation `b : P ⟶ C` of `K`; the value at a vertex `y` is the element over
`b y` that the value at `a y` gives. -/
theorem exists_isEquivalence_sections_of_isPullback {M M₁ M₂ X : SSet.{u}} (w : a ≫ π = b ≫ L)
    {p : M ⟶ A} (hp : IsCoCartesianFibration p) {t₁ : M₁ ⟶ M} {r₁ : M₁ ⟶ K}
    (sq₁ : IsPullback t₁ r₁ p π) {t₂ : M₂ ⟶ M} {r₂ : M₂ ⟶ C} (sq₂ : IsPullback t₂ r₂ p L)
    {q : X ⟶ C} (hq : IsCoCartesianFibration q) {e : M₂ ⟶ X} (he : IsEquivalenceOver r₂ q e)
    (ha : IsEquivalence (coCartesianSectionsRestrict p (fst K (Δ[0] : SSet.{u}) ≫ π) a)) :
    ∃ Θ : (coCartesianSections r₁ (fst K (Δ[0] : SSet.{u})) : SSet.{u}) ⟶
        coCartesianSections q (fst P (Δ[0] : SSet.{u}) ≫ b),
      IsEquivalence Θ ∧ ∀ y : P _⦋0⦌,
        ∃ v : (coCartesianSections r₁ (fst K (Δ[0] : SSet.{u})) : SSet.{u}) ⟶ M₂,
          v ≫ t₂ = coCartesianSectionsEval r₁ (fst K (Δ[0] : SSet.{u})) (a.app _ y) ≫ t₁ ∧
            v ≫ r₂ = SSet.const (b.app _ y) ∧
              Θ ≫ coCartesianSectionsEval q (fst P (Δ[0] : SSet.{u}) ≫ b) y = v ≫ e := by
  have := HomInitial.quasicategory_point.{u}
  have hr₂ := hp.of_isPullback sq₂
  have := hp.1
  have := hr₂.1
  have := hq.1
  have := quasicategory_of_innerFibration r₂
  have := quasicategory_of_innerFibration q
  obtain ⟨ψ, hψ, hψι⟩ :=
    exists_isIso_coCartesianSections_of_isPullback sq₁ hp (fst K (Δ[0] : SSet.{u}))
  obtain ⟨χ, hχ, hχι⟩ :=
    exists_isIso_coCartesianSections_of_isPullback sq₂ hp (fst P (Δ[0] : SSet.{u}) ≫ b)
  obtain ⟨Φ, hΦ, hΦι⟩ := exists_isEquivalence_coCartesianSections_postcomp hr₂ hq
    (isEquivalence_of_isIso (𝟙 _)) he.isEquivalence
    (by rw [he.1, Category.comp_id]) (fst P (Δ[0] : SSet.{u}) ≫ b)
  have h : a ▷ Δ[0] ≫ fst K (Δ[0] : SSet.{u}) ≫ π = (fst P (Δ[0] : SSet.{u}) ≫ b) ≫ L := by
    rw [whiskerRight_fst_assoc, w, Category.assoc]
  have hJ := isEquivalence_homOfLE_of_eq (q := p) h (le_of_eq (congrArg (coCartesianSections p) h))
  have := ha.1
  have := hJ.2.1
  have hψe : IsEquivalence ψ := by
    have : Quasicategory (coCartesianSections r₁ (fst K (Δ[0] : SSet.{u})) : SSet.{u}) :=
      quasicategory_of_iso (asIso ψ).symm
    exact isEquivalence_of_isIso ψ
  let F := ψ ≫ coCartesianSectionsRestrict p (fst K (Δ[0] : SSet.{u}) ≫ π) a ≫
    Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections p) h)) ≫ inv χ
  refine ⟨F ≫ Φ ≫ Subcomplex.homOfLE (le_of_eq (congrArg _ (Category.comp_id _))),
    (hψe.comp (ha.comp (hJ.comp (isEquivalence_of_isIso (inv χ))))).comp
      (hΦ.comp (isEquivalence_homOfLE_of_eq (Category.comp_id _) _)), fun y =>
    ⟨F ≫ coCartesianSectionsEval r₂ (fst P (Δ[0] : SSet.{u}) ≫ b) y, ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, ← coCartesianSectionsEval_of_map hχι, ← coCartesianSectionsEval_of_map hψι]
    simp only [F, Category.assoc, IsIso.inv_hom_id_assoc, homOfLE_comp_coCartesianSectionsEval,
      coCartesianSectionsRestrict_comp_eval]
  · rw [Category.assoc, coCartesianSectionsEval_comp, lift_fst_assoc, const_comp, comp_const]
  · simp only [Category.assoc, homOfLE_comp_coCartesianSectionsEval,
      coCartesianSectionsEval_of_map hΦι]

/-- **A limit of infinity-categories as sections over a presentation of its shape.** Let the diagram
`D` on `A` classify `q` after restriction along `L : C ⟶ A`.  A limit of `D` over `π : K ⟶ A` is the
infinity-category of coCartesian sections of `q` over a presentation `b : P ⟶ C` of `K`; the value
at a vertex `y` is the projection `l` of the limit to the vertex `a y`. -/
theorem exists_isEquivalence_sections_of_limit {X : SSet.{u}}
    (w : a ≫ π = b ≫ L) {D : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}} {q : X ⟶ C}
    {e : catElements (SSet.uliftFunctor.{u + 1, u}.map L ≫ D) ⟶ X}
    (he : IsClassifyingEquivalence _ q e)
    (ha : IsEquivalence (coCartesianSectionsRestrict (catElements.proj D)
      (fst K (Δ[0] : SSet.{u}) ≫ π) a))
    (c : DiagramLimit (SSet.uliftFunctor.{u + 1, u}.map π ≫ D)) :
    ∃ θ : (CatInfty.obj c.apex).obj ⟶
        (coCartesianSections q (fst P (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}),
      IsEquivalence θ ∧ ∀ y : P _⦋0⦌,
        ∃ l : Edge c.apex ((SSet.uliftFunctor.{u + 1, u}.map L ≫ D).app _ ⟨b.app _ y⟩),
          l.edge = (c.leg ⟨a.app _ y⟩).edge ∧ AreNaturallyEquivalentOver q
            (θ ≫ coCartesianSectionsEval q (fst P (Δ[0] : SSet.{u}) ≫ b) y)
            ((CatInfty.functor l).hom ≫ catElements.inclusion _ (b.app _ y) ≫ e) := by
  have hD := isCoCartesianFibration_catElementsProj D
  have := hD.1
  have := he.1.1
  have sq := isPullback_elementsPull CatObj.forget L D
  obtain ⟨θ, hθ, hθe⟩ := CatLimits.exists_isEquivalence_sections _
    (CatTransfer.isClassifyingEquivalence_catElements
      (isCoCartesianFibration_catElementsProj (SSet.uliftFunctor.{u + 1, u}.map π ≫ D))) c
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_isEquivalence_sections_of_isPullback w hD
    (isPullback_elementsPull CatObj.forget π D) sq he.1 he.2 ha
  refine ⟨θ ≫ Θ, hθ.comp hΘ, fun y => ?_⟩
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hΘe y
  have hy : L.app _ (b.app _ y) = π.app _ (a.app _ y) := by
    rw [← NatTrans.comp_app_apply, ← w, NatTrans.comp_app_apply]
  let m := c.leg ⟨a.app _ y⟩
  let l : Edge c.apex ((SSet.uliftFunctor.{u + 1, u}.map L ≫ D).app _ ⟨b.app _ y⟩) :=
    Edge.mk m.edge m.src_eq (m.tgt_eq.trans (congrArg (fun z => D.app _ ⟨z⟩) hy.symm))
  have key : AreNaturallyEquivalentOver
      (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map L ≫ D)) (θ ≫ v)
      ((CatInfty.functor l).hom ≫ catElements.inclusion _ (b.app _ y)) := by
    refine AreNaturallyEquivalentOver.of_isPullback sq ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hv₂).trans ((comp_const _ _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CatTransfer.catElements_inclusion_proj _ _)).trans (comp_const _ _))).symm
    · have h₁ := (hθe (a.app _ y)).comp_of_comm (q := catElements.proj D)
        (elementsPull CatObj.forget π D) π (isPullback_elementsPull CatObj.forget π D).w
      rw [Category.comp_id] at h₁
      have e₁ := (congrArg (θ ≫ ·) hv₁.symm).trans (Category.assoc _ _ _).symm
      have e₂ := (congrArg ((CatInfty.functor m).hom ≫ ·)
        (CatLimits.inclusion_elementsPull D π (a.app _ y))).trans
          ((functor_comp_inclusion_congr D hy l m rfl).symm.trans
            (congrArg (_ ≫ ·) (CatLimits.inclusion_elementsPull D L (b.app _ y))).symm)
      exact (congrArg₂ (AreNaturallyEquivalentOver (catElements.proj D))
        ((Category.assoc _ _ _).trans e₁)
        ((Category.assoc _ _ _).trans (e₂.trans (Category.assoc _ _ _).symm))).mp h₁
  exact ⟨l, rfl, (congrArg₂ (AreNaturallyEquivalentOver q) ((Category.assoc _ _ _).trans
    ((congrArg (θ ≫ ·) hv₃.symm).trans (Category.assoc _ _ _).symm)) (Category.assoc _ _ _)).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_right e he.2.1 key)⟩

end Presentation

open FamilySheaves

/-- The members over `{*, 1}` of a base change are a base change of the members over `{*, 1}`. -/
theorem exists_isPullback_oneProj {M N S C : SSet.{u}} {q : M ⟶ S ⊗ NFin.{u}}
    {r : N ⟶ C ⊗ NFin.{u}} {t : N ⟶ M} {L : C ⟶ S} (sq : IsPullback t r q (L ▷ NFin.{u})) :
    ∃ t₁, IsPullback t₁ (oneProj r) (oneProj q) L := by
  have hL : L ≫ lift (𝟙 S) (SSet.const (NFin.pt.{u} 1)) =
      lift (𝟙 C) (SSet.const (NFin.pt.{u} 1)) ≫ L ▷ NFin.{u} := by
    rw [comp_lift, lift_whiskerRight, Category.comp_id, Category.id_comp, comp_const]
  have h := (isPullback_oneProj (p := r)).paste_horiz sq
  rw [← hL] at h
  have hq := isPullback_oneProj (p := q)
  refine ⟨hq.lift _ (oneProj r ≫ L) (h.w.trans (Category.assoc _ _ _).symm), ?_⟩
  exact IsPullback.of_right (by rwa [hq.lift_fst]) (hq.lift_snd _ _ _) hq

/-- The underlying infinity-category of the sections of a family over `v` is that of the coCartesian
sections over `v` of its members over `{*, 1}`, with the same values. -/
theorem exists_isIso_sections_underlying {K M S : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}}
    (hp : IsCoCartesianFibration p) (v : K ⟶ S) :
    ∃ φ : (coCartesianSections (oneProj p) (fst K (Δ[0] : SSet.{u}) ≫ v) : SSet.{u}) ⟶
        underlying (coCartesianSectionsProj p (v ▷ NFin.{u})),
      IsIso φ ∧ ∀ y, φ ≫ (underlying _).ι ≫ coCartesianSectionsEval p (v ▷ NFin.{u}) y =
        coCartesianSectionsEval (oneProj p) (fst K (Δ[0] : SSet.{u}) ≫ v) y ≫ (fibre _ _).ι := by
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback isPullback_oneProj hp
    (fst K (Δ[0] : SSet.{u}) ≫ v)
  obtain ⟨χ, hχ, hχe⟩ := exists_isIso_coCartesianSections_fibre p (v ▷ NFin.{u}) (NFin.pt.{u} 1)
  have h : (fst K (Δ[0] : SSet.{u}) ≫ v) ≫ lift (𝟙 S) (SSet.const (NFin.pt.{u} 1)) =
      K ◁ (SSet.const (NFin.pt.{u} 1) : (Δ[0] : SSet.{u}) ⟶ NFin.{u}) ≫ v ▷ NFin.{u} := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hev := fun y => coCartesianSectionsEval_of_map hψι y
  revert ψ
  rw [h]
  intro ψ hψ hψι hev
  refine ⟨ψ ≫ χ, inferInstance, fun y => ?_⟩
  rw [← hev, ← hχe, Category.assoc]

end InfinityCat
