import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# CoCartesian sections over naturally equivalent maps

Naturally equivalent maps `c₀, c₁ : K ⟶ B` of quasicategories are composites of one map with two
sections of a trivial fibration over `K`, made of the invertible arrows out of the values of
`c₀`.  Hence restriction of coCartesian sections along one is an equivalence as soon as
restriction along the other is.

## Main results

* `InfinityCat.exists_pathFactor`
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S B K T : SSet.{u}} {q : X ⟶ S}

/-- A section of a trivial fibration of quasicategories is an equivalence. -/
theorem isEquivalence_section_of_rlp [Quasicategory K] [Quasicategory X] {π : X ⟶ K}
    (hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π) {s : K ⟶ X} (hs : s ≫ π = 𝟙 K) :
    IsEquivalence s := by
  refine (isEquivalence_of_trivialFibration π
    fun n => hπ _ (MorphismProperty.monomorphisms.infer_property _)).of_comp_right ?_
  rw [hs]
  exact ⟨inferInstance, inferInstance, 𝟙 _,
    by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
    by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩

/-- Naturally equivalent maps are one map composed with two naturally equivalent equivalences. -/
theorem exists_pathFactor [Quasicategory K] [Quasicategory B] {c₀ c₁ : K ⟶ B}
    (h : AreNaturallyEquivalent c₀ c₁) :
    ∃ (P : SSet.{u}) (a₀ a₁ : K ⟶ P) (r : P ⟶ B),
      IsEquivalence a₀ ∧ IsEquivalence a₁ ∧ a₀ ≫ r = c₀ ∧ a₁ ≫ r = c₁ ∧
        AreNaturallyEquivalent a₀ a₁ := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let sq := IsPullback.of_hasPullback c₀ (invertibleArrows.ev B 0)
  let π : pullback c₀ (invertibleArrows.ev B 0) ⟶ K := pullback.fst _ _
  have hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π :=
    MorphismProperty.of_isPullback sq.flip (invertibleArrows.trivialFibrations_ev 0)
  have : InnerFibration π := (innerFibration_iff π).2 fun _ _ _ hj => by
    cases hj; exact hπ _ (MorphismProperty.monomorphisms.infer_property _)
  have := quasicategory_of_innerFibration π
  obtain ⟨E, hE₀, hE₁, hE⟩ := areNaturallyEquivalent_refl (𝟙 B)
  let t : K ⟶ (invertibleArrows B : SSet.{u}) := c₀ ≫ invertibleArrows.ofCylinder E hE
  have ht : t ≫ invertibleArrows.ev B 0 = c₀ ∧ t ≫ invertibleArrows.ev B 1 = c₀ := by
    constructor
    · rw [Category.assoc, invertibleArrows.ofCylinder_ev_zero, hE₀, Category.comp_id]
    · rw [Category.assoc, invertibleArrows.ofCylinder_ev_one, hE₁, Category.comp_id]
  let G := invertibleArrows.ofCylinder H hH
  have hG : G ≫ invertibleArrows.ev B 0 = c₀ :=
    (invertibleArrows.ofCylinder_ev_zero H hH).trans h₀
  obtain ⟨-, -, g, hg, -⟩ := isEquivalence_of_trivialFibration π
    fun n => hπ _ (MorphismProperty.monomorphisms.infer_property _)
  have hsec : ∀ a : K ⟶ pullback c₀ (invertibleArrows.ev B 0), a ≫ π = 𝟙 K →
      AreNaturallyEquivalent a g := fun a ha => by
    have h := hg.comp_left a
    rwa [Category.comp_id, ← Category.assoc, ha, Category.id_comp] at h
  refine ⟨_, sq.lift (𝟙 K) t (by rw [Category.id_comp, ht.1]),
    sq.lift (𝟙 K) G (by rw [Category.id_comp, hG]), pullback.snd _ _ ≫ invertibleArrows.ev B 1,
    isEquivalence_section_of_rlp hπ (sq.lift_fst _ _ _),
    isEquivalence_section_of_rlp hπ (sq.lift_fst _ _ _), ?_, ?_,
    (hsec _ (sq.lift_fst _ _ _)).trans (hsec _ (sq.lift_fst _ _ _)).symm⟩
  · rw [← Category.assoc, sq.lift_snd, ht.2]
  · rw [← Category.assoc, sq.lift_snd, invertibleArrows.ofCylinder_ev_one, h₁]

variable [Quasicategory S] [Quasicategory T] [Quasicategory K] [Quasicategory B]

/-- Restriction along a map is an equivalence as soon as restriction along a naturally equivalent
map is. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_areNaturallyEquivalent
    (hq : IsCoCartesianFibration q) (g : B ⊗ T ⟶ S) {c₀ c₁ : K ⟶ B}
    (h : AreNaturallyEquivalent c₀ c₁) (he : IsEquivalence (coCartesianSectionsRestrict q g c₀)) :
    IsEquivalence (coCartesianSectionsRestrict q g c₁) := by
  obtain ⟨P, a₀, a₁, r, ha₀, ha₁, hr₀, hr₁, -⟩ := exists_pathFactor h
  subst hr₀ hr₁
  have := hq.1
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have := quasicategory_coCartesianSections_of_innerFibration q (r ▷ T ≫ g)
  have hR : ∀ {a : K ⟶ P}, IsEquivalence a →
      IsEquivalence (coCartesianSectionsRestrict q (r ▷ T ≫ g) a) ∧
      coCartesianSectionsRestrict q g r ≫ coCartesianSectionsRestrict q (r ▷ T ≫ g) a =
        coCartesianSectionsRestrictTo q (a ≫ r) (by rw [comp_whiskerRight, Category.assoc]) :=
    fun {a} ha =>
      have := quasicategory_coCartesianSections_of_innerFibration q (a ▷ T ≫ r ▷ T ≫ g)
      ⟨(isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq _ ha).isEquivalence, by
        rw [← cancel_mono (coCartesianSections q (a ▷ T ≫ r ▷ T ≫ g)).ι, Category.assoc,
          coCartesianSectionsRestrictTo_ι, coCartesianSectionsRestrict, coCartesianSectionsRestrict,
          Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, MonoidalClosed.pre_map, NatTrans.comp_app,
          comp_whiskerRight, Category.assoc]⟩
  have hTo : ∀ {a : K ⟶ P} (e : (a ≫ r) ▷ T ≫ g = a ▷ T ≫ r ▷ T ≫ g),
      IsEquivalence (coCartesianSectionsRestrictTo q (a ≫ r) e) ↔
        IsEquivalence (coCartesianSectionsRestrict q g (a ≫ r)) := fun {a} e => by
    revert e
    generalize a ▷ T ≫ r ▷ T ≫ g = g'
    rintro rfl
    rw [coCartesianSectionsRestrictTo, show Subcomplex.homOfLE _ = 𝟙 _ from rfl, Category.comp_id]
  have hr : IsEquivalence (coCartesianSectionsRestrict q g r) :=
    IsEquivalence.of_comp_right (hR ha₀).1 ((hR ha₀).2.symm ▸ (hTo _).2 he)
  exact (hTo _).1 ((hR ha₁).2 ▸ hr.comp (hR ha₁).1)

end InfinityCat
