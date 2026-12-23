import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Descent along naturally equivalent families

If coCartesian sections over a family `c₀ : K ⟶ B` do not see the restriction along a map
`K' ⟶ K`, neither do those over a naturally equivalent family: both are restrictions of the
sections over the invertible arrows out of the values of `c₀`.

## Main results

* `InfinityCat.isEquivalence_coCartesianSectionsRestrictTo_iff`: the two forms of restriction.
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_iso`: isomorphic restrictions.
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_families`: invariance.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S B K K' T : SSet.{u}} {q : X ⟶ S}

/-- Restriction into a given name of the restricted family is an equivalence exactly when
restriction is. -/
theorem isEquivalence_coCartesianSectionsRestrictTo_iff {g : K ⊗ T ⟶ S} {g₁ : K' ⊗ T ⟶ S}
    (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) :
    IsEquivalence (coCartesianSectionsRestrictTo q a h) ↔
      IsEquivalence (coCartesianSectionsRestrict q g a) := by
  subst h
  rw [coCartesianSectionsRestrictTo, show Subcomplex.homOfLE _ = 𝟙 _ from rfl, Category.comp_id]

/-- Restrictions along isomorphic maps are equivalences together. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_iso [Quasicategory T] [InnerFibration q]
    [Quasicategory X] {L L' : SSet.{u}} (g : L ⊗ T ⟶ S) (φ : K ≅ L) (φ' : K' ≅ L') {a : K' ⟶ K}
    {b : L' ⟶ L} (w : a ≫ φ.hom = φ'.hom ≫ b)
    (h : IsEquivalence (coCartesianSectionsRestrict q (φ.hom ▷ T ≫ g) a)) :
    IsEquivalence (coCartesianSectionsRestrict q g b) := by
  have e : φ'.hom ▷ T ≫ b ▷ T ≫ g = a ▷ T ≫ φ.hom ▷ T ≫ g := by
    rw [← comp_whiskerRight_assoc, ← w, comp_whiskerRight_assoc]
  have hi : ∀ {K₀ L₀ : SSet.{u}} (i : K₀ ≅ L₀) {g₀ : L₀ ⊗ T ⟶ S} {g₁ : K₀ ⊗ T ⟶ S}
      (hg : i.hom ▷ T ≫ g₀ = g₁), IsEquivalence (coCartesianSectionsRestrictTo q i.hom hg) :=
    fun {_ _} i {g₀ _} hg => (isEquivalence_coCartesianSectionsRestrictTo_iff _ hg).2
      (isEquivalence_coCartesianSectionsRestrict_of_inverse g₀ i.hom i.inv i.hom_inv_id
        i.inv_hom_id)
  refine (isEquivalence_coCartesianSectionsRestrictTo_iff (g₁ := b ▷ T ≫ g) b rfl).1
    (IsEquivalence.of_comp_right (hi φ' e) ?_)
  rw [← coCartesianSectionsRestrictTo_square w rfl rfl rfl e]
  exact (hi φ rfl).comp ((isEquivalence_coCartesianSectionsRestrictTo_iff a rfl).2 h)

/-- **Restrictions of coCartesian sections over naturally equivalent families are equivalences
together.** -/
theorem isEquivalence_coCartesianSectionsRestrict_of_families [Quasicategory S]
    [Quasicategory T] [Quasicategory K] [Quasicategory K'] [Quasicategory B]
    (hq : IsCoCartesianFibration q) (χ : B ⊗ T ⟶ S) {c₀ c₁ : K ⟶ B}
    (hc : AreNaturallyEquivalent c₀ c₁) (a : K' ⟶ K)
    (h : IsEquivalence (coCartesianSectionsRestrict q (c₀ ▷ T ≫ χ) a)) :
    IsEquivalence (coCartesianSectionsRestrict q (c₁ ▷ T ≫ χ) a) := by
  obtain ⟨H, h₀, h₁, hH⟩ := hc
  let sq := IsPullback.of_hasPullback c₀ (invertibleArrows.ev B 0)
  let π : pullback c₀ (invertibleArrows.ev B 0) ⟶ K := pullback.fst _ _
  have hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π :=
    MorphismProperty.of_isPullback sq.flip (invertibleArrows.trivialFibrations_ev 0)
  let sq' := IsPullback.of_hasPullback a π
  let π' : pullback a π ⟶ K' := pullback.fst _ _
  let b : pullback a π ⟶ pullback c₀ (invertibleArrows.ev B 0) := pullback.snd _ _
  have hπ' : (MorphismProperty.monomorphisms SSet.{u}).rlp π' :=
    MorphismProperty.of_isPullback sq'.flip hπ
  have hI : ∀ {A A' : SSet.{u}} {p : A ⟶ A'},
      (MorphismProperty.monomorphisms SSet.{u}).rlp p → InnerFibration p := fun hp =>
    (innerFibration_iff _).2 fun _ _ _ hj => by
      cases hj; exact hp _ (MorphismProperty.monomorphisms.infer_property _)
  have := hI hπ
  have := quasicategory_of_innerFibration π
  have := hI hπ'
  have := quasicategory_of_innerFibration π'
  have := hq.1
  obtain ⟨E, hE₀, hE₁, hE⟩ := areNaturallyEquivalent_refl (𝟙 B)
  let t : K ⟶ (invertibleArrows B : SSet.{u}) := c₀ ≫ invertibleArrows.ofCylinder E hE
  let G := invertibleArrows.ofCylinder H hH
  let g := (pullback.snd c₀ (invertibleArrows.ev B 0) ≫ invertibleArrows.ev B 1) ▷ T ≫ χ
  let g' := b ▷ T ≫ g
  -- a section of `π` and its restriction give a square of restrictions
  have key : ∀ (l : K ⟶ (invertibleArrows B : SSet.{u})) (c : K ⟶ B),
      l ≫ invertibleArrows.ev B 0 = c₀ → l ≫ invertibleArrows.ev B 1 = c →
      (IsEquivalence (coCartesianSectionsRestrict q (c ▷ T ≫ χ) a) ↔
        IsEquivalence (coCartesianSectionsRestrict q g b)) := fun l c hl₀ hl₁ => by
    let s := sq.lift (𝟙 K) l (by rw [Category.id_comp, hl₀])
    have hs : s ≫ π = 𝟙 K := sq.lift_fst _ _ _
    let s' := sq'.lift (𝟙 K') (a ≫ s)
      (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
    have hs' : s' ≫ π' = 𝟙 K' := sq'.lift_fst _ _ _
    have hb : s' ≫ b = a ≫ s := sq'.lift_snd _ _ _
    have w : s ▷ T ≫ g = c ▷ T ≫ χ := by
      rw [← comp_whiskerRight_assoc, ← Category.assoc s, sq.lift_snd, hl₁]
    have w' : s' ▷ T ≫ g' = a ▷ T ≫ c ▷ T ≫ χ := by
      rw [← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, w]
    have hsq : coCartesianSectionsRestrictTo q s w ≫
        coCartesianSectionsRestrictTo q a (rfl : a ▷ T ≫ c ▷ T ≫ χ = _) =
        coCartesianSectionsRestrictTo q b (rfl : b ▷ T ≫ g = g') ≫
          coCartesianSectionsRestrictTo q s' w' :=
      coCartesianSectionsRestrictTo_square hb.symm _ _ _ _
    have := quasicategory_coCartesianSections_of_innerFibration q g
    have := quasicategory_coCartesianSections_of_innerFibration q g'
    have := quasicategory_coCartesianSections_of_innerFibration q (s ▷ T ≫ g)
    have := quasicategory_coCartesianSections_of_innerFibration q (s' ▷ T ≫ g')
    have hS : IsEquivalence (coCartesianSectionsRestrictTo q s w) :=
      (isEquivalence_coCartesianSectionsRestrictTo_iff _ _).2
        (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq g
          (isEquivalence_section_of_rlp hπ hs)).isEquivalence
    have hS' : IsEquivalence (coCartesianSectionsRestrictTo q s' w') :=
      (isEquivalence_coCartesianSectionsRestrictTo_iff _ _).2
        (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq g'
          (isEquivalence_section_of_rlp hπ' hs')).isEquivalence
    rw [← isEquivalence_coCartesianSectionsRestrictTo_iff a rfl,
      ← isEquivalence_coCartesianSectionsRestrictTo_iff b rfl]
    exact ⟨fun ha => hS'.of_comp_right (hsq ▸ hS.comp ha),
      fun hb' => hS.of_comp_left (hsq.symm ▸ hb'.comp hS')⟩
  refine (key G c₁ ((invertibleArrows.ofCylinder_ev_zero H hH).trans h₀)
    ((invertibleArrows.ofCylinder_ev_one H hH).trans h₁)).2 ((key t c₀ ?_ ?_).1 h)
  · exact (Category.assoc _ _ _).trans ((congrArg (c₀ ≫ ·)
      ((invertibleArrows.ofCylinder_ev_zero E hE).trans hE₀)).trans (Category.comp_id _))
  · exact (Category.assoc _ _ _).trans ((congrArg (c₀ ≫ ·)
      ((invertibleArrows.ofCylinder_ev_one E hE).trans hE₁)).trans (Category.comp_id _))

end InfinityCat
