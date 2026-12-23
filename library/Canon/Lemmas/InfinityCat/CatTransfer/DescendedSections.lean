import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal

/-!
# CoCartesian sections of a descended fibration

Let `q₂ : M ⟶ A × T` be a coCartesian fibration whose base change `r : N ⟶ C × T` along a map
`L : C ⟶ A` of parameters is equivalent over it to `q`.  An index `c : K ⟶ A` with a presentation
`b : K' ⟶ C`, `a : K' ⟶ K` of it sends the coCartesian sections of `q₂` over `c` to those of `q`
over `b`, naturally on the nose in the presentation, and by an equivalence over `T` when
restriction along `a` is one.

## Main results

* `InfinityCat.exists_descendedSections`: the map.
* `InfinityCat.descendedSections_natural`: its naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A C K K' K₁ K₁' M N T X : SSet.{u}} {q : X ⟶ C ⊗ T} {q₂ : M ⟶ A ⊗ T} {L : C ⟶ A}
  {t : N ⟶ M} {r : N ⟶ C ⊗ T} {Ψ : N ⟶ X}

/-- The coCartesian sections of a base change embed into the families in the total space with
their parameters. -/
theorem mono_coCartesianSections_map (hq₂ : IsCoCartesianFibration q₂)
    (sq : IsPullback t r q₂ (L ▷ T)) (g : K ⊗ T ⟶ C ⊗ T) :
    Mono ((coCartesianSections r g).ι ≫ (ihom K).map t ▷ T) := by
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq₂ g
  rw [← hψι]
  infer_instance

variable {a : K' ⟶ K} {b : K' ⟶ C} {c : K ⟶ A}

/-- **The coCartesian sections of the descended fibration map to those of the given one**, by an
equivalence over the parameters when restriction to the presentation is one. -/
theorem exists_descendedSections [Quasicategory A] [Quasicategory C] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (hq₂ : IsCoCartesianFibration q₂)
    (sq : IsPullback t r q₂ (L ▷ T)) (hΨ : IsEquivalenceOver r q Ψ) (w : a ≫ c = b ≫ L)
    (ha : IsEquivalence (coCartesianSectionsRestrict q₂ (c ▷ T) a)) :
    ∃ (E : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections r (b ▷ T))
      (D : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections q (b ▷ T)),
      E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map t ▷ T =
          (coCartesianSections q₂ (c ▷ T)).ι ≫ (MonoidalClosed.pre a).app M ▷ T ∧
        D ≫ (coCartesianSections q (b ▷ T)).ι =
          E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map Ψ ▷ T ∧
        IsEquivalenceOver (coCartesianSectionsProj q₂ (c ▷ T))
          (coCartesianSectionsProj q (b ▷ T)) D := by
  have := quasicategory_tensorObj A T
  have := quasicategory_tensorObj C T
  have := hq.1
  have := hq₂.1
  have hr := hq₂.of_isPullback sq
  have := hr.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration r
  have hg : a ▷ T ≫ c ▷ T = b ▷ T ≫ L ▷ T := by rw [← comp_whiskerRight, w, comp_whiskerRight]
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq₂ (b ▷ T)
  obtain ⟨Φ, hΦ, hΦι⟩ := exists_isEquivalence_coCartesianSections_postcomp hr hq
    (isEquivalence_of_isIso (𝟙 (C ⊗ T))) hΨ.isEquivalence
    (show Ψ ≫ q = r ≫ 𝟙 _ by rw [Category.comp_id, hΨ.1]) (b ▷ T)
  have := quasicategory_coCartesianSections_of_innerFibration r (b ▷ T)
  have := quasicategory_coCartesianSections_of_innerFibration q₂ (b ▷ T ≫ L ▷ T)
  let E : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections r (b ▷ T) :=
    coCartesianSectionsRestrict q₂ (c ▷ T) a ≫
      Subcomplex.homOfLE (le_of_eq (by rw [hg])) ≫ inv ψ
  let D : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections q (b ▷ T) :=
    E ≫ Φ ≫ Subcomplex.homOfLE (le_of_eq (by rw [Category.comp_id]))
  have hE : E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map t ▷ T =
      (coCartesianSections q₂ (c ▷ T)).ι ≫ (MonoidalClosed.pre a).app M ▷ T := by
    rw [← hψι, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, Subcomplex.homOfLE_ι,
      coCartesianSectionsRestrict, Subcomplex.lift_ι]
  have hD : D ≫ (coCartesianSections q (b ▷ T)).ι =
      E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map Ψ ▷ T := by
    simp only [D, Category.assoc, Subcomplex.homOfLE_ι, hΦι]
  have hEe : IsEquivalence E :=
    ha.comp ((isEquivalence_homOfLE_of_eq hg _).comp (isEquivalence_of_isIso_map (inv ψ)))
  have hDe : IsEquivalence D :=
    hEe.comp (hΦ.comp (isEquivalence_homOfLE_of_eq (Category.comp_id _) _))
  refine ⟨E, D, hE, hD, hDe.isEquivalenceOver hq₂.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj ?_⟩
  have h := hE =≫ snd _ _
  simp only [Category.assoc, whiskerRight_snd] at h
  rw [coCartesianSectionsProj, coCartesianSectionsProj, reassoc_of% hD, whiskerRight_snd, h]

variable {a₁ : K₁' ⟶ K₁} {b₁ : K₁' ⟶ C} {c₁ : K₁ ⟶ A}

/-- **The maps on coCartesian sections are natural on the nose.** -/
theorem descendedSections_natural (hq₂ : IsCoCartesianFibration q₂)
    (sq : IsPullback t r q₂ (L ▷ T))
    {E : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections r (b ▷ T)}
    {D : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections q (b ▷ T)}
    (hE : E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map t ▷ T =
      (coCartesianSections q₂ (c ▷ T)).ι ≫ (MonoidalClosed.pre a).app M ▷ T)
    (hD : D ≫ (coCartesianSections q (b ▷ T)).ι =
      E ≫ (coCartesianSections r (b ▷ T)).ι ≫ (ihom K').map Ψ ▷ T)
    {E₁ : (coCartesianSections q₂ (c₁ ▷ T) : SSet.{u}) ⟶ coCartesianSections r (b₁ ▷ T)}
    {D₁ : (coCartesianSections q₂ (c₁ ▷ T) : SSet.{u}) ⟶ coCartesianSections q (b₁ ▷ T)}
    (hE₁ : E₁ ≫ (coCartesianSections r (b₁ ▷ T)).ι ≫ (ihom K₁').map t ▷ T =
      (coCartesianSections q₂ (c₁ ▷ T)).ι ≫ (MonoidalClosed.pre a₁).app M ▷ T)
    (hD₁ : D₁ ≫ (coCartesianSections q (b₁ ▷ T)).ι =
      E₁ ≫ (coCartesianSections r (b₁ ▷ T)).ι ≫ (ihom K₁').map Ψ ▷ T)
    {φ : K₁ ⟶ K} {φ' : K₁' ⟶ K'} (hφ : φ' ≫ a = a₁ ≫ φ) (hb : φ' ≫ b = b₁)
    {R : (coCartesianSections q₂ (c ▷ T) : SSet.{u}) ⟶ coCartesianSections q₂ (c₁ ▷ T)}
    (hR : R ≫ (coCartesianSections q₂ (c₁ ▷ T)).ι =
      (coCartesianSections q₂ (c ▷ T)).ι ≫ (MonoidalClosed.pre φ).app M ▷ T)
    {P : (coCartesianSections q (b ▷ T) : SSet.{u}) ⟶ coCartesianSections q (b₁ ▷ T)}
    (hP : P ≫ (coCartesianSections q (b₁ ▷ T)).ι =
      (coCartesianSections q (b ▷ T)).ι ≫ (MonoidalClosed.pre φ').app X ▷ T) :
    D ≫ P = R ≫ D₁ := by
  let Q : (coCartesianSections r (b ▷ T) : SSet.{u}) ⟶ coCartesianSections r (b₁ ▷ T) :=
    coCartesianSectionsRestrict r (b ▷ T) φ' ≫
      Subcomplex.homOfLE (le_of_eq (by rw [← comp_whiskerRight, hb]))
  have hQ : Q ≫ (coCartesianSections r (b₁ ▷ T)).ι =
      (coCartesianSections r (b ▷ T)).ι ≫ (MonoidalClosed.pre φ').app N ▷ T := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, coCartesianSectionsRestrict, Subcomplex.lift_ι]
  have hEQ : E ≫ Q = R ≫ E₁ := by
    have := mono_coCartesianSections_map hq₂ sq (b₁ ▷ T)
    rw [← cancel_mono ((coCartesianSections r (b₁ ▷ T)).ι ≫ (ihom K₁').map t ▷ T)]
    simp only [Category.assoc]
    rw [reassoc_of% hQ, hE₁, reassoc_of% hR, ← comp_whiskerRight, ← comp_whiskerRight,
      ← (MonoidalClosed.pre φ').naturality t, comp_whiskerRight, reassoc_of% hE,
      ← comp_whiskerRight, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hφ]
  rw [← cancel_mono (coCartesianSections q (b₁ ▷ T)).ι, Category.assoc, Category.assoc, hP,
    reassoc_of% hD, hD₁, ← comp_whiskerRight, (MonoidalClosed.pre φ').naturality Ψ,
    comp_whiskerRight, ← reassoc_of% hQ, reassoc_of% hEQ]

end InfinityCat
