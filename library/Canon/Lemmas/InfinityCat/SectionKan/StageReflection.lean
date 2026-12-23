import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Restriction of sections to the end of a stage is a reflection

The functor that moves a stage to its end is homotopic to the identity under the end and over
the base.  So sections over the end are, through the constant extension, the reflective part of
the sections over the stage, for sections of any map (Lurie, *Higher topos theory*, Proposition
4.3.2.17).

## Main results

* `InfinityCat.SectionKan.exists_stageReflection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] {X S : SSet.{u}} (q : X ⟶ S) (g : nerve B ⟶ S)
  (P₁ : Set (((ihom (nerve B)).obj X) _⦋0⦌))
  (Q : Set (((ihom (nerve (Stage O W))).obj X) _⦋0⦌))

/-- Restriction to the end and constant extension, with the homotopy from the identity: the
sections read along the homotopy of the stage to its end. -/
theorem exists_stageReflection
    (hQ₁ : ∀ s ∈ Q, (sections q (nerveMap (Stage.proj O W) ≫ g)).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (Stage.top O W))).app X).app _ s ∈ P₁)
    (hQ₂ : ∀ s ∈ P₁, (sections q g).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (Stage.proj O W))).app X).app _ s ∈ Q) :
    ∃ (j : (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q : SSet.{u}) ⟶
        fullSections q g P₁)
      (r : (fullSections q g P₁ : SSet.{u}) ⟶
        fullSections q (nerveMap (Stage.proj O W) ≫ g) Q)
      (T : (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q : SSet.{u}) ⊗ Δ[1] ⟶
        fullSections q (nerveMap (Stage.proj O W) ≫ g) Q),
      j ≫ (fullSections q g P₁).ι = (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q).ι ≫
          (MonoidalClosed.pre (nerveMap (Stage.top O W))).app X ∧
        r ≫ (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q).ι = (fullSections q g P₁).ι ≫
          (MonoidalClosed.pre (nerveMap (Stage.proj O W))).app X ∧
        r ≫ j = 𝟙 _ ∧ ι₀ ≫ T = 𝟙 _ ∧ ι₁ ≫ T = j ≫ r ∧ T ≫ j = fst _ _ ≫ j ∧
          r ▷ Δ[1] ≫ T = fst _ _ ≫ r ∧
        MonoidalClosed.uncurry
            (T ≫ (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q).ι) =
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              HigherCat.nerveHomotopyMap (Stage.toTop O W)) (snd _ _ ≫ fst _ _) ≫
            MonoidalClosed.uncurry (fullSections q (nerveMap (Stage.proj O W) ≫ g) Q).ι := by
  let St : ((ihom (nerve (Stage O W))).obj X).Subcomplex :=
    fullSections q (nerveMap (Stage.proj O W) ≫ g) Q
  have hπ : nerveMap (Stage.top O W) ≫ nerveMap (Stage.proj O W) = 𝟙 (nerve B) := rfl
  let j : (St : SSet.{u}) ⟶ (fullSections q g P₁ : SSet.{u}) :=
    restrict (nerveMap (Stage.top O W)) (rfl : _ = g) hQ₁
  let r : (fullSections q g P₁ : SSet.{u}) ⟶ (St : SSet.{u}) :=
    restrict (nerveMap (Stage.proj O W)) rfl hQ₂
  let H : nerve (Stage O W) ⊗ Δ[1] ⟶ nerve (Stage O W) :=
    HigherCat.nerveHomotopyMap (Stage.toTop O W)
  have H₀ : ι₀ ≫ H = 𝟙 _ := HigherCat.nerveHomotopyMap_ι₀ _
  have H₁ : ι₁ ≫ H = nerveMap (Stage.proj O W) ≫ nerveMap (Stage.top O W) :=
    HigherCat.nerveHomotopyMap_ι₁ _
  let Φ : nerve (Stage O W) ⊗ ((St : SSet.{u}) ⊗ Δ[1]) ⟶ X :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫
      MonoidalClosed.uncurry St.ι
  have hGp : Φ ≫ q = fst _ _ ≫ nerveMap (Stage.proj O W) ≫ g := by
    have e := uncurry_sections_comp (π := q) (u := nerveMap (Stage.proj O W) ≫ g)
      (Subcomplex.homOfLE (inf_le_left : St ≤ sections q _))
    rw [Subcomplex.homOfLE_ι] at e
    rw [Category.assoc, e, lift_fst_assoc, Category.assoc,
      reassoc_of% Stage.toTop_comp_proj, lift_fst_assoc]
  obtain ⟨g₀, hg⟩ := exists_hom_sections Φ hGp
  let g₁ : (St : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (nerve (Stage O W))).obj X :=
    g₀ ≫ (sections q _).ι
  have hg₀ : ι₀ ≫ g₁ = St.ι := MonoidalClosed.uncurry_injective (by
    rw [MonoidalClosed.uncurry_natural_left, hg, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (MonoidalClosed.uncurry _)]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have := congrArg (fun φ ↦ fst (nerve (Stage O W)) (St : SSet.{u}) ≫ φ) H₀
      simp only [Category.comp_id] at this
      rw [Category.assoc, lift_fst, Category.id_comp]
      exact Eq.trans rfl this
    · rfl)
  have hg₁ : ι₁ ≫ g₁ = (St.ι ≫
      (MonoidalClosed.pre (nerveMap (Stage.top O W))).app X) ≫
        (MonoidalClosed.pre (nerveMap (Stage.proj O W))).app X :=
    MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_natural_left, hg, uncurry_pre, uncurry_pre, ← Category.assoc,
        ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← comp_whiskerRight, whiskerRight_fst]
        exact congrArg (fun φ ↦ fst (nerve (Stage O W)) (St : SSet.{u}) ≫ φ) H₁
      · rfl)
  obtain ⟨T, hT⟩ : ∃ T : (St : SSet.{u}) ⊗ Δ[1] ⟶
      (St : SSet.{u}), T ≫ St.ι = g₁ := by
    refine ⟨Subcomplex.lift g₁ (le_inf ?_ (range_le_fullSubcomplex _ fun y ↦ ?_)),
      Subcomplex.lift_ι _ _⟩
    · rintro d _ ⟨x, rfl⟩
      exact (g₀.app d x).2
    · obtain ⟨m, t⟩ := y
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · refine (congrArg (· ∈ Q) ((congrArg (g₁.app _) (Prod.ext rfl
          (const_app_vertex (stdSimplex.obj₀Equiv.symm _) m).symm)).trans
            (congrArg (fun φ ↦ φ.app _ m) hg₀))).mpr ?_
        exact (vertex_mem_fullSubcomplex_iff _).1 m.2.2
      · refine (congrArg (· ∈ Q) ((congrArg (g₁.app _) (Prod.ext rfl
          (const_app_vertex (stdSimplex.obj₀Equiv.symm _) m).symm)).trans
            (congrArg (fun φ ↦ φ.app _ m) hg₁))).mpr ?_
        exact (vertex_mem_fullSubcomplex_iff _).1 (r.app _ (j.app _ m)).2.2
  have hrι : r ≫ St.ι = (fullSections q g P₁).ι ≫
      (MonoidalClosed.pre (nerveMap (Stage.proj O W))).app X := restrict_ι _ _ _
  have hjι : j ≫ (fullSections q g P₁).ι = St.ι ≫
      (MonoidalClosed.pre (nerveMap (Stage.top O W))).app X := restrict_ι _ _ _
  have hr : r ≫ j = 𝟙 _ := by
    rw [← cancel_mono (fullSections q g P₁).ι, Category.assoc, hjι,
      reassoc_of% hrι, Category.id_comp]
    refine MonoidalClosed.uncurry_injective ?_
    rw [← Category.assoc, uncurry_pre, uncurry_pre, ← Category.assoc, ← comp_whiskerRight, hπ,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hT₀ : ι₀ ≫ T = 𝟙 _ := by
    rw [← cancel_mono St.ι, Category.assoc, hT, hg₀, Category.id_comp]
  have hT₁ : ι₁ ≫ T = j ≫ r := by
    rw [← cancel_mono St.ι, Category.assoc, hT, hg₁, Category.assoc j r,
      hrι, reassoc_of% hjι, Category.assoc]
  have hTj : T ≫ j = fst _ _ ≫ j := by
    rw [← cancel_mono (fullSections q g P₁).ι, Category.assoc, hjι,
      reassoc_of% hT]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fst (St : SSet.{u}) Δ[1] ≫ ·) hjι)).symm
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_pre, show MonoidalClosed.uncurry g₁ = Φ from hg,
      MonoidalClosed.uncurry_natural_left, uncurry_pre]
    ext d ⟨k, m, t⟩
    exact congrArg (fun z ↦ (MonoidalClosed.uncurry St.ι).app d (z, m))
      (congrArg (fun φ : nerve B ⊗ Δ[1] ⟶ nerve (Stage O W) ↦ φ.app d (k, t))
        (Stage.top_toTop O W))
  have hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r := by
    rw [← cancel_mono St.ι, Category.assoc, hT, Category.assoc, hrι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, hg, MonoidalClosed.uncurry_natural_left, uncurry_pre]
    ext d ⟨k, m, t⟩
    have e : (MonoidalClosed.uncurry St.ι).app d
        (H.app d (k, t), r.app d m) = (MonoidalClosed.uncurry (fullSections q g P₁).ι).app d
          ((nerveMap (Stage.proj O W)).app d (H.app d (k, t)), m) := by
      have e₁ := congrArg MonoidalClosed.uncurry hrι
      rw [MonoidalClosed.uncurry_natural_left, uncurry_pre] at e₁
      exact congrArg (fun φ : nerve (Stage O W) ⊗ (fullSections q g P₁ : SSet.{u}) ⟶ X ↦
        φ.app d (H.app d (k, t), m)) e₁
    exact e.trans (congrArg
      (fun z ↦ (MonoidalClosed.uncurry (fullSections q g P₁).ι).app d (z, m))
      (congrArg (fun φ : nerve (Stage O W) ⊗ Δ[1] ⟶ nerve B ↦ φ.app d (k, t))
        (Stage.toTop_comp_proj O W)))
  exact ⟨j, r, T, hjι, hrι, hr, hT₀, hT₁, hTj, hrT,
    (congrArg MonoidalClosed.uncurry hT).trans hg⟩

end InfinityCat.SectionKan
