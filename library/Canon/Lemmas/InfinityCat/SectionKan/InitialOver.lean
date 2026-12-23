import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Left Kan extensions along a stage are initial over restriction

A section over the stage of a subcategory whose cones at the objects of time `1` are colimit
cones over `p` is initial over restriction to the subcategory (Lurie, *Higher topos theory*,
Proposition 4.3.2.15).

## Main results

* `InfinityCat.SectionKan.isInitialOver_restrictBottom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {B D : Type u} [Category.{0} B] [Category.{0} D] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] {X : SSet.{u}}

variable (O W) in
/-- The chains of the stage at time `0`, as chains of the subcategory. -/
def bottomChains : (KanExtension.chainsIn (fun a : (Stage O W)ᵒᵖ ↦ Stage.IsBottom O W a.unop) :
    SSet.{u}) ⟶ nerve (Stage.Bottom O W) where
  app _ := ↾fun x ↦ ObjectProperty.lift (Stage.IsBottom O W) x.1 x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable {p : X ⟶ nerve D} {G : B ⥤ D}
  {P₀ : Set (((ihom (nerve (Stage.Bottom O W))).obj X) _⦋0⦌)}
  {P₁ : Set (((ihom (nerve B)).obj X) _⦋0⦌)}

/-- **A section that is a left Kan extension is initial over restriction.** -/
theorem isInitialOver_restrictBottom [InnerFibration p]
    (m : (stageSections p G P₀ P₁ : SSet.{u}) _⦋0⦌)
    (hcolim : ∀ b : Stage O W, ¬ Stage.IsBottom O W b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
        (homVertexEquiv _ X).symm m.1)) :
    IsInitialOver (restrictBottom p G P₀ P₁) m := by
  intro n σ τ hστ hm
  let M := stageSections p G P₀ P₁
  let P : nerve (Stage O W) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X := MonoidalClosed.uncurry (σ ≫ M.ι)
  let T : nerve (Stage.Bottom O W) ⊗ Δ[n + 1] ⟶ X :=
    MonoidalClosed.uncurry (τ ≫ (fullSections p _ P₀).ι)
  have hsq : nerveMap (Stage.bottom O W) ▷ _ ≫ P =
      nerve (Stage.Bottom O W) ◁ ∂Δ[n + 1].ι ≫ T := by
    have h := congrArg (fun φ ↦ MonoidalClosed.uncurry (φ ≫ (fullSections p _ P₀).ι)) hστ
    simp only [Category.assoc] at h
    rw [show restrictBottom p G P₀ P₁ ≫ _ = _ from restrict_ι _ _ _, ← Category.assoc σ,
      uncurry_pre, MonoidalClosed.uncurry_natural_left (f := ∂Δ[n + 1].ι)] at h
    exact h
  have hPp : P ≫ p = fst _ _ ≫ nerveMap (Stage.proj O W ⋙ G) := by
    have h := uncurry_sections_comp (π := p) (u := nerveMap (Stage.proj O W ⋙ G))
      (σ ≫ Subcomplex.homOfLE (inf_le_left : M ≤ sections p _))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at h
  have hTp : T ≫ p = fst _ _ ≫ nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G) := by
    have h := uncurry_sections_comp (π := p)
      (u := nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G))
      (τ ≫ Subcomplex.homOfLE (inf_le_left : fullSections p _ P₀ ≤ sections p _))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at h
  obtain ⟨H, hHP, hHT, hHp⟩ := KanExtension.exists_extension_of_isColimitOver (q := p)
    (Stage.IsBottom O W) (nerveMap (Stage.proj O W ⋙ G)) P (bottomChains O W ▷ _ ≫ T) hPp
    (by rw [Category.assoc, hTp, whiskerRight_fst_assoc]; rfl)
    (by
      ext d ⟨y, s⟩
      exact congrArg (fun φ ↦ φ.app d ((bottomChains O W).app d y, s)) hsq)
    fun b hb ↦ by
      convert hcolim b hb using 2
      rw [show m.1 = (σ ≫ M.ι).app _ (boundaryVertex n 0) from (congrArg Subtype.val hm).symm,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  obtain ⟨g, hg⟩ := exists_hom_sections H hHp
  have hgσ : ∂Δ[n + 1].ι ≫ g ≫ (sections p _).ι = σ ≫ M.ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hg, hHP]
  have hle : Subcomplex.range (g ≫ (sections p _).ι) ≤ M := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y ↦ ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      rw [show (g ≫ (sections p _).ι).app _ y = (σ.app _ ⟨y, hy⟩).1 from
        congrArg (fun φ ↦ φ.app _ ⟨y, hy⟩) hgσ]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2.2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, hgσ]
  · refine (cancel_mono (fullSections p _ P₀).ι).1 ?_
    rw [Category.assoc, show restrictBottom p G P₀ P₁ ≫ _ = _ from restrict_ι _ _ _,
      ← Category.assoc, Subcomplex.lift_ι]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre, hg]
    ext d ⟨x, s⟩
    exact congrArg (fun φ ↦ φ.app d
      ((⟨(nerveMap (Stage.bottom O W)).app d x, fun i ↦
        ((x : ComposableArrows (Stage.Bottom O W) _).obj i).property⟩ :
        (KanExtension.chainsIn (fun a : (Stage O W)ᵒᵖ ↦ Stage.IsBottom O W a.unop) :
          SSet.{u}).obj d), s)) hHT

end InfinityCat.SectionKan
