import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# The functions on the union of two closed substacks

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.locusRestriction`: the restriction of locally constant functions to
  a smaller closed substack.
* `FurtherNotions.WebsterWilliamson.locusIso`: functions with the same zeros have the same constant
  sheaf.
* `FurtherNotions.WebsterWilliamson.shortExact_union`: the exact sequence of the locally constant
  functions on the union of two closed substacks, on these substacks, and on their intersection.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson WebsterWilliamson
  WebsterWilliamson.QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
  {Z Z₁ Z₂ Z₃ : Set (SemiInvariant S)}

/-- The restriction of locally constant functions to a smaller closed substack. -/
def locusRestriction (h : ∀ p : Chart S F, p.locus Z₁ ⊆ p.locus Z) :
    locallyConstantSheaf F M θ Z ⟶ locallyConstantSheaf F M θ Z₁ :=
  ObjectProperty.homMk
    { app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
        ⟨Set.inclusion (h p.unop), continuous_inclusion _⟩)
      naturality _ _ _ := rfl }

/-- Functions with the same zeros have the same constant sheaf. -/
def locusIso (h : ∀ p : Chart S F, p.locus Z = p.locus Z₁) :
    locallyConstantSheaf F M θ Z ≅ locallyConstantSheaf F M θ Z₁ where
  hom := locusRestriction M θ fun p ↦ (h p).ge
  inv := locusRestriction M θ fun p ↦ (h p).le

theorem epi_locusRestriction (h : ∀ p : Chart S F, p.locus Z₁ ⊆ p.locus Z) :
    Epi (locusRestriction M θ h) := by
  have := epi_locallyConstantFunctor_map (F := F) M θ (homOfLE (Set.subset_union_left : Z ⊆ Z ∪ Z₁))
  let e : locallyConstantSheaf F M θ (Z ∪ Z₁) ≅ locallyConstantSheaf F M θ Z₁ :=
    locusIso M θ fun p ↦ Set.ext fun P ↦
      ⟨fun h c hc ↦ h c (.inr hc), fun h' c hc ↦ hc.elim (h p h' c) (h' c)⟩
  have h₂ : Epi e.hom := inferInstance
  exact epi_comp' this h₂

/-- A section of a direct sum is given by its components. -/
theorem section_biprod_ext {A B : Charts.WeilSheaf S F R} {p : Chart S F}
    {x y : (A ⊞ B).obj.obj (.op p)}
    (h₁ : (biprod.fst : A ⊞ B ⟶ A).hom.app (.op p) x = (biprod.fst : A ⊞ B ⟶ A).hom.app (.op p) y)
    (h₂ : (biprod.snd : A ⊞ B ⟶ B).hom.app (.op p) x = (biprod.snd : A ⊞ B ⟶ B).hom.app (.op p) y) :
    x = y := by
  have h := biprod.total (X := A) (Y := B)
  have key (z : (A ⊞ B).obj.obj (.op p)) :
      (biprod.inl : A ⟶ A ⊞ B).hom.app (.op p) ((biprod.fst : A ⊞ B ⟶ A).hom.app (.op p) z) +
        (biprod.inr : B ⟶ A ⊞ B).hom.app (.op p) ((biprod.snd : A ⊞ B ⟶ B).hom.app (.op p) z) = z :=
    ConcreteCategory.congr_hom congr(($h).hom.app (.op p)) z
  rw [← key x, ← key y, h₁, h₂]

variable (h : ∀ p : Chart S F, p.locus Z = p.locus Z₁ ∪ p.locus Z₂)
  (h' : ∀ p : Chart S F, p.locus Z₃ = p.locus Z₁ ∩ p.locus Z₂)

/-- The restrictions from the union of two closed substacks, and the difference of the restrictions
to their intersection. -/
def unionSequence : ShortComplex (Charts.WeilSheaf S F R) :=
  .mk (biprod.lift (locusRestriction M θ fun p ↦ Set.subset_union_left.trans (h p).ge)
      (locusRestriction M θ fun p ↦ Set.subset_union_right.trans (h p).ge))
    (biprod.desc (locusRestriction M θ fun p ↦ (h' p).le.trans Set.inter_subset_left)
      (-locusRestriction M θ fun p ↦ (h' p).le.trans Set.inter_subset_right)) (by
        rw [biprod.lift_desc, Preadditive.comp_neg]
        exact add_neg_cancel (locusRestriction M θ fun p ↦ (h' p).le.trans
          (Set.inter_subset_left.trans (Set.subset_union_left.trans (h p).ge))))

open Classical in
/-- The exact sequence of the functions on the union of two closed substacks, on these substacks,
and on their intersection. -/
theorem shortExact_union : (unionSequence M θ h h').ShortExact := by
  let r₁ := locusRestriction M θ fun p ↦ Set.subset_union_left.trans (h p).ge
  let r₂ := locusRestriction M θ fun p ↦ Set.subset_union_right.trans (h p).ge
  let s₁ := locusRestriction M θ fun p ↦ (h' p).le.trans Set.inter_subset_left
  let s₂ := locusRestriction M θ fun p ↦ (h' p).le.trans Set.inter_subset_right
  let π₁ : locallyConstantSheaf F M θ Z₁ ⊞ locallyConstantSheaf F M θ Z₂ ⟶ _ := biprod.fst
  let π₂ : locallyConstantSheaf F M θ Z₁ ⊞ locallyConstantSheaf F M θ Z₂ ⟶ _ := biprod.snd
  have e₁ : biprod.lift r₁ r₂ ≫ π₁ = r₁ := biprod.lift_fst r₁ r₂
  have e₂ : biprod.lift r₁ r₂ ≫ π₂ = r₂ := biprod.lift_snd r₁ r₂
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine exact_of_exists_isEtale _ fun p x hx P ↦ ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, ?_⟩
    let x₁ : LocallyConstant (p.locus Z₁) (M.obj (.op p.level)) := π₁.hom.app (.op p) x
    let x₂ : LocallyConstant (p.locus Z₂) (M.obj (.op p.level)) := π₂.hom.app (.op p) x
    have hx' (Q) (hQ : Q ∈ p.locus Z₁ ∩ p.locus Z₂) : x₁ ⟨Q, hQ.1⟩ = x₂ ⟨Q, hQ.2⟩ := by
      have e := biprod.desc_eq (f := s₁) (g := -s₂)
      exact add_neg_eq_zero.1 (DFunLike.congr_fun
        (F := LocallyConstant (p.locus Z₃) (M.obj (.op p.level)))
          ((ConcreteCategory.congr_hom congr(($e).hom.app (.op p)) x).symm.trans hx)
            ⟨Q, (h' p).ge hQ⟩)
    let y : LocallyConstant (p.locus Z) (M.obj (.op p.level)) := .piecewise' (h p).le
      (Chart.isClosed_locus Z₁ p) (Chart.isClosed_locus Z₂ p) x₁ x₂ hx'
    refine ⟨y, Eq.trans ?_
      (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) x).symm⟩
    refine section_biprod_ext ?_ ?_
    · exact (ConcreteCategory.congr_hom congr(($e₁).hom.app (.op p)) y).trans
        (LocallyConstant.ext fun Q ↦ LocallyConstant.piecewise'_apply_left (h p).le
          (Chart.isClosed_locus Z₁ p) (Chart.isClosed_locus Z₂ p) x₁ x₂ hx' _ Q.2)
    · exact (ConcreteCategory.congr_hom congr(($e₂).hom.app (.op p)) y).trans
        (LocallyConstant.ext fun Q ↦ LocallyConstant.piecewise'_apply_right (h p).le
          (Chart.isClosed_locus Z₁ p) (Chart.isClosed_locus Z₂ p) x₁ x₂ hx' _ Q.2)
  · have (p : (Chart S F)ᵒᵖ) :
        Mono (((sheafToPresheaf _ _).map (unionSequence M θ h h').f).app p) := by
      refine (ModuleCat.mono_iff_injective _).2 fun
        (x y : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) hxy ↦
          LocallyConstant.ext fun Q ↦ ?_
      have h₁ : r₁.hom.app p x = r₁.hom.app p y := by
        rw [← e₁]
        exact congrArg (π₁.hom.app p) hxy
      have h₂ : r₂.hom.app p x = r₂.hom.app p y := by
        rw [← e₂]
        exact congrArg (π₂.hom.app p) hxy
      obtain hQ | hQ := (h p.unop).le Q.2
      · exact DFunLike.congr_fun
          (F := LocallyConstant (p.unop.locus Z₁) (M.obj (.op p.unop.level))) h₁ ⟨Q, hQ⟩
      · exact DFunLike.congr_fun
          (F := LocallyConstant (p.unop.locus Z₂) (M.obj (.op p.unop.level))) h₂ ⟨Q, hQ⟩
    exact (sheafToPresheaf _ _).mono_of_mono_map (NatTrans.mono_of_mono_app _)
  · have h₃ : Epi s₁ := epi_locusRestriction M θ _
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ h₃ (biprod.inl_desc s₁ (-s₂))

end FurtherNotions.WebsterWilliamson
