import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsBaseChange
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects
import Canon.Lemmas.IntegralTransform.BaseChange.Sections
import Canon.Lemmas.LanglandsStatement.RightAdjointOn
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Right adjoints on coCartesian sections

Let `F ⊣ G` be an adjunction over a base `K` between pullbacks of two coCartesian fibrations, both
adjoints keeping coCartesian edges.  If a functor to the coCartesian sections of the second has the
values of `F` on sections of the first, its right adjoint is given by the values of `G`.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `LanglandsStatement.isRightAdjointOn_of_sections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace LanglandsStatement

variable {K S T X Y : SSet.{u}}

section Sections

variable {L M : SSet.{u}} {p : M ⟶ K}

/-- The family of a map to the sections lies over its arguments. -/
private theorem sectionFamily_comp_base
    (f : L ⟶ (coCartesianSections p (fst K Δ[0]) : SSet.{u})) :
    (K ◁ f ≫ InfinityCat.sectionFamily p _) ≫ p = fst _ _ := by
  rw [Category.assoc, InfinityCat.sectionFamily_comp, whiskerLeft_fst, whiskerLeft_fst]

variable {θ : M ⟶ X} {q : X ⟶ S} {v : K ⟶ S} (sq : IsPullback θ p q v)
  (hq : IsCoCartesianFibration q)

include sq hq

/-- The coCartesian sections over a map are those of the base change. -/
private theorem exists_isIso_sectionsOver :
    ∃ φ : sectionsOver q v ⟶ (coCartesianSections p (fst K Δ[0]) : SSet.{u}), IsIso φ ∧
      K ◁ φ ≫ InfinityCat.sectionFamily p _ ≫ θ = familyOver q v := by
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨φ, hφ, h⟩ := exists_isIso_sectionsAt_of_isPullback sq hq (fst K Δ[0]) t
    (fst K Δ[0] ≫ v) t (by rw [baseAt_fst, baseAt, lift_fst, Category.id_comp])
  have := isIso_fibre_ι_point (coCartesianSectionsProj p (fst K Δ[0])) t
  refine ⟨inv φ ≫ (sectionsAt p (fst K Δ[0]) t).ι, inferInstance, ?_⟩
  have e : K ◁ (sectionsAt p (fst K Δ[0]) t).ι ≫ InfinityCat.sectionFamily p _ =
      MarkedPair.sectionFamily p _ t := (MonoidalClosed.uncurry_natural_left _ _).symm
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% e, ← h,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Maps to the sections are equivalent if their families are. -/
private theorem areNaturallyEquivalent_of_family [Quasicategory K]
    {f g : L ⟶ (coCartesianSections p (fst K Δ[0]) : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (K ◁ f ≫ InfinityCat.sectionFamily p _ ≫ θ)
      (K ◁ g ≫ InfinityCat.sectionFamily p _ ≫ θ)) : AreNaturallyEquivalent f g := by
  have := (hq.of_isPullback sq).1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have e (f : L ⟶ (coCartesianSections p (fst K Δ[0]) : SSet.{u})) :
      familyOf f = K ◁ f ≫ InfinityCat.sectionFamily p _ := MonoidalClosed.uncurry_natural_left _ _
  refine (areNaturallyEquivalentOver_of_familyOf (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (areNaturallyEquivalentOver_of_isPullback sq hq ?_ ?_) :
      AreNaturallyEquivalentOver _ f g).areNaturallyEquivalent
  · rw [e, e, sectionFamily_comp_base, sectionFamily_comp_base]
  · rwa [e, e, Category.assoc, Category.assoc]

end Sections

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {M N : SSet.QCat.{u}} {m : M.obj ⟶ K} {n : N.obj ⟶ K} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} {r : X ⟶ S} {q : Y ⟶ T} {a : K ⟶ S} {b : K ⟶ T}
  {θ : M.obj ⟶ X} {ψ : N.obj ⟶ Y}

/-- **Right adjoints on coCartesian sections.**  Objects `x` of `Q` are the sections `v x` of `r`
over `a`, and `h x` is the section `F (v x)` of `q` over `b`.  If `v (μ c)` is the section `G` of
the section `R c`, then `μ` has the values of the right adjoint of `h` on `R`, and of all functors
equivalent to these. -/
theorem isRightAdjointOn_of_sections [Quasicategory S] [Quasicategory T] [Quasicategory K]
    (hadj : adj.IsOver m n) (hF : MapsCoCartesianEdges m n F.hom)
    (hG : MapsCoCartesianEdges n m G.hom) (hr : IsCoCartesianFibration r)
    (sr : IsPullback θ m r a) (hq : IsCoCartesianFibration q) (sq : IsPullback ψ n q b)
    {Q C : SSet.{u}} {e : Q ⟶ sectionsOver r a} (he : IsEquivalence e) {v : K ⊗ Q ⟶ M.obj}
    (hv : v ≫ θ = K ◁ e ≫ familyOver r a) (hv' : v ≫ m = fst _ _) {h : Q ⟶ sectionsOver q b}
    (hh : K ◁ h ≫ familyOver q b = v ≫ F.hom ≫ ψ) {R : C ⟶ sectionsOver q b} {w : K ⊗ C ⟶ N.obj}
    (hw : w ≫ ψ = K ◁ R ≫ familyOver q b) (hw' : w ≫ n = fst _ _) {μ : C ⟶ Q}
    (hμ : AreNaturallyEquivalentOver r (K ◁ μ ≫ v ≫ θ) (w ≫ G.hom ≫ θ))
    {h' : Q ⟶ sectionsOver q b} {R' : C ⟶ sectionsOver q b} (hh' : AreNaturallyEquivalent h' h)
    (hR' : AreNaturallyEquivalent R' R) : IsRightAdjointOn h' R' μ := by
  have := hq.1
  have := (hr.of_isPullback sr).1
  have := (hq.of_isPullback sq).1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := he.1
  have := he.2.1
  obtain ⟨hFn, hGm, hu, hc, ⟨σ, hσ, h₂, h₀, h₁⟩, τ, hτ, k₂, k₀, k₁⟩ := id hadj
  obtain ⟨A, -⟩ := exists_sectionsAdjunction (g := fst K Δ[0]) hFn hGm hF hG adj.unit adj.counit
    hu hc adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit adj.ι₁_counit σ hσ h₂ h₀ h₁ τ hτ k₂ k₀ k₁
  obtain ⟨φ, hφ, hφθ⟩ := exists_isIso_sectionsOver sr hr
  obtain ⟨χ, hχ, hχψ⟩ := exists_isIso_sectionsOver sq hq
  -- the families of the sections
  have hev : K ◁ (e ≫ φ) ≫ InfinityCat.sectionFamily m _ = v := by
    refine sr.hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hφθ, hv]
    · rw [sectionFamily_comp_base, hv']
  have hRw : K ◁ (R ≫ χ) ≫ InfinityCat.sectionFamily n _ = w := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hχψ, hw]
    · rw [sectionFamily_comp_base, hw']
  have := quasicategory_sectionsOver hq.1 b
  have := (isEquivalence_of_isIso χ).2.1
  have hsq : AreNaturallyEquivalent (h' ≫ χ) ((e ≫ φ) ≫ sectionsMap hFn hF) := by
    refine (hh'.comp_right χ).trans (areNaturallyEquivalent_of_family sq hq ?_)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hχψ, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, reassoc_of% whiskerLeft_sectionsMap (g := fst K Δ[0]) hFn hF,
      reassoc_of% hev, hh]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have hE : IsEquivalence (e ≫ φ) := he.comp (isEquivalence_of_isIso φ)
  obtain ⟨G', ⟨A'⟩, hG'⟩ := exists_rightAdjoint_square
    (C := ⟨Q, he.1⟩) (D := ⟨sectionsOver q b, quasicategory_sectionsOver hq.1 b⟩)
    (ObjectProperty.homMk h') A (ΦC := ObjectProperty.homMk (e ≫ φ)) (ΦD := ObjectProperty.homMk χ)
    hE (isEquivalence_of_isIso χ) hsq
  have := hE.2.1
  refine (isRightAdjointOn_iff A' R' μ).2 ((hE.cancel_right ?_).trans (hR'.comp_right _).symm)
  have h₃ : AreNaturallyEquivalent (μ ≫ e ≫ φ) ((R ≫ χ) ≫ sectionsMap hGm hG) := by
    refine areNaturallyEquivalent_of_family sr hr ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% whiskerLeft_sectionsMap (g := fst K Δ[0]) hGm hG, reassoc_of% hRw]
    exact hμ
  refine h₃.trans ?_
  have h₄ := (hG'.comp_left R).symm
  rwa [← Category.assoc, ← Category.assoc] at h₄

end LanglandsStatement

end
