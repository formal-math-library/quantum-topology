import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.CF.RightAdjointOnFibres
import Canon.Lemmas.LanglandsStatement.RightAdjointOn

/-!
# Global sections after a Langlands functor

The sections clause is about whole families.  Read on the fibres over the module without labels,
it says that the coefficient is the right adjoint of pullback from the point on the values of the
functor: the functor followed by global sections.

## Main results

* `LanglandsSpectral.isRightAdjointOn_of_hasSections`: global sections after the functor.
* `LanglandsSpectral.areNaturallyEquivalent_of_hasSections`: the same with the right adjoint.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsSpectral

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- An inverse of an equivalence is an equivalence. -/
theorem exists_inverse_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) :
    ∃ G : Y ⟶ X, InfinityCat.IsEquivalence G ∧ AreNaturallyEquivalent (𝟙 X) (F ≫ G) ∧
      AreNaturallyEquivalent (G ≫ F) (𝟙 Y) := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := hF
  exact ⟨G, ⟨hY, hX, F, h₂.symm, h₁.symm⟩, h₁, h₂⟩

variable {A B C Γ P : SSet.{u + 1}} {qM : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}}
  {Φ : A ⟶ B} (h : Φ ≫ qB = qM) {toB : Γ ⟶ B} (htoB : toB ≫ qB = qP) {scalarsB : B ⟶ C}
  {scalarsM : A ⟶ C} {e : P ⟶ fibre qM moduleVertex} {Lp Lb : SSet.QCat.{u + 1}}
  {includeP : Lp.obj ⟶ fibre qP moduleVertex} {includeB : Lb.obj ⟶ fibre qB moduleVertex}
  {c : P ⟶ Lb.obj} {d : P ⟶ Lp.obj}

include htoB in
/-- **The coefficient is global sections after the functor.**  If pullback between the models of
the fibres has a right adjoint, the sections clause makes the coefficient this right adjoint on
the values of the functor. -/
theorem areNaturallyEquivalent_of_hasSections
    (hs : HasSections qP toB scalarsB qM scalarsM Φ e includeP d)
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex) (c ≫ includeB))
    (heP : InfinityCat.IsEquivalence includeP) (heB : InfinityCat.IsEquivalence includeB)
    {pull : Lp ⟶ Lb} {right : Lb ⟶ Lp} (adj : InfinityCat.Adjunction pull right)
    (sq : AreNaturallyEquivalent (pull.hom ≫ includeB)
      (includeP ≫ fibreMap toB htoB moduleVertex)) :
    AreNaturallyEquivalent d (c ≫ right.hom) := by
  obtain ⟨G, hG, e', -, -, hadj, he', hd⟩ := hs
  have := heP.2.1
  have := heB.2.1
  have : Lp.obj.Quasicategory := Lp.property
  have : Lb.obj.Quasicategory := Lb.property
  let MP : SSet.QCat.{u + 1} := ⟨(fibre qP moduleVertex : SSet.{u + 1}), heP.2.1⟩
  let MB : SSet.QCat.{u + 1} := ⟨(fibre qB moduleVertex : SSet.{u + 1}), heB.2.1⟩
  let π : MP ⟶ MB := ObjectProperty.homMk (fibreMap toB htoB moduleVertex)
  obtain ⟨ΨP, hΨP, hP₁, hP₂⟩ := exists_inverse_isEquivalence heP
  obtain ⟨ΨB, hΨB, hB₁, hB₂⟩ := exists_inverse_isEquivalence heB
  -- pullback between the fibres has a right adjoint, compatible with that of the models
  have hsq : AreNaturallyEquivalent (π.hom ≫ ΨB) (ΨP ≫ pull.hom) := by
    have a₁ : AreNaturallyEquivalent ((ΨP ≫ includeP) ≫ π.hom ≫ ΨB) (π.hom ≫ ΨB) := by
      simpa using hP₂.comp_right (π.hom ≫ ΨB)
    have a₂ : AreNaturallyEquivalent (ΨP ≫ (pull.hom ≫ includeB) ≫ ΨB)
        (ΨP ≫ (includeP ≫ π.hom) ≫ ΨB) :=
      (sq.comp_right ΨB).comp_left ΨP
    have a₃ : AreNaturallyEquivalent (ΨP ≫ pull.hom) (ΨP ≫ pull.hom ≫ includeB ≫ ΨB) := by
      simpa using hB₁.comp_left (ΨP ≫ pull.hom)
    simp only [Category.assoc] at a₁ a₂
    exact a₁.symm.trans (a₂.symm.trans a₃.symm)
  obtain ⟨πR, ⟨adjπ⟩⟩ := exists_rightAdjoint_of_equivalence π adj
    (ΦC := (ObjectProperty.homMk ΨP : MP ⟶ Lp)) (ΦD := (ObjectProperty.homMk ΨB : MB ⟶ Lb))
    hΨP hΨB hsq
  obtain ⟨R, ⟨adjR⟩, hR⟩ := exists_rightAdjoint_square pull adjπ
    (ΦC := (ObjectProperty.homMk includeP : Lp ⟶ MP))
    (ΦD := (ObjectProperty.homMk includeB : Lb ⟶ MB)) heP heB sq
  -- the sections clause on the fibres over the module
  have hT : (e ≫ fibreMap Φ h moduleVertex) ≫ (fibre qB moduleVertex).ι =
      (e' ≫ (fibre _ moduleVertex).ι) ≫ (withoutPoints qM).ι ≫ Φ := by
    rw [Category.assoc, fibreMap, Subcomplex.lift_ι, ← Category.assoc e, ← he']
    simp only [Category.assoc]
  have hR' : (e' ≫ fibreMap G hG moduleVertex) ≫ (fibre qP moduleVertex).ι =
      (e' ≫ (fibre _ moduleVertex).ι) ≫ G := by
    rw [Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
  have hon : IsRightAdjointOn π.hom (e ≫ fibreMap Φ h moduleVertex)
      (e' ≫ fibreMap G hG moduleVertex) := by
    refine isRightAdjointOn_of_fullInclusions (π' := π.hom) (π := toB)
      (Subcomplex.lift_ι ((fibre qP moduleVertex).ι ≫ toB) (range_fibre_le toB htoB moduleVertex))
      (isFullInclusion_fibre_nerve qP _) (isFullInclusion_fibre_nerve qB _) ?_
    rw [hT, hR']
    obtain ⟨ε, ε₀, ε₁, hε⟩ := hadj
    refine ⟨(e' ≫ (fibre _ moduleVertex).ι) ▷ Δ[1] ≫ ε, ?_, ?_, fun x => ?_⟩
    · simp only [ι₀_comp_assoc, ε₀, Category.assoc]
    · rw [ι₁_comp_assoc, ε₁]
    · obtain ⟨v, hv, hbase, hhom⟩ := hε ((e' ≫ (fibre _ moduleVertex).ι).app _ x)
      refine ⟨v, hv, hbase, hhom.trans ?_⟩
      rw [← MonoidalCategory.comp_whiskerRight_assoc, SSet.const_comp]
  -- back to the models
  have h₁ : AreNaturallyEquivalent (d ≫ includeP) ((c ≫ R.hom) ≫ includeP) := by
    have a₁ := (isRightAdjointOn_iff adjπ _ _).1 hon
    have a₂ := hc.comp_right πR.hom
    have a₃ : AreNaturallyEquivalent (c ≫ R.hom ≫ includeP) (c ≫ includeB ≫ πR.hom) :=
      hR.comp_left c
    simp only [Category.assoc] at a₁ a₂ ⊢
    exact hd.symm.trans (a₁.trans (a₂.trans a₃.symm))
  have h₂ : AreNaturallyEquivalent d (c ≫ R.hom) := by
    have a₁ : AreNaturallyEquivalent d (d ≫ includeP ≫ ΨP) := by simpa using hP₁.comp_left d
    have a₂ : AreNaturallyEquivalent (c ≫ R.hom) ((c ≫ R.hom) ≫ includeP ≫ ΨP) := by
      simpa using hP₁.comp_left (c ≫ R.hom)
    have a₃ := h₁.comp_right ΨP
    simp only [Category.assoc] at a₂ a₃
    exact a₁.trans (a₃.trans a₂.symm)
  exact (isRightAdjointOn_iff adj c d).1 ((isRightAdjointOn_iff adjR c d).2 h₂)

include htoB in
/-- The same, as values of a right adjoint. -/
theorem isRightAdjointOn_of_hasSections
    (hs : HasSections qP toB scalarsB qM scalarsM Φ e includeP d)
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex) (c ≫ includeB))
    (heP : InfinityCat.IsEquivalence includeP) (heB : InfinityCat.IsEquivalence includeB)
    {pull : Lp ⟶ Lb} {right : Lb ⟶ Lp} (adj : InfinityCat.Adjunction pull right)
    (sq : AreNaturallyEquivalent (pull.hom ≫ includeB)
      (includeP ≫ fibreMap toB htoB moduleVertex)) :
    IsRightAdjointOn pull.hom c d :=
  (isRightAdjointOn_iff adj c d).2
    (areNaturallyEquivalent_of_hasSections h htoB hs hc heP heB adj sq)

end LanglandsSpectral

end
