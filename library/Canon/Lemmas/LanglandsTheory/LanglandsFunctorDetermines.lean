import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsSpectral.CF.RightAdjointOnFibres
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# A Langlands functor determines its coefficient

The sections clause says that the coefficient gives, over the module without labels, the values of
a right adjoint of pullback from the point at the values of the functor.  These values are unique,
so two coefficients of one functor are naturally equivalent, whatever the ratios, the maps of
families and the lifts that witness them.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_of_sections`: the same for two sections clauses.
* `LanglandsTheory.HasLanglandsLaws.areNaturallyEquivalent_coefficient`: for Langlands functors.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsStatement DerivedGeometry AlgebraicGeometry ClassicalLanglands

noncomputable section

namespace LanglandsTheory

variable {A A' B C C' Γ P L : SSet.{u + 1}} {qM : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qM' : A' ⟶ nerve HeckeActionOperad.{u + 1}} {qB : B ⟶ nerve HeckeActionOperad.{u + 1}}
  {qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}} {toB : Γ ⟶ B} (htoB : toB ≫ qB = qP)
  {Φ : A ⟶ B} (h : Φ ≫ qB = qM) {Φ' : A' ⟶ B} (h' : Φ' ≫ qB = qM')
  {scalarsB : B ⟶ C} {scalarsM : A ⟶ C} {scalarsB' : B ⟶ C'} {scalarsM' : A' ⟶ C'}
  {e : P ⟶ fibre qM moduleVertex} {e' : P ⟶ fibre qM' moduleVertex}
  {includeP : L ⟶ fibre qP moduleVertex} {d d' : P ⟶ L}

include htoB in
/-- A sections clause makes the coefficient the values of a right adjoint over the module. -/
theorem exists_isRightAdjointOn_fibreMap
    (hs : HasSections qP toB scalarsB qM scalarsM Φ e includeP d) :
    ∃ R, IsRightAdjointOn (fibreMap toB htoB moduleVertex) (e ≫ fibreMap Φ h moduleVertex) R ∧
      AreNaturallyEquivalent R (d ≫ includeP) := by
  obtain ⟨G, hG, e₁, -, -, hadj, he₁, hd⟩ := hs
  refine ⟨e₁ ≫ fibreMap G hG moduleVertex, ?_, hd⟩
  have hT : (e ≫ fibreMap Φ h moduleVertex) ≫ (fibre qB moduleVertex).ι =
      (e₁ ≫ (fibre _ moduleVertex).ι) ≫ (withoutPoints qM).ι ≫ Φ := by
    rw [Category.assoc, fibreMap, Subcomplex.lift_ι, ← Category.assoc e, ← he₁]
    simp only [Category.assoc]
  have hR : (e₁ ≫ fibreMap G hG moduleVertex) ≫ (fibre qP moduleVertex).ι =
      (e₁ ≫ (fibre _ moduleVertex).ι) ≫ G := by
    rw [Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
  refine LanglandsSpectral.isRightAdjointOn_of_fullInclusions (π := toB)
    (Subcomplex.lift_ι ((fibre qP moduleVertex).ι ≫ toB) (range_fibre_le toB htoB moduleVertex))
    (LanglandsSpectral.isFullInclusion_fibre_nerve qP _)
    (LanglandsSpectral.isFullInclusion_fibre_nerve qB _) ?_
  rw [hT, hR]
  obtain ⟨ε, ε₀, ε₁, hε⟩ := hadj
  refine ⟨(e₁ ≫ (fibre _ moduleVertex).ι) ▷ Δ[1] ≫ ε, ?_, ?_, fun x => ?_⟩
  · simp only [ι₀_comp_assoc, ε₀, Category.assoc]
  · rw [ι₁_comp_assoc, ε₁]
  · obtain ⟨v, hv, hbase, hhom⟩ := hε ((e₁ ≫ (fibre _ moduleVertex).ι).app _ x)
    refine ⟨v, hv, hbase, hhom.trans ?_⟩
    rw [← MonoidalCategory.comp_whiskerRight_assoc, SSet.const_comp]

include htoB in
/-- **The sections clause determines the coefficient** from the values over the module. -/
theorem areNaturallyEquivalent_of_sections
    (hB : Quasicategory (fibre qB moduleVertex : SSet.{u + 1}))
    (hP : InfinityCat.IsEquivalence includeP)
    (hT : AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex)
      (e' ≫ fibreMap Φ' h' moduleVertex))
    (hs : HasSections qP toB scalarsB qM scalarsM Φ e includeP d)
    (hs' : HasSections qP toB scalarsB' qM' scalarsM' Φ' e' includeP d') :
    AreNaturallyEquivalent d d' := by
  have := hP.1
  have := hP.2.1
  obtain ⟨R, hR, hd⟩ := exists_isRightAdjointOn_fibreMap htoB h hs
  obtain ⟨R', hR', hd'⟩ := exists_isRightAdjointOn_fibreMap htoB h' hs'
  have hdd := hd.symm.trans ((areNaturallyEquivalent_of_isRightAdjointOn hT hR hR').trans hd')
  obtain ⟨-, -, Ψ, hΨ, -⟩ := hP
  have a := hΨ.comp_left d
  have a' := hΨ.comp_left d'
  have b := hdd.comp_right Ψ
  simp only [Category.assoc, Category.comp_id] at a a' b
  exact a.trans (b.trans a'.symm)

/-- **A Langlands functor determines its coefficient**: two coefficients of one functor are
naturally equivalent. -/
theorem HasLanglandsLaws.areNaturallyEquivalent_coefficient {k : Type u} [Field k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {M : StackLine (bunStack X (hopfGroup k H))}
    {S S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff coeff' : (halfTwisted M : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted M : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (h : HasLanglandsLaws η S coeff c) (h' : HasLanglandsLaws η S' coeff' c) :
    AreNaturallyEquivalent coeff coeff' := by
  have hB := (SpectralFibre.isEquivalence_fromSheaves X BG).2.1
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, -, -, -, -, -, hc⟩, hs⟩ := h
  obtain ⟨χ', hχ', Φ', e', ⟨hΦ', -, -, -, -, -, hc'⟩, hs'⟩ := h'
  exact areNaturallyEquivalent_of_sections (pointFamily.toLocalSystems_proj X BG) hΦ.proj hΦ'.proj
    hB (Sections.isEquivalence_fromComplexes k) (@AreNaturallyEquivalent.trans _ _ hB _ _ _ hc
      (@AreNaturallyEquivalent.symm _ _ hB _ _ hc')) hs hs'

end LanglandsTheory

end
