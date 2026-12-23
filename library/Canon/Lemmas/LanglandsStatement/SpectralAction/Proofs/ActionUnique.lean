import Canon.Lemmas.InfinityCat.LeftAdjointValues
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.RanSheaves
import Canon.Lemmas.LanglandsStatement.SpectralAction.RightAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors

/-!
# The spectral action on an object is unique

The functor `E ↦ E ⋆ A` from sheaves on the local systems is unique up to natural equivalence.  If
`A` corepresents a coefficient, as the vacuum Poincaré object does, then it sends the structure
sheaf to `A`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `LanglandsStatement.IsSpectralAction.areNaturallyEquivalent`: the functor is unique.
* `LanglandsStatement.IsSpectralAction.exists_isInvertibleEdge`: its value at the structure sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

noncomputable section

namespace LanglandsStatement

/-- **The action on an object** depends on the object up to equivalence only. -/
theorem IsRanAction.of_equivalent {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k} {A C : SSet.{u + 1}}
    {q : A ⟶ nerve HeckeActionOperad.{u + 1}} {colours : A ⟶ representationFamily X BG}
    {i : C ⟶ fibre q moduleVertex} {y y' : C _⦋0⦌}
    {T : (QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ C} (hq : IsCoCartesianFibration q)
    (hy : ∀ K : SSet.{u + 1}, AreNaturallyEquivalent (SSet.const y : K ⟶ C) (SSet.const y'))
    (h : IsRanAction q colours i y T) : IsRanAction q colours i y' T := by
  have := hq.1
  obtain ⟨h, r, θ, ⟨b, m, hb, hm, hmy, hh⟩, hθ⟩ := h
  refine ⟨h, r, θ, ⟨b, m, hb, hm, CatTransfer.areNaturallyEquivalentOver_trans hq hmy ?_, hh⟩, hθ⟩
  simpa only [const_comp] using ((hy _).comp_right i).comp_fibre_ι

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  {F F' : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ halfTwisted L}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η)

include hG hGd hη

omit [Algebra.FiniteType k Hd] in
/-- A functor from sheaves on the local systems to half-twisted crystals that preserves small
colimits has a right adjoint. -/
private theorem exists_isLeftAdjoint (hF : SSet.PreservesSmallColimits.{u} F) :
    ∃ c, IsLeftAdjoint F c := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, hL⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨c, hc⟩ := exists_isLeftAdjoint_of_overObjects
    (C := ⟨QCoh (localSystems X BG), inferInstance⟩) (D := ⟨halfTwisted L, inferInstance⟩)
    (ObjectProperty.homMk F) (exists_isStronglyFinal_overObjects
      (isPerfectArtinStack_localSystems (X := X) hGd hη).2.1.isPresentable
      (hasSmallFillers_of_locallySmall hL.2.1) F ((preservesSmallColimits_iff _).1 hF))
  exact ⟨c.hom, hc⟩

variable (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)

include hL hS

/-- **The spectral action on an object is unique** up to natural equivalence. -/
theorem IsSpectralAction.areNaturallyEquivalent (h : IsSpectralAction S A F)
    (h' : IsSpectralAction S A F') : AreNaturallyEquivalent F F' := by
  have := quasicategory_qcoh (localSystems X BG)
  have := quasicategory_qcoh (ranSpread X BG)
  have := (isStableCategory_halfTwisted L).quasicategory
  obtain ⟨hF, χ, hχ, i, O, Loc, hi, hO, hLoc, hT⟩ := h
  obtain ⟨hF', χ', hχ', i', O', Loc', hi', hO', hLoc', hT'⟩ := h'
  obtain ⟨μO, μA, h₁, h₂, -, -, h₃⟩ := exists_ranSheaves hG hGd hη hL hS hO A
  obtain ⟨c, hc⟩ := exists_isLeftAdjoint hG hGd hη hF
  obtain ⟨c', hc'⟩ := exists_isLeftAdjoint hG hGd hη hF'
  have hO'' := hLoc'.of_equivalent (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
    fun _ => SatakeTheory.Tori.areNaturallyEquivalent_const_of_class (hO'.trans hO.symm)
  have e := (((h₁ _).1 hLoc).comp_iff hc).1 ((h₂ hχ hi _).1 hT)
  have e' := (((h₁ _).1 hO'').comp_iff hc').1 ((h₂ hχ' hi' _).1 hT')
  exact hc.areNaturallyEquivalent hc' (h₃ (e.trans e'.symm))

/-- **The spectral action sends the structure sheaf** to the object it acts on, if that corepresents
a coefficient. -/
theorem IsSpectralAction.exists_isInvertibleEdge (h : IsSpectralAction S A F)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)} (hA : IsCorepresentedBy coeff A)
    (hcoeff : IsCompactlyCorepresented coeff) (hO : sheafClass O = 1) :
    ∃ g : Edge (F.app _ O) A, IsInvertibleEdge g := by
  have := quasicategory_qcoh (localSystems X BG)
  have := quasicategory_qcoh (ranSpread X BG)
  have := (isStableCategory_halfTwisted L).quasicategory
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨hF, χ, hχ, i, O', Loc, hi, hO', hLoc, hT⟩ := h
  obtain ⟨μO, μA, h₁, h₂, -, h₃, h₄⟩ := exists_ranSheaves hG hGd hη hL hS hO' A
  obtain ⟨c, hc⟩ := exists_isLeftAdjoint hG hGd hη hF
  obtain ⟨c₀, -, hc₀⟩ := exists_hasLanglandsLaws hG hGd hη hL hS hcoeff
  have e := (((h₁ _).1 hLoc).comp_iff hc).1 ((h₂ hχ hi _).1 hT)
  have e₀ := h₄ (e.trans (h₃ hA hcoeff hc₀).symm)
  obtain ⟨χ₀, hχ₀, Φ, i₀, ⟨hΦ, -, -, -, -, -, hce⟩, hs⟩ := hc₀
  obtain ⟨Ψ, hΨ, hΨc⟩ := hA
  obtain ⟨u, hu⟩ := exists_corepresentingEdge hΨ hΨc
    (SatakeTheory.CoarseFunctor.isRightAdjointOn_of_sections
      (isPerfectArtinStack_localSystems (X := X) hGd hη) hΦ.proj hce hs)
    hO (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso (𝟙 _)) (F := c)
    (by rwa [Category.id_comp, Category.comp_id])
  exact hc.exists_isInvertibleEdge hu

end LanglandsStatement

end
