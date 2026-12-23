import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints

/-!
# Sections through a point of a prestack over the points of an algebra

A point of a prestack over the points of an algebra `R`, sitting over `R` with an invertible
parameter, extends to a section: each point of `R` is sent to a chosen pushforward of the point.
So translation chains give sections of the chains of steps over the translation point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.exists_section_of_point`: the section through a point.
* `LanglandsTheory.Translations.exists_translationSectionFunctor`: the translation sections.
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}

/-- **The section through a point.**  A point with invertible parameter gives a section which
receives from it a morphism over every point of `R`. -/
theorem exists_section_of_point
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (w : W.obj) (ρ : R ≅ W.p.obj w) (hw : ClassicalPrestack.valueAt P w = ρ.hom) :
    ∃ G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory,
      G.comp P = BasedFunctor.id _ ∧ ∀ a : (coyoneda.obj (op R)).Elements,
        ∃ (φ : w ⟶ G.obj a) (e : W.p.obj (G.obj a) = a.1),
          ρ.hom ≫ W.p.map φ ≫ eqToHom e = a.2 := by
  let α : coyoneda.obj (op R) ⟶ coyoneda.obj (op (W.p.obj w)) := coyoneda.map ρ.inv.op
  refine ⟨(ClassicalPrestack.ofFunctorMap α).comp (pointsTo w), ?_, fun a => ?_⟩
  · refine ClassicalPrestack.ext_of_valueAt fun a => ?_
    refine (congrArg (fun H => ClassicalPrestack.valueAt
      ((ClassicalPrestack.ofFunctorMap α).comp H) a) (pointsTo_comp_eq w P)).trans ?_
    rw [hw]
    refine (congrArg (fun f : R ⟶ a.1 => (coyoneda.obj (op R)).map (𝟙 a.1) f)
      (show ρ.hom ≫ ρ.inv ≫ a.2 = a.2 by simp)).trans ?_
    rfl
  · refine ⟨pointLiftHom w ⟨a.1, ρ.inv ≫ a.2⟩, obj_pointLift w ⟨a.1, ρ.inv ≫ a.2⟩, ?_⟩
    have key : ∀ {A B : CommAlgCat.{u} k} (f : R ⟶ A) (m : W.p.obj w ⟶ B) (e : A = B),
        m = (ρ.inv ≫ f) ≫ eqToHom e → ρ.hom ≫ m ≫ eqToHom e.symm = f := by
      rintro A B f m rfl rfl
      simp
    exact key a.2 _ (obj_pointLift w ⟨a.1, ρ.inv ≫ a.2⟩).symm (map_pointLiftHom w _)

end LanglandsTheory

namespace LanglandsTheory.Translations

open AlgebraicGeometry ClassicalLanglands LanglandsStatement InfinityCat FactorisationOperation
open LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (v : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Translation chains give sections** of the chains of steps over the point of their sum: over
each point of `R` the section receives a morphism from the translation chain. -/
theorem exists_translationSectionFunctor (l : Fin (p + 1) → (Λ →+ ℤ)) {c : Λ →+ ℤ}
    (hl : ∑ a, l a = c) :
    ∃ G : (ClassicalPrestack.ofFunctor (coyoneda.obj
          (op (translationPoint (k := k) (X := X) P v c).1.algebra))).toBasedCategory ⥤ᵇ
        (stepSlice p (translationPoint P v c)).toBasedCategory,
      G.comp (stepSliceParams p (translationPoint P v c)) = BasedFunctor.id _ ∧
      ∀ a, ∃ w : (stepSlice p (translationPoint P v c)).obj,
        w.1 = translationChain P v l ∧ Nonempty (w ⟶ G.obj a) := by
  obtain ⟨w, h, hw, -⟩ := exists_translationSection P v l hl
  obtain ⟨G, hG, hφ⟩ := exists_section_of_point (stepSliceParams p (translationPoint P v c)) w
    (eqToIso (congrArg (fun z : ChainFibre k H X (stepsOperation p) => z.1.algebra) h.symm)) hw
  exact ⟨G, hG, fun a => ⟨w, h, ⟨(hφ a).choose⟩⟩⟩

end LanglandsTheory.Translations

end
