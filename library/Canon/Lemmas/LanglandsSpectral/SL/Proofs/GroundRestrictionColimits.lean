import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Comparison
import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.ModuleComplexesColimit
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Preservation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionPolynomials
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PolynomialSiftedCompact

/-!
# Restriction to connective algebra objects keeps sifted colimits of polynomial algebras

Forgetting to complexes, followed by the maps out of the complex of a one-dimensional module, is
conservative and keeps the colimits of small sifted diagrams of polynomial algebra objects.  After
restriction it is corepresented by the polynomial algebra in one variable, so it keeps all small
sifted colimits of dg algebras; hence so does restriction, on diagrams of polynomial algebras
(Lurie, *Spectral algebraic geometry*, proof of Proposition 25.1.2.2).

## Main results

* `LanglandsSpectral.isColimitCocone_comp_groundRestriction_polynomial`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- **Restriction keeps the colimits of small sifted diagrams of polynomial algebras** when it
carries these algebras to their algebra objects and the variable gives a universal arrow to the
underlying complex of the restriction of the polynomial algebra in one variable. -/
theorem isColimitCocone_comp_groundRestriction_polynomial [Algebra ℚ k]
    {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
    (hN : AreNaturallyEquivalent (polynomialYoneda k ≫ G)
      (polynomialIncl k ≫ toAlgebraObjects k))
    {η : Edge ((moduleComplexes k).app (op ⦋0⦌)
        (nerveEquiv.symm (variablesModule (⟨1⟩ : PolynomialAlgebraCat k))))
      ((commutativeAlgebraForget (connectiveVectProj k)).app _ (G.app _
        ((polynomialYoneda k).app (op ⦋0⦌)
          (nerveEquiv.symm (AsSmall.up.obj (⟨1⟩ : PolynomialAlgebraCat k))))))}
    (hη : InfinityCat.IsUniversalArrow
      (d := (polynomialYoneda k).app (op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj (⟨1⟩ : PolynomialAlgebraCat k))))
      (G ≫ commutativeAlgebraForget (connectiveVectProj k)) η)
    (L : SSet.{u + 1}) (hL : ∀ n, Small.{u} (L.obj n)) (hs : IsSifted L)
    (q : L ⟶ smallNerve.{u} (PolynomialAlgebraCat k)) (h : L ⊗ Δ[1] ⟶ DGAlgebra k)
    (x : (DGAlgebra k) _⦋0⦌) (h₀ : ι₀ ≫ h = q ≫ polynomialYoneda k)
    (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ G) (G.app _ x) := by
  have := quasicategory_dgAlgebra k
  have hsm := isSymmetricMonoidal_connectiveVectProj k
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  have : Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_connectiveComplexes k
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨connectiveVect k, connectiveVectProj k, hsm⟩
  let W := commutativeAlgebraForget (connectiveVectProj k)
  let R : PolynomialAlgebraCat k := ⟨1⟩
  obtain ⟨g, θ, hθ, hg⟩ := exists_isColimitCocone_comp_variablesModule R
  -- restriction followed by the forgetful maps is corepresented by the polynomial algebra
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj SSet.kanComplexNerve.{u}) θ.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj SSet.kanComplexNerve.{u})
        (η.map g).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff θ (η.map g) e).2 he.symm
  have hP : (polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)) =
      CoherentNerve.vertexOf ((polynomialInclusion k).obj R) :=
    CoherentNerve.eq_vertexOf_obj _
  have hV : IsColimitCocone (h ≫ G ≫ W ≫ g) ((G ≫ W ≫ g).app _ x) := by
    have he' : IsUniversalArrow
        (d := (polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))
        ((G ≫ W) ≫ g) e := IsUniversalArrow.comp_of_compStruct hθ hη s
    have key : ∀ (v : (DGAlgebra k) _⦋0⦌)
        (e : Edge SSet.kanComplexNerve.point (((G ≫ W) ≫ g).app _ v)),
        v = CoherentNerve.vertexOf ((polynomialInclusion k).obj R) →
          IsUniversalArrow ((G ≫ W) ≫ g) e →
            IsColimitCocone (h ≫ (G ≫ W) ≫ g) (((G ≫ W) ≫ g).app _ x) := by
      rintro _ e rfl he
      exact isColimitCocone_comp_of_isUniversalArrow_polynomial R he hL hs hh
    simpa only [Category.assoc] using key _ e hP he'
  -- a colimit of the diagram of algebra objects which these maps keep
  have hB : InfinityCat.HasSiftedColimits.{u}
      (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    hasSiftedColimits_commutativeAlgebras (C := C)
      (isPresentablySymmetricMonoidal_connectiveVect k)
  have hW : InfinityCat.PreservesSiftedColimits.{u} W :=
    preservesSiftedColimits_commutativeAlgebraForget (C := C)
      (isPresentablySymmetricMonoidal_connectiveVect k) ‹_›
  obtain ⟨c, hc⟩ := hB L hL hs (q ≫ polynomialIncl k ≫ toAlgebraObjects k)
  have hc' := isColimitCocone_of_sset hc
  have hcW := InfinityCat.PreservesSiftedColimits.isColimitCocone_comp hW hL hs hc'
  have hc₀ : ι₀ ≫ coconeCylinder c ≫ W =
      q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k := by
    rw [← Category.assoc, ι₀_coconeCylinder, ← toAlgebraObjects_forget]
    simp only [Category.assoc, W]
  have hcg := hg L hL hs q _ _ hc₀ hcW
  have hd : AreNaturallyEquivalent (ι₀ ≫ coconeCylinder c) (ι₀ ≫ h ≫ G) := by
    rw [ι₀_coconeCylinder, ← Category.assoc ι₀ h, h₀, Category.assoc]
    exact hN.symm_of_quasicategory.comp_left q
  obtain ⟨c', z, hc'₀, hc'', hkeep⟩ := hc'.exists_of_areNaturallyEquivalent hd
  have hcons : IsConservative (W ≫ g) := fun a b f hf =>
    isConservative_commutativeAlgebraForget _
      (isConservative_of_isUniversalArrow (variableModuleEquiv k) hθ _ hf)
  refine isColimitCocone_comp_of_isConservative (areNaturallyEquivalent_refl (G ≫ W ≫ g)) hcons
    hh.1 hV hc'₀ hc'' (hkeep _ _ ?_)
  simpa only [Category.assoc, NatTrans.comp_app_apply] using hcg

end LanglandsSpectral

end
