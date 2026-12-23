import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Extension
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.AlgebrasAgree.Proofs

/-!
# Dg algebras as algebra objects of connective complexes

A map from semifree dg algebras to the commutative algebra objects of connective complexes that
is conservative, is fully faithful out of polynomial algebras, carries them to their algebra
objects and keeps the colimits of small sifted diagrams of them is an equivalence: every algebra
object is such a colimit, since these objects are the animated algebras (Lurie, *Spectral
algebraic geometry*, Proposition 25.1.2.2).

## Main results

* `LanglandsSpectral.isEquivalence_of_polynomialObjects`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve)
open CobordismGeneral.Localisation (natEquiv_comp_left natEquiv_comp_right natEquiv_trans
  natEquiv_symm)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u}

/-- A diagram of polynomial algebras in the lift of a small simplicial set comes from their
nerve. -/
theorem exists_eq_polynomialDiagram [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
    (p : K ⟶ nerve (PolynomialAlgebraCat k)) :
    ∃ q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ smallNerve.{u} (PolynomialAlgebraCat k),
      q ≫ polynomialYoneda k = polynomialDiagram p := by
  refine ⟨{ app := fun d => ↾fun σ =>
      ((p.app d σ.down : ComposableArrows _ d.unop.len) ⋙ AsSmall.up :
        ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len)
            naturality := fun d d' θ => ?_ }, ?_⟩
  · ext σ
    exact congrArg (fun x : ComposableArrows (PolynomialAlgebraCat k) d'.unop.len =>
      (x ⋙ AsSmall.up : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) _))
      (NatTrans.naturality_apply p θ σ.down)
  · ext d σ
    rfl

variable [Field k] [CharZero k]

/-- **Dg algebras are the algebra objects of connective complexes.**  A conservative map to
these objects that is fully faithful out of polynomial algebras, carries them to their algebra
objects and keeps the colimits of small sifted diagrams of them is an equivalence. -/
theorem isEquivalence_of_polynomialObjects [Algebra ℚ k]
    {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
    (hGc : IsConservative G)
    (hG : AreNaturallyEquivalent (polynomialYoneda k ≫ G)
      (polynomialIncl k ≫ toAlgebraObjects k))
    (hff : ∀ a y, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap G (CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) y))
    (hcol : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)), IsSifted K →
      ∀ (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k)) (h : K ⊗ Δ[1] ⟶ DGAlgebra k) x,
        ι₀ ≫ h = q ≫ polynomialYoneda k → IsColimitCocone h x →
          IsColimitCocone (h ≫ G) (G.app _ x)) :
    IsEquivalence G := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hsm := isSymmetricMonoidal_connectiveVectProj k
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  obtain ⟨⟨j, hj, -, -, Φ, hΦ, hΦj, hΦe, -, -, -⟩, -⟩ :=
    animatedAlgebras_agree_with_dgAlgebras_proved k
  obtain rfl : j = toAlgebraObjects k :=
    (cancel_mono (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι).1
      (hj.trans (toAlgebraObjects_ι (k := k)).symm)
  -- polynomial algebras go to their algebra objects along animated algebras
  have e : SSet.NatEquiv ((polynomialYoneda k ≫ toAnimated k) ≫ Φ) (polynomialYoneda k ≫ G) := by
    refine natEquiv_trans (natEquiv_symm (natEquiv_comp_right
      (areNaturallyEquivalent_iff_natEquiv.1 (areNaturallyEquivalent_polynomialIncl k)) Φ)) ?_
    rw [Category.assoc]
    exact natEquiv_trans hΦj (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hG))
  refine isEquivalence_of_colimit_generated G hGc
    (Set.range fun a => CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) ?_ fun z => ?_
  · rintro _ ⟨a, rfl⟩ y
    exact hff a y
  obtain ⟨-, -, Ψ, -, hΨ⟩ := hΦe
  obtain ⟨j₀⟩ := vertexIso_app_of_areNaturallyEquivalent hΨ z
  let F := Ψ.app _ z
  obtain ⟨K, hK, p, h, h₀, hh⟩ :=
    exists_sifted_polynomialDiagram F (isSifted_comma_polynomial k F)
  obtain ⟨q, hq⟩ := exists_eq_polynomialDiagram p
  let R : SemifreeObj k := ⟨cellAlgebra p, isSemifree_cellAlgebra⟩
  let c : PointsFamily p (cycleAlgebra R.1) := cellPoints p
  have hc : IsColimitCocone (pointsCocone c) (CoherentNerve.vertexOf R) :=
    isColimitCocone_pointsCocone c fun S =>
      (cellularCellPoints p).isWeakEquivalence_mapsToPoints S.1
  have hc₀ : ι₀ ≫ pointsCocone c = q ≫ polynomialYoneda k := (ι₀_pointsCocone c).trans hq.symm
  have hKs : ∀ n, Small.{u} ((SSet.uliftFunctor.{u + 1, u}.obj K).obj n) := fun n =>
    inferInstanceAs (Small.{u} (ULift.{u + 1} (K.obj n)))
  have hKu : IsSifted (SSet.uliftFunctor.{u + 1, u}.obj K) := (isSifted_ulift_iff.{u + 1, u} K).2 hK
  have hcG := hcol _ hKs hKu q _ _ hc₀ hc
  have hΦh := PreservesSiftedColimits.isColimitCocone_comp hΦ hKs hKu hh
  have he : AreNaturallyEquivalent (ι₀ ≫ h ≫ Φ) (q ≫ polynomialYoneda k ≫ G) := by
    rw [areNaturallyEquivalent_iff_natEquiv, ← Category.assoc ι₀, h₀, ← hq]
    simpa only [Category.assoc] using natEquiv_comp_left q e
  obtain ⟨h', h'₀, hh'⟩ := hΦh.exists_of_areNaturallyEquivalent_of_apex he
  obtain ⟨i⟩ := hcG.nonempty_iso_of_isIso hh'
    (show ι₀ ≫ pointsCocone c ≫ G = q ≫ polynomialYoneda k ≫ G by
      rw [← Category.assoc, hc₀, Category.assoc]) h'₀ (Iso.refl _)
  obtain ⟨v, hv⟩ := exists_isInvertibleEdge_of_iso (i ≪≫ j₀)
  refine ⟨_, pointsCocone c, _, fun z => ?_, hc, hcG, v, hv⟩
  · rw [ι₀_pointsCocone]
    refine ⟨nerveEquiv (p.app _ z.down), Eq.trans ?_
      (CoherentNerve.eq_vertexOf_obj ((polynomialDiagram p).app _ z)).symm⟩
    rfl

end LanglandsSpectral

end
