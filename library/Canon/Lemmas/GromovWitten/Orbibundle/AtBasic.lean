/-
The Thom cocycle of the homotopy quotient of an orbibundle, on its total space.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Euler
import Canon.Lemmas.GromovWitten.Orbibundle.ThomCocycle
import Canon.Lemmas.OpenCochains.Thom.PositiveSimplex

/-!
# The Thom cocycle of the total space

A space is the part of its homotopy quotient over one sequence.  The Thom class of the homotopy
quotient of an orbibundle restricts to a Thom cocycle of the total space, and a polynomial over the
cohomology of the base to its constant coefficient.

## Main definitions

* `GromovWitten.atBasic`: a space as a part of its homotopy quotient.
* `GromovWitten.Orbibundle.thomCocycle`.

## Main results

* `GromovWitten.pullback_atBasic_ofPolynomial`: the constant coefficient.
* `GromovWitten.Orbibundle.isThomCocycle_thomCocycle`.
* `GromovWitten.Orbibundle.coeff_zero_eulerPolynomial`.
-/

open Set Topology AlgebraicTopology CategoryTheory Simplicial Opposite StableMappingClass.Recon
  StableMappingClass.Moduli OpenCochains Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]

/-- A space as a part of its homotopy quotient. -/
def atBasic : C(P, HomotopyQuotient Unit P) :=
  toHomotopyQuotient.comp (prodSection P fun _ => NonzeroSeq.basic)

end

variable {B : Type} [TopologicalSpace B]

/-- The constant coefficient of a polynomial over the cohomology of a space. -/
theorem pullback_atBasic_ofPolynomial (f : (ComplexCohomology B)[X]) :
    ComplexCohomology.pullback (atBasic (Still B)) (ofPolynomial B f) =
      (f.coeff 0 : ComplexCohomology B) := by
  have h : ∀ x, ComplexCohomology.pullback (atBasic (Still B)) x =
      ComplexCohomology.pullback (prodSection (Still B) fun _ : Unit => NonzeroSeq.basic)
        (ComplexCohomology.pullback toHomotopyQuotient x) := fun x =>
    (singularCohomologyRingMap_map _ _ _ _).symm
  rw [← f.divX_mul_X_add, map_add, map_add, map_mul, map_mul, ofPolynomial_X, h (parameter B),
    pullback_parameter, map_zero, mul_zero, zero_add, ofPolynomial_C, coeff_add, mul_coeff_zero,
    coeff_X_zero, mul_zero, zero_add, coeff_C_zero]
  refine (singularCohomologyRingMap_map _ _ _ _).trans ?_
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _

namespace Orbibundle

variable {D m : ℕ} {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- A vector which is not zero is not zero in the homotopy quotient. -/
theorem mapsTo_atBasic : MapsTo (atBasic E.Total) (range E.zero)ᶜ (range E.borelZero)ᶜ := by
  rintro x hx ⟨b, hb⟩
  obtain ⟨⟨c, e⟩, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hb.symm
  have h1 : E.scale (t.1 ()) (E.zero c) = x := congrArg Prod.fst ht
  exact hx ⟨c, (E.scale_zero _ c).symm.trans h1⟩

variable [CompactSpace B] [Nonempty B]

/-- The Thom cocycle of the homotopy quotient, on the total space. -/
def thomCocycle : relativeCocycles ℂ E.Total ℂ (range E.zero)ᶜ (2 * m + 1 + 1) :=
  relativeCocycleMap ℂ ℂ _ (atBasic E.Total) E.mapsTo_atBasic E.borelThom

/-- The Thom cocycle restricts to the class of the origin of the fibres. -/
theorem map_fibre_thomCocycle (b : B) (x : ↥(E.orbiChart b).source) :
    relativeCohomology.map ℂ ℂ (2 * (m + 1)) ((E.orbiChart b).fibre x)
      ((E.orbiChart b).mapsTo_fibre x) (Submodule.Quotient.mk E.thomCocycle) =
      originClass ℂ m := by
  obtain ⟨j, y, hy, hz⟩ := E.borelAtlas.cover (baseSlice chart b 0 (x.1, 0))
  obtain ⟨A, hA⟩ := E.exists_linear_totalSlice (b := b) (q := (x.1, 0)) x.2 hy.1 hz.symm
  let L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) := A
  let l : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ) := L
  let g := (E.borelAtlas.chart j).fibre ⟨y, hy⟩
  have hb : NonzeroSeq.basic = hyperplaneSeq (0 : Hyperplane 0) :=
    Subtype.ext (zero_add (basicSeq 0)).symm
  have e : (atBasic E.Total).comp ((E.orbiChart b).fibre x) = g.comp l := by
    ext v
    refine Eq.trans ?_ (hA v)
    exact congrArg (fun e => toHomotopyQuotient (ι := Unit)
      ((E.chartAt b).toFun (x.1, v), fun _ => e)) hb
  have hl : MapsTo l {0}ᶜ {0}ᶜ := mapsTo_linear_compl_zero A.injective
  have hg := (E.borelAtlas.chart j).mapsTo_fibre ⟨y, hy⟩
  have hc : MapsTo (g.comp l) {0}ᶜ (range E.borelZero)ᶜ := hg.comp hl
  have hT : (Submodule.Quotient.mk E.borelThom :
      relativeCohomology ℂ (HomotopyQuotient Unit E.Total) ℂ (range E.borelZero)ᶜ (2 * (m + 1))) =
      E.borelAtlas.thomClass ℂ := Quotient.out_eq _
  refine (congrArg (relativeCohomology.map ℂ ℂ (2 * (m + 1)) _ _)
    (relativeCohomology.map_mk ℂ ℂ (2 * (m + 1)) _ E.mapsTo_atBasic E.borelThom).symm).trans ?_
  rw [hT, relativeCohomology.map_map ℂ ℂ (2 * (m + 1)) _ _ _ _ _ (e ▸ hc),
    relativeCohomology.map_congr ℂ ℂ (2 * (m + 1)) _ hc e,
    ← relativeCohomology.map_map ℂ ℂ (2 * (m + 1)) _ _ hg hl, E.borelAtlas.map_fibre_thomClass,
    map_linear_eq ℂ A.injective]

/-- The product with the Thom cocycle is an isomorphism. -/
theorem hasThomIso_thomCocycle : HasThomIso E.proj E.thomCocycle :=
  E.orbiAtlas.hasThomIso _ (E.orbiAtlas.eq_thomClass fun _ => E.map_fibre_thomCocycle _)

/-- **The Thom cocycle of the total space.** -/
theorem isThomCocycle_thomCocycle : E.IsThomCocycle E.thomCocycle.1 where
  isRelCocycleOn := by
    refine ⟨?_, fun σ _ => ?_⟩
    · rw [← compl_eq_univ_sdiff]
      exact mem_relativeCochains_iff_isVanishingOn.1 E.thomCocycle.2.1
    · exact congrFun E.thomCocycle.2.2 σ
  apply_eq_one b p hp s hs := by
    let x : ↥(E.orbiChart b).source := ⟨0, (E.chartAt b).zero_mem⟩
    refine Eq.trans ?_ (apply_eq_one_of_originClass (relativeCocycleMap ℂ ℂ _ _
      ((E.orbiChart b).mapsTo_fibre x) E.thomCocycle) ((relativeCohomology.map_mk ℂ ℂ _ _ _
        _).symm.trans (E.map_fibre_thomCocycle b x)) hp
      (s := SingularSimplex.ofMap (SingularSimplex.affine p)) fun t => by
        rw [SingularSimplex.toMap_ofMap])
    refine congrArg E.thomCocycle.1 ?_
    refine (SingularSimplex.ofMap_toMap s).symm.trans ?_
    exact congrArg SingularSimplex.ofMap (ContinuousMap.ext (f := SingularSimplex.toMap s)
      (g := ((E.orbiChart b).fibre x).comp (SingularSimplex.affine p)) hs)

/-- **The constant coefficient** of the equivariant Euler class is the Euler class. -/
theorem coeff_zero_eulerPolynomial : E.eulerPolynomial.coeff 0 =
    ComplexCohomology.of (2 * m + 1 + 1) (eulerClass E.zero E.thomCocycle) := by
  rw [← pullback_atBasic_ofPolynomial, eulerPolynomial, ofPolynomial_toPolynomial,
    ComplexCohomology.of, DirectSum.lof_eq_of]
  refine (singularCohomologyRingMap_of _ _ _ _).trans (congrArg _ ?_)
  refine (singularCohomologyB.map_map _ _ _ _).trans ?_
  exact (singularCohomologyB.map_map _ (atBasic E.Total) E.zero (absoluteClass E.borelThom)).symm

end Orbibundle

end GromovWitten
