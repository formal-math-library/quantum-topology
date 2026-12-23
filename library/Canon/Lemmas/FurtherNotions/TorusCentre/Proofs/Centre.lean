/-
The centre of the quantised character variety of the torus.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.IntegralFractions
import Canon.Lemmas.StatementNotions.CentreHigher.Proofs.Centre
import Canon.Lemmas.StatementNotions.CommutingPairs.ClassicalDensity

/-!
# The centre of the quantised character variety of the torus

If the central elements are fractions of functions on the character variety and there is no torsion,
then they are functions: the fractions are integral, and the character variety is normal.

## Main results

* `FurtherNotions.TorusCentre.center_le_range`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open Polynomial ShortProofs ShortProofs.GoodLocus StatementNotions StatementNotions.CommutingPairs
open SatakeCategory

noncomputable section

namespace FurtherNotions.TorusCentre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- **Integral fractions** of functions on the character variety of the torus are functions. -/
theorem dvd_of_eval_scaleRoots (G : ReductiveDatum I Λ)
    {s r : CoordinateRing (ClassicalFunctions G) 1}
    {p : (CoordinateRing (ClassicalFunctions G) 1)[X]} (hp : p.Monic)
    (h : (p.scaleRoots s).eval r = 0) : s ∣ r := by
  classical
  obtain ⟨φ₀, -, ⟨T⟩⟩ := exists_triangularFrame G
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  have hH : HopfAlgebra.IsReductive ℂ (ClassicalFunctions G) :=
    isReductive_of_isActSemisimple (SurfaceRelations.isActSemisimple_of_hasStableComplements
      (hasStableComplements_classicalFunctions G))
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  let v : CoordinateRing (ClassicalFunctions G) 1 →+* RepRing (ClassicalFunctions G) 1 :=
    (CoordinateRing (ClassicalFunctions G) 1).val.toRingHom
  have h1 : ((p.map v).scaleRoots (v s)).eval (v r) = 0 := by
    nontriviality RepRing (ClassicalFunctions G) 1
    rw [← map_scaleRoots _ _ _ (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), eval_map,
      eval₂_at_apply, h, map_zero]
  obtain ⟨c, hc, h2⟩ := exists_eq_mul F hH hμ s.2 r.2 (hp.map v) h1
  exact ⟨⟨c, hc⟩, Subtype.ext h2⟩

/-- **The centre of the quantised character variety of the torus** consists of the values of the
quantum Frobenius, if its elements are fractions and there is no torsion. -/
theorem center_le_range (hGq : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D)
    (hFrS : IsReducedFrobeniusMap D 1 FrS)
    (hfrac : ∀ z ∈ Subalgebra.center ℂ (quantumCharacterVariety D 1),
      ∃ s ∈ nonZeroDivisors (CoordinateRing (ClassicalFunctions G) 1), ∃ r, FrS s * z = FrS r)
    (htors : ∀ s ∈ nonZeroDivisors (CoordinateRing (ClassicalFunctions G) 1),
      ∀ z : quantumCharacterVariety D 1, FrS s * z = 0 → z = 0) :
    Subalgebra.center ℂ (quantumCharacterVariety D 1) ≤ FrS.range := by
  intro z hz
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hc := CentreHigher.mul_comm_of_isReducedFrobeniusMap hb hFrS
  have := Fact.mk hGq.isFrobeniusOrder
  have hinj := FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb 1 hFrS
  let _ := FrS.toRingHom.toAlgebra' hc
  have : Module.Finite (CoordinateRing (ClassicalFunctions G) 1) (quantumCharacterVariety D 1) :=
    QuantumReduction.moduleFinite_quantumCharacterVariety hGq.isFrobeniusOrder hb hc hFrS
  obtain ⟨s, hs, r, hr⟩ := hfrac z hz
  obtain ⟨p, hp, hpz⟩ := IsIntegral.of_finite (CoordinateRing (ClassicalFunctions G) 1) z
  have h1 : (p.scaleRoots s).eval r = 0 := by
    refine hinj (Eq.trans ?_ (map_zero FrS).symm)
    have h := scaleRoots_eval₂_mul_of_commute FrS.toRingHom z s (hc _ z)
      (p := p) fun a b => hc a _
    rw [show eval₂ FrS.toRingHom z p = 0 from hpz, mul_zero] at h
    exact (eval₂_at_apply FrS.toRingHom _).symm.trans
      ((congrArg (fun x => eval₂ FrS.toRingHom x _) hr.symm).trans h)
  obtain ⟨c, rfl⟩ := dvd_of_eval_scaleRoots G hp h1
  refine ⟨c, (sub_eq_zero.1 (htors s hs _ ?_)).symm⟩
  rw [mul_sub, hr, map_mul]
  exact sub_self _

end FurtherNotions.TorusCentre
