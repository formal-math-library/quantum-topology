import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Relation
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.CirclePeriod
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Models
import Mathlib.Data.Rat.Star

/-!
# Families of bands

A closed two-cochain pulled back to a family of annuli is exact, as the annulus times the interval
is the circle up to homotopy.  So the value of primitives on the two rims less that of the cochain
on the annulus is the same for all members of a family with rims in two given spaces.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_annulusChain`: the chain of
  the annulus.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.value_eq_of_homotopy`: the value
  along a family. -/

open Set AlgebraicTopology SingularSimplex

open CategoryTheory Simplicial

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite

open TraceSquare

/-- The circle at the height `σ` of the annulus. -/
def annulusRim (σ : unitInterval) : C(Circle, unitInterval × Circle) :=
  ⟨fun z => (σ, z), by fun_prop⟩

/-- **The chain of the annulus.** -/
theorem exists_annulusChain : ∃ C : singularChain (unitInterval × Circle) 2,
    singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1 := by
  let G : C(ℝ × ℝ, unitInterval × Circle) :=
    ⟨fun p => (SingularCochain.clampI p.1, Circle.exp (2 * π * p.2)),
      (SingularCochain.clampI.continuous.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))⟩
  refine ⟨Finsupp.single (tri G (0, 0) (1, 0) (1, 1)) 1 -
      Finsupp.single (tri G (0, 0) (0, 1) (1, 1)) 1, ?_⟩
  have hside : seg G ((0, 0) : ℝ × ℝ) (1, 0) = seg G (0, 1) (1, 1) := seg_congr fun s _ => by
    simp [G]
  have hrim : ∀ σ : ℝ, ∀ r : unitInterval, SingularCochain.clampI σ = r →
      seg G ((σ, 0) : ℝ × ℝ) (σ, 1) = ofPath (loopPath (annulusRim r)) := fun σ r hr =>
    seg_eq_ofPath G _ _ (loopPath (annulusRim r)) fun t => by
      show (SingularCochain.clampI _, Circle.exp _) = (r, Circle.exp _)
      refine Prod.ext ?_ ?_
      · show SingularCochain.clampI _ = r
        rw [← hr]
        congr 1
        simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add]
        ring
      · show Circle.exp _ = Circle.exp _
        congr 1
        simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add]
        ring
  rw [map_sub, singularChainBoundary_single_tri G, singularChainBoundary_single_tri G, hside,
    hrim 1 1 SingularCochain.clampI_one, hrim 0 0 SingularCochain.clampI_zero]
  abel

/-- The value of a cochain on an image is that of its pull-back. -/
theorem linearCombination_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (φ : singularCochain Y ℚ n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (singularChainPush n f c) =
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ n f φ) c := by
  rw [linearCombination_singularChainPush]
  rfl

/-- The value of a coboundary on the annulus. -/
theorem linearCombination_coboundary_annulus {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (K : singularCochain (unitInterval × Circle) ℚ 1) :
    Finsupp.linearCombination ℤ (singularCoboundary ℚ (unitInterval × Circle) ℚ 1 K) C =
      loopValue K (annulusRim 1) - loopValue K (annulusRim 0) := by
  refine (linearCombination_singularCoboundaryTo (R := ℚ) 2 K C).trans ?_
  rw [hC, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul]
  rfl

/-- The annulus times the interval has no cohomology of degree two. -/
theorem subsingleton_cohomology_annulus_prod :
    Subsingleton (singularCohomologyB ℚ (unitInterval × unitInterval × Circle) ℚ 2) := by
  let p : C(unitInterval × unitInterval × Circle, Circle) :=
    ⟨fun q => q.2.2, continuous_snd.comp continuous_snd⟩
  let i : C(Circle, unitInterval × unitInterval × Circle) :=
    ⟨fun z => (0, 0, z), by fun_prop⟩
  have hH : (i.comp p).Homotopic (ContinuousMap.id (unitInterval × unitInterval × Circle)) :=
    ⟨{ toFun := fun q => (q.1 * q.2.1, q.1 * q.2.2.1, q.2.2.2)
       continuous_toFun := (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_fst.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
       map_zero_left := fun q => by simp [i, p]
       map_one_left := fun q => by simp }⟩
  have := FloerAnalysis.LoopSurgery.subsingleton_cohomology_circle (k := 2) le_rfl
  refine ⟨fun a b => ?_⟩
  have e : ∀ c : singularCohomologyB ℚ (unitInterval × unitInterval × Circle) ℚ 2,
      singularCohomologyB.map ℚ ℚ 2 p (singularCohomologyB.map ℚ ℚ 2 i c) = c := fun c => by
    rw [singularCohomologyB.map_map, singularCohomologyB.map_eq_of_homotopic ℚ ℚ 2 hH,
      singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← e a, ← e b, Subsingleton.elim (singularCohomologyB.map ℚ ℚ 2 i a)
    (singularCohomologyB.map ℚ ℚ 2 i b)]

variable {X M N : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]

/-- **The value along a family of bands.** -/
theorem value_eq_of_homotopy {ψ : singularCochain X ℚ 2}
    (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0) {jM : C(M, X)} {jN : C(N, X)}
    {ζM : singularCochain M ℚ 1} {ζN : singularCochain N ℚ 1}
    (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
    (hζN : singularCoboundary ℚ N ℚ 1 ζN = singularCochainMap ℚ ℚ 2 jN ψ)
    (H : C(unitInterval × unitInterval × Circle, X)) (lM : C(unitInterval × Circle, M))
    (fN : C(unitInterval × Circle, N)) (h₀ : ∀ r z, H (r, 0, z) = jM (lM (r, z)))
    (h₁ : ∀ r z, H (r, 1, z) = jN (fN (r, z)))
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1) :
    loopValue ζN (fN.comp (annulusRim 0)) - loopValue ζM (lM.comp (annulusRim 0)) -
        Finsupp.linearCombination ℤ ψ
          (singularChainPush 2 (H.comp ⟨fun q => (0, q), by fun_prop⟩) C) =
      loopValue ζN (fN.comp (annulusRim 1)) - loopValue ζM (lM.comp (annulusRim 1)) -
        Finsupp.linearCombination ℤ ψ
          (singularChainPush 2 (H.comp ⟨fun q => (1, q), by fun_prop⟩) C) := by
  obtain ⟨K, hK⟩ : ∃ K, singularCoboundary ℚ (unitInterval × unitInterval × Circle) ℚ 1 K =
      singularCochainMap ℚ ℚ 2 H ψ := by
    have hc : singularCoboundary ℚ (unitInterval × unitInterval × Circle) ℚ 2
        (singularCochainMap ℚ ℚ 2 H ψ) = 0 := by
      rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 H, hψ, map_zero]
    have h0 : (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hc⟩ :
        singularCohomologyB ℚ (unitInterval × unitInterval × Circle) ℚ 2) = 0 :=
      @Subsingleton.elim _ subsingleton_cohomology_annulus_prod _ _
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact mem_singularCoboundaries_succ_iff.1 (Submodule.mem_comap.1 h1)
  let slice : unitInterval → C(unitInterval × Circle, unitInterval × unitInterval × Circle) :=
    fun r => ⟨fun q => (r, q), by fun_prop⟩
  let side : unitInterval → C(unitInterval × Circle, unitInterval × unitInterval × Circle) :=
    fun σ => ⟨fun q => (q.1, σ, q.2), by fun_prop⟩
  have hpush : ∀ r, Finsupp.linearCombination ℤ ψ (singularChainPush 2 (H.comp (slice r)) C) =
      loopValue K ((side 1).comp (annulusRim r)) - loopValue K ((side 0).comp (annulusRim r)) := by
    intro r
    rw [linearCombination_push, singularCochainMap_comp, LinearMap.comp_apply, ← hK,
      singularCochainMap_singularCoboundary ℚ ℚ 1 (slice r),
      linearCombination_coboundary_annulus hC, loopValue_map, loopValue_map]
    rfl
  have key : ∀ {Z : Type} [TopologicalSpace Z] {j : C(Z, X)} {ζ : singularCochain Z ℚ 1}
      (g : C(unitInterval × Circle, Z)) (σ : unitInterval),
      singularCoboundary ℚ Z ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ →
      H.comp (side σ) = j.comp g →
      loopValue ζ (g.comp (annulusRim 1)) - loopValue K ((side σ).comp (annulusRim 1)) =
        loopValue ζ (g.comp (annulusRim 0)) - loopValue K ((side σ).comp (annulusRim 0)) := by
    intro Z _ j ζ g σ hζ he
    have hd : singularCoboundary ℚ (unitInterval × Circle) ℚ 1
        (singularCochainMap ℚ ℚ 1 g ζ - singularCochainMap ℚ ℚ 1 (side σ) K) = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 g, hζ,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 (side σ), hK, ← LinearMap.comp_apply,
        ← singularCochainMap_comp, ← LinearMap.comp_apply, ← singularCochainMap_comp, he, sub_self]
    have h := linearCombination_coboundary_annulus hC
      (singularCochainMap ℚ ℚ 1 g ζ - singularCochainMap ℚ ℚ 1 (side σ) K)
    rw [hd, Finsupp.linearCombination_zero_apply] at h
    simp only [loopValue, Pi.sub_apply] at h
    simp only [← loopValue_map (R := ℚ)]
    simp only [loopValue]
    linarith
  have hN := key fN 1 hζN (ContinuousMap.ext fun q => h₁ q.1 q.2)
  have hM := key lM 0 hζM (ContinuousMap.ext fun q => h₀ q.1 q.2)
  show _ - _ - Finsupp.linearCombination ℤ ψ (singularChainPush 2 (H.comp (slice 0)) C) =
    _ - _ - Finsupp.linearCombination ℤ ψ (singularChainPush 2 (H.comp (slice 1)) C)
  rw [hpush 0, hpush 1]
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
