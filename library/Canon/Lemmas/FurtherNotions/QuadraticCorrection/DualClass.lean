/-
A class of degree one is determined by its Poincaré dual.
-/
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.MixedLemmas.Duality.All
import Canon.Lemmas.Torsion.Bridge

/-!
# Poincaré duality in degree one is injective

On a closed oriented 3-manifold every loop has a dual integral 2-cocycle: its cup product with a
1-cocycle has on a fundamental cycle the value of the 1-cocycle on the loop.  So a class of degree
one is determined by its Poincaré dual.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_cocycle_cup_eq_evalLoop`: loops as cup products.
* `FurtherNotions.QuadraticCorrection.eq_of_isPoincareDual`: duality is injective.
* `FurtherNotions.QuadraticCorrection.add_eq_of_isPoincareDual`: duality is additive.
-/

open AlgebraicTopology Set MixedLemmas.Duality CGP.IsQuadraticLinkingValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Loops as cup products.**  For every loop some integral two-cocycle has with every
one-cocycle the cup product whose value on a fundamental cycle is the value on the loop. -/
theorem exists_cocycle_cup_eq_evalLoop (o : Manifold.Orientation (𝓡 3) M) {x : M}
    (γ : Path x x) :
    ∃ φ : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 φ = 0 ∧
      ∀ {A : Type} [AddCommGroup A] (a : singularCocyclesB ℤ M A 1) (μ : singularChain M 3),
        Manifold.IsFundamentalCycle o μ →
          Finsupp.linearCombination ℤ
              (cochainCupAux (LinearMap.lsmul ℤ A) 2 1 3 φ (a : singularCochain M A 1)) μ =
            singularCohomologyB.evalLoop ℤ A γ (Submodule.Quotient.mk a) := by
  have hO := Manifold.isOrientation_isLocalCycleAt o (n := 3) finrank_euclideanSpace_fin
    (by norm_num) fun _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨α, hα⟩ := (hasDuality_of_isOpen hO (by norm_num) isOpen_univ).exists_isDual
    (p := 1) (q := 2) rfl (Finsupp.single (SingularSimplex.ofPath γ) 1)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) (by
      rw [singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
        SingularSimplex.δ_one_ofPath]
      simp)
  obtain ⟨K, hK, -, hαK, -⟩ := id hα
  refine ⟨α, hαK.2, fun {A} _ a μ hμ => ?_⟩
  have hμ' : IsOrientedFundamentalChain (fun z x => Manifold.IsLocalCycleAt o z x) univ μ := by
    refine ⟨?_, fun x _ => hμ.2.2 x BoundarylessManifold.isInteriorPoint⟩
    rw [compl_univ, ← ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)]
    exact hμ.2.1
  have hμ0 : singularChainBoundary M 3 μ = 0 := by
    have h := hμ'.1
    rw [compl_univ] at h
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
    exact (mem_singularChainsIn_iff _).1 h σ hσ (stdSimplex.vertex 0)
  obtain ⟨w, -, hwα⟩ := hα.sub_mem_boundariesIn hO isOpen_univ rfl isCompact_univ subset_rfl
    (relativeCocycles_compl_mono (subset_univ K) hαK)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hμ'
  have h1 := congrArg (Finsupp.linearCombination ℤ a.1) hwα
  rw [map_sub, Finsupp.linearCombination_single, one_smul,
    ← linearCombination_singularCoboundary_eq (R := ℤ),
    show singularCoboundary ℤ M A 1 a.1 = 0 from a.2, Finsupp.linearCombination_zero,
    LinearMap.zero_apply, linearCombination_capChain] at h1
  rw [singularCohomologyB.evalLoop_mk, ← sub_eq_zero.1 h1.symm]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.lsmul ℤ A) (p := 2) (q := 1)
      (LinearMap.mem_ker.2 hαK.2) a.2)
  have h : Finsupp.linearCombination ℤ (singularCoboundary ℤ M A 2 η) μ = 0 := by
    rw [linearCombination_singularCoboundary_eq, hμ0, map_zero]
  rw [hη] at h
  simp only [Finsupp.linearCombination_apply, Pi.sub_apply, smul_sub, Finsupp.sum_sub] at h ⊢
  refine (sub_eq_zero.1 h).trans (Finsupp.sum_congr fun s _ => ?_)
  rw [Pi.smul_apply, cochainCupAux_apply]
  norm_num

variable {A : Type} [AddCommGroup A]

/-- The value of a class on a loop is a homomorphism on the Poincaré dual. -/
theorem exists_evalLoop_eq (o : Manifold.Orientation (𝓡 3) M) {x : M} (γ : Path x x) :
    ∃ g : SecondHomology M A →+ A, ∀ {u : singularCohomologyB ℤ M A 1} {y : SecondHomology M A},
      IsPoincareDual o u y → singularCohomologyB.evalLoop ℤ A γ u = g y := by
  obtain ⟨φ, hφ, hval⟩ := exists_cocycle_cup_eq_evalLoop o γ
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} A))).obj (TopCat.of M)
  let e := (singularCoeffChainEquivFinsupp.{0, 0, 0} ℤ M (ULift.{0} A) 2).toAddEquiv
  let ev : K.X 2 →+ A := (Finsupp.liftAddHom fun σ => ((φ σ • AddMonoidHom.id A).comp
      AddEquiv.ulift.toAddMonoidHom)).comp e.toAddMonoidHom
  let p : K.cycles 2 →+ SecondHomology M A := (K.homologyπ 2).hom.toAddMonoidHom
  have hp : Function.Surjective p :=
    (ModuleCat.epi_iff_surjective _).1 (inferInstance : CategoryTheory.Epi (K.homologyπ 2))
  let f : K.cycles 2 →+ A := ev.comp (K.iCycles 2).hom.toAddMonoidHom
  have hf : p.ker ≤ f.ker := fun z hz => by
    obtain ⟨c, hc⟩ := (Torsion.homologyπ_eq_zero_iff K 2 z).1 hz
    show ev ((K.iCycles 2).hom z) = 0
    rw [← hc]
    refine (sum_d_eq_sum_singularCoboundary 2 φ c).trans ?_
    rw [hφ]
    simp
  refine ⟨AddMonoidHom.liftOfSurjective p hp ⟨f, hf⟩, ?_⟩
  rintro u _ ⟨μ, a, z, hμ, rfl, hz, rfl⟩
  rw [← hval a μ hμ, ← sum_capChainWith, ← hz]
  exact (AddMonoidHom.liftOfRightInverse_comp_apply p _ _ ⟨f, hf⟩ z).symm

/-- **Poincaré duality is injective in degree one.** -/
theorem eq_of_isPoincareDual {o : Manifold.Orientation (𝓡 3) M}
    {u u' : singularCohomologyB ℤ M A 1} {y : SecondHomology M A} (h : IsPoincareDual o u y)
    (h' : IsPoincareDual o u' y) : u = u' :=
  sub_eq_zero.1 (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M A _ fun _ γ => by
    obtain ⟨g, hg⟩ := exists_evalLoop_eq (A := A) o γ
    rw [map_sub, hg h, hg h', sub_self])

/-- **Poincaré duality is additive in degree one.** -/
theorem add_eq_of_isPoincareDual {o : Manifold.Orientation (𝓡 3) M}
    {u u' u'' : singularCohomologyB ℤ M A 1} {y y' : SecondHomology M A}
    (h : IsPoincareDual o u y) (h' : IsPoincareDual o u' y') (h'' : IsPoincareDual o u'' (y + y')) :
    u + u' = u'' :=
  sub_eq_zero.1 (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M A _ fun _ γ => by
    obtain ⟨g, hg⟩ := exists_evalLoop_eq (A := A) o γ
    rw [map_sub, map_add, hg h, hg h', hg h'', map_add, sub_self])

end FurtherNotions.QuadraticCorrection

end
