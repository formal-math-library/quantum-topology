import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Annulus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Section

/-!
# A common disc

A loop of the exterior which bounds a disc there has the disc times the interval between the two
ends.  A two-cocycle is exact on it, so the values of the two primitives on the two rims differ by
that of the cocycle on the band of the rim.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.value_eq_zero_of_commonDisc`.
-/

open Set Metric AlgebraicTopology SingularSimplex FloerAnalysis

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite

/-- A disc times the interval has no cohomology of degree two. -/
theorem subsingleton_cohomology_disc_prod :
    Subsingleton (singularCohomologyB ℚ (unitInterval × closedBall (0 : ℂ) 1) ℚ 2) := by
  let i : C(Circle, unitInterval × closedBall (0 : ℂ) 1) :=
    ContinuousMap.const _ (0, ⟨0, mem_closedBall_self zero_le_one⟩)
  let p : C(unitInterval × closedBall (0 : ℂ) 1, Circle) := ContinuousMap.const _ 1
  have hmem : ∀ q : unitInterval × unitInterval × closedBall (0 : ℂ) 1,
      ((q.1 : ℝ) : ℂ) * (q.2.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
    exact mul_le_one₀ q.1.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2.2.2)
  have hH : (i.comp p).Homotopic (ContinuousMap.id (unitInterval × closedBall (0 : ℂ) 1)) :=
    ⟨{ toFun := fun q => (q.1 * q.2.1, ⟨_, hmem q⟩)
       continuous_toFun := (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (by fun_prop)
       map_zero_left := fun q => Prod.ext (by simp [i]) (Subtype.ext (by simp [i]))
       map_one_left := fun q => Prod.ext (by simp) (Subtype.ext (by simp)) }⟩
  have := FloerAnalysis.LoopSurgery.subsingleton_cohomology_circle (k := 2) le_rfl
  refine ⟨fun a b => ?_⟩
  have e : ∀ c : singularCohomologyB ℚ (unitInterval × closedBall (0 : ℂ) 1) ℚ 2,
      singularCohomologyB.map ℚ ℚ 2 p (singularCohomologyB.map ℚ ℚ 2 i c) = c := fun c => by
    rw [singularCohomologyB.map_map, singularCohomologyB.map_eq_of_homotopic ℚ ℚ 2 hH,
      singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← e a, ← e b, Subsingleton.elim (singularCohomologyB.map ℚ ℚ 2 i a)
    (singularCohomologyB.map ℚ ℚ 2 i b)]

/-- A closed one-cochain of the disc vanishes on the rim. -/
theorem loopValue_discRim_eq_zero {φ : singularCochain (closedBall (0 : ℂ) 1) ℚ 1}
    (hφ : singularCoboundary ℚ _ ℚ 1 φ = 0) : loopValue φ discRim = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hΘ := isPathInvariant_ofPath hφ
  have he : discRim (Circle.exp (2 * π)) = discRim (Circle.exp 0) := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  exact (IsPathInvariant.congr (fun ⦃x y⦄ (γ : Path x y) => φ (SingularSimplex.ofPath γ))
    (loopPath discRim) ((loopPath discRim).cast rfl he.symm) fun _ => rfl).trans
      ((hΘ.homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _))).trans (hΘ.refl _))

/-- **The number of a common disc vanishes.** -/
theorem value_eq_zero_of_commonDisc {X M N : Type} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] {ψ : singularCochain X ℚ 2} (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0)
    {jM : C(M, X)} {jN : C(N, X)} {ζM : singularCochain M ℚ 1} {ζN : singularCochain N ℚ 1}
    (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
    (hζN : singularCoboundary ℚ N ℚ 1 ζN = singularCochainMap ℚ ℚ 2 jN ψ)
    (G : C(unitInterval × closedBall (0 : ℂ) 1, X)) {dM : C(closedBall (0 : ℂ) 1, M)}
    {dN : C(closedBall (0 : ℂ) 1, N)} (h₀ : ∀ a, G (0, a) = jM (dM a))
    (h₁ : ∀ a, G (1, a) = jN (dN a)) {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1) :
    loopValue ζN (dN.comp discRim) - loopValue ζM (dM.comp discRim) -
      Finsupp.linearCombination ℤ ψ
        (singularChainPush 2 (G.comp ((ContinuousMap.id unitInterval).prodMap discRim)) C) = 0 := by
  obtain ⟨K, hK⟩ : ∃ K, singularCoboundary ℚ (unitInterval × closedBall (0 : ℂ) 1) ℚ 1 K =
      singularCochainMap ℚ ℚ 2 G ψ := by
    have hc : singularCoboundary ℚ _ ℚ 2 (singularCochainMap ℚ ℚ 2 G ψ) = 0 := by
      rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 G, hψ, map_zero]
    have h0 : (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hc⟩ :
        singularCohomologyB ℚ (unitInterval × closedBall (0 : ℂ) 1) ℚ 2) = 0 :=
      @Subsingleton.elim _ subsingleton_cohomology_disc_prod _ _
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact mem_singularCoboundaries_succ_iff.1 (Submodule.mem_comap.1 h1)
  set r : C(unitInterval × Circle, unitInterval × closedBall (0 : ℂ) 1) :=
    (ContinuousMap.id unitInterval).prodMap discRim
  have hband : Finsupp.linearCombination ℤ ψ (singularChainPush 2 (G.comp r) C) =
      loopValue K (r.comp (annulusRim 1)) - loopValue K (r.comp (annulusRim 0)) := by
    rw [linearCombination_push, singularCochainMap_comp, LinearMap.comp_apply, ← hK,
      singularCochainMap_singularCoboundary ℚ ℚ 1 r, linearCombination_coboundary_annulus hC,
      loopValue_map, loopValue_map]
  have key : ∀ {Z : Type} [TopologicalSpace Z] {j : C(Z, X)} {ζ : singularCochain Z ℚ 1}
      (d : C(closedBall (0 : ℂ) 1, Z)) (σ : unitInterval),
      singularCoboundary ℚ Z ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ →
      (∀ a, G (σ, a) = j (d a)) →
      loopValue ζ (d.comp discRim) = loopValue K (r.comp (annulusRim σ)) := by
    intro Z _ j ζ d σ hζ he
    let side : C(closedBall (0 : ℂ) 1, unitInterval × closedBall (0 : ℂ) 1) :=
      ⟨fun a => (σ, a), by fun_prop⟩
    have hd : singularCoboundary ℚ _ ℚ 1
        (singularCochainMap ℚ ℚ 1 d ζ - singularCochainMap ℚ ℚ 1 side K) = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 d, hζ,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 side, hK, ← LinearMap.comp_apply,
        ← singularCochainMap_comp, ← LinearMap.comp_apply, ← singularCochainMap_comp,
        show G.comp side = j.comp d from ContinuousMap.ext he, sub_self]
    have h := loopValue_discRim_eq_zero hd
    have hs : loopValue (singularCochainMap ℚ ℚ 1 d ζ) discRim -
        loopValue (singularCochainMap ℚ ℚ 1 side K) discRim = 0 := h
    rw [loopValue_map, loopValue_map, sub_eq_zero] at hs
    exact hs
  rw [hband, key dN 1 hζN h₁, key dM 0 hζM h₀, sub_self]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
