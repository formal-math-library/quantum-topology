/-
No self-map of the projective plane reverses the orientation with degree one.
-/
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Degree minus one is no degree of a self-map of the projective plane

A continuous map of the plane to itself multiplies the class of square one by a number `c`, so
the square on the image of a fundamental cycle is multiplied by `c²`.  If at one point, alone in
its fibre, the map reversed the orientation, that image would be the negative of the cycle.

* `HandleCalculus.ProjectivePlane.false_of_preservesAt_neg`: there is no such map.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace HandleCalculus.ProjectivePlane

open Kirby Kirby.ProjectivePlane

/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The projective plane is connected. -/
theorem connectedSpace : ConnectedSpace ProjectivePlane := by
  have : ConnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } := Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (by
        rw [Module.finrank_pi_fintype]
        simp [Complex.finrank_real_complex])) 0)
  exact surjective_mk.connectedSpace continuous_mk

/-- The cup square of a cocycle takes the same value on homologous chains. -/
theorem linearCombination_cup_self_eq {a : singularCochain ProjectivePlane ℝ 2}
    (ha : singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0) {z z' : singularChain ProjectivePlane 4}
    {w : singularChain ProjectivePlane 5}
    (hw : singularChainBoundary ProjectivePlane 5 w = z' - z) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z' =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z := by
  have ha' : a ∈ singularCocyclesB ℝ ProjectivePlane ℝ 2 := mem_singularCocycles_iff.2 ha
  have h : cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a ∈ singularCocyclesB ℝ ProjectivePlane ℝ (2 + 2) :=
    cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) ha' ha'
  have h1 := linearCombination_singularCoboundary_eq (R := ℝ) (2 + 2)
    (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) w
  rw [mem_singularCocycles_iff.1 h, Finsupp.linearCombination_zero, LinearMap.zero_apply,
    show singularChainBoundary ProjectivePlane (2 + 2 + 1) w = z' - z from hw, map_sub,
    eq_comm, sub_eq_zero] at h1
  exact h1

/-- Some cocycle has nonzero cup square on a fundamental cycle of either orientation. -/
theorem exists_cocycle_cup_self_ne_zero {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    {z : singularChain ProjectivePlane 4} (hz : Manifold.IsFundamentalCycle o z) :
    ∃ a : singularCochain ProjectivePlane ℝ 2,
      singularCoboundary ℝ ProjectivePlane ℝ 2 a = 0 ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z ≠ 0 := by
  obtain ⟨z₀, Q, hz₀, hQ, hs⟩ :=
    Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 isSignature_orientation
  obtain ⟨φ, hφ⟩ : ∃ φ, Q (Submodule.Quotient.mk φ) ≠ 0 := by
    by_contra! h
    have hQ0 : Q = 0 := by
      ext x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simpa using h φ
    simp [hQ0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero] at hs
  refine ⟨φ.1, φ.2.2, fun h => hφ ?_⟩
  have := connectedSpace
  have hcob : ∀ {z z' : singularChain ProjectivePlane 4} {o},
      Manifold.IsFundamentalCycle (I := 𝓡 4) o z → Manifold.IsFundamentalCycle o z' →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z' :=
    fun hz hz' => by
      obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
      exact (linearCombination_cup_self_eq (mem_singularCocycles_iff.1 φ.2.2) hw).symm
  refine (hQ φ).trans ?_
  obtain rfl | rfl := Manifold.Orientation.eq_or_eq_neg o orientation
  · exact (hcob hz₀ hz).trans h
  · rw [show z₀ = - -z₀ from (neg_neg z₀).symm, map_neg,
      hcob hz₀.neg_orientation hz, h, neg_zero]

/-- **No self-map of the projective plane has degree minus one.** -/
theorem false_of_preservesAt_neg {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (f : C(ProjectivePlane, ProjectivePlane)) {p : ProjectivePlane}
    (hd : MDifferentiableAt (𝓡 4) (𝓡 4) f p) (ho : o.PreservesAt (-o) f p)
    (hp : ∀ q, f q = f p → q = p) : False := by
  have := connectedSpace
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o hfin
  set z' := singularChainPush 4 f z with hz'
  have hb : singularChainBoundary ProjectivePlane 4 z' = 0 := by
    rw [hz', singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  have hfund : Manifold.IsFundamentalCycle (-o) z' := by
    refine ⟨hfin, by rw [hb]; exact Submodule.zero_mem _, fun x _ => ?_⟩
    exact Manifold.IsLocalCycleAt.of_isPreconnected hfin isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint) (by rw [hb]; exact Submodule.zero_mem _)
      (mem_univ _) (mem_univ x)
      (Manifold.IsLocalCycleAt.push hfin f BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint hd ho hp
        (hz.2.2 p BoundarylessManifold.isInteriorPoint))
  obtain ⟨w, hw⟩ := hz.neg_orientation.exists_boundary_eq_sub hfund
  obtain ⟨a, ha, haa⟩ := exists_cocycle_cup_self_ne_zero hz
  -- the pulled back cocycle is a multiple of the cocycle up to a coboundary
  set b := singularCochainMap ℝ ℝ 2 f a with hbdef
  have hbc : singularCoboundary ℝ ProjectivePlane ℝ 2 b = 0 := by
    rw [hbdef, ← singularCochainMap_singularCoboundary, ha, map_zero]
  obtain ⟨o₂, -⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o₂ (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨u, hu, -, huμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  have hmul : ∀ v, singularCoboundary ℝ ProjectivePlane ℝ 2 v = 0 →
      ∃ (r : ℝ) (η : singularCochain ProjectivePlane ℝ 1),
        v = r • u + singularCoboundary ℝ ProjectivePlane ℝ 1 η := fun v hv => by
    obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ hv
      (b := Finsupp.linearCombination ℤ v (singularChainPush 2 (line isLinePair_infinity) μ) • u)
      (by rw [map_smul, hu, smul_zero])
      (by rw [linearCombination_smul_cochain, huμ, smul_eq_mul, mul_one])
    exact ⟨_, η, by rw [hη, add_sub_cancel]⟩
  have hsq : ∀ (v : singularCochain ProjectivePlane ℝ 2) r η,
      v = r • u + singularCoboundary ℝ ProjectivePlane ℝ 1 η →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 v v) z =
        r ^ 2 * Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 u u) z := by
    intro v r η hv
    have hv0 : singularCoboundary ℝ ProjectivePlane ℝ 2 v = 0 := by
      rw [hv, map_add, map_smul, hu, smul_zero, zero_add,
        singularCoboundary_singularCoboundary]
    have h1 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 u
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η)) z = 0 :=
      linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hz.boundary_eq_zero η hu
    have h2 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η) v) z = 0 :=
      linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hz.boundary_eq_zero η hv0
    set D := singularCoboundary ℝ ProjectivePlane ℝ 1 η
    have e1 : cochainCup (LinearMap.mul ℝ ℝ) 2 2 v v =
        r • cochainCup (LinearMap.mul ℝ ℝ) 2 2 u v + cochainCup (LinearMap.mul ℝ ℝ) 2 2 D v :=
      (congrArg (fun t => cochainCup (LinearMap.mul ℝ ℝ) 2 2 t v) hv).trans
        (by rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply])
    have e2 : cochainCup (LinearMap.mul ℝ ℝ) 2 2 u v =
        r • cochainCup (LinearMap.mul ℝ ℝ) 2 2 u u + cochainCup (LinearMap.mul ℝ ℝ) 2 2 u D := by
      rw [hv, map_add, map_smul]
    rw [e1, linearCombination_add_cochain, h2, add_zero, linearCombination_smul_cochain, e2,
      linearCombination_add_cochain, h1, add_zero, linearCombination_smul_cochain]
    simp only [smul_eq_mul]
    ring
  obtain ⟨r, η, hr⟩ := hmul a ha
  obtain ⟨s, θ, hs⟩ := hmul b hbc
  have hcup : singularCochainMap ℝ ℝ 4 f (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) =
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 b b := by
    funext σ
    exact (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) (LinearMap.mul ℝ ℝ) 2 2
      a a σ).symm
  have hdeg : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b b) z =
      -Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) z := by
    rw [← hcup, linearCombination_singularCochainMap_eq, ← hz',
      linearCombination_cup_self_eq ha hw, map_neg]
  rw [hsq a r η hr] at haa hdeg
  rw [hsq b s θ hs] at hdeg
  obtain ⟨hr0, hu0⟩ := mul_ne_zero_iff.1 haa
  rcases hu0.lt_or_gt with h | h <;>
    nlinarith [pow_pos (abs_pos.2 (pow_ne_zero_iff two_ne_zero |>.1 hr0)) 2, sq_abs r, sq_nonneg s]

end HandleCalculus.ProjectivePlane

end
