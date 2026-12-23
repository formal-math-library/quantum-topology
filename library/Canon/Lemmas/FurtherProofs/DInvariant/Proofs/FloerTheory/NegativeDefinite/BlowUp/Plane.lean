import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.ProjectivePlaneOddSquare
import Canon.Lemmas.SingularCohomology.SphereClass

/-!
# The class dual to the line

An integral cocycle of the complex projective plane with value one on the line at infinity can be
made zero on any affine chart, and its cup square on every fundamental cycle of the complex
orientation is one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_lineCocycle`: the cocycle
  zero on a chart.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.cup_self_eq_one`: its square. -/

open scoped Manifold ContDiff Topology

open Set Function Metric Topology AlgebraicTopology Kirby Kirby.ProjectivePlane
  FurtherProofs.DInvariant.Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The line at infinity. -/
@[reducible] def infLine : C(S2, ProjectivePlane) := line isLinePair_infinity

/-- Punctured four-space has no first cohomology. -/
theorem subsingleton_cohomology_one_puncturedSpace (R : Type) [CommRing R] :
    Subsingleton (singularCohomologyB R ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) R 1) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere R 3
  obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := EuclideanSpace ℝ (Fin 4))
  have := hx.subsingleton (j := 1) one_ne_zero (by norm_num)
  exact (singularCohomologyB.equivOfHomotopyEquiv R R 1 h).symm.toEquiv.subsingleton

/-- A cocycle changed by a coboundary to be zero on an affine chart. -/
theorem exists_sub_coboundary_isVanishingOn {R : Type} [CommRing R]
    {A : singularCochain ProjectivePlane R 2}
    (hA : singularCoboundary R ProjectivePlane R 2 A = 0) (i : Fin 3) :
    ∃ η : singularCochain ProjectivePlane R 1,
      IsVanishingOn (A - singularCoboundary R ProjectivePlane R 1 η) (affine i) := by
  let ι : C(affine i, ProjectivePlane) := (ContinuousMap.id _).restrict (affine i)
  have : ContractibleSpace (affine i) :=
    ((chart i).toHomeomorphSourceTarget.trans
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 4)))).contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace R (affine i) R (n := 2) two_ne_zero
  have hres : singularCochainMap R R 2 ι A ∈ singularCocyclesB R (affine i) R 2 :=
    mem_singularCocycles_iff.2 (by rw [← singularCochainMap_singularCoboundary, hA, map_zero])
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((singularCohomologyB.mk_eq_zero_iff (φ := ⟨_, hres⟩)).1
      (Subsingleton.elim _ _))
  refine ⟨singularCochainExtend R R 1 ι η, (mem_relativeCochains_iff_isVanishingOn (R := R)).1 ?_⟩
  rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend 1 ι Subtype.val_injective, hη]
  exact sub_self _

/-- An integral cocycle with value one on the line that is zero on an affine chart. -/
theorem exists_lineCocycle {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ) (i : Fin 3) :
    ∃ A : singularCochain ProjectivePlane ℤ 2,
      singularCoboundary ℤ ProjectivePlane ℤ 2 A = 0 ∧ IsVanishingOn A (affine i) ∧
        Finsupp.linearCombination ℤ A (singularChainPush 2 infLine μ) = 1 := by
  obtain ⟨A, hA, hAμ⟩ := exists_int_cocycle_line_eq_one hμ
  obtain ⟨η, hη⟩ := exists_sub_coboundary_isVanishingOn hA i
  refine ⟨_, ?_, hη, ?_⟩
  · rw [map_sub, hA, singularCoboundary_sq_apply, sub_zero]
  · rw [linearCombination_sub_cochain, hAμ, linearCombination_singularCoboundary_eq (R := ℤ),
      singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero, map_zero, sub_zero]

/-- **The square of a real cocycle with value one on the line is one** on every fundamental
cycle of the complex orientation. -/
theorem cup_self_eq_one {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    {z : singularChain ProjectivePlane 4}
    (hz : Manifold.IsFundamentalCycle ProjectivePlane.orientation z)
    {r : singularCochain ProjectivePlane ℝ 2}
    (hr : singularCoboundary ℝ ProjectivePlane ℝ 2 r = 0)
    (hrμ : Finsupp.linearCombination ℤ r (singularChainPush 2 infLine μ) = 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r) z = 1 := by
  obtain ⟨a, ha, hav, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  obtain ⟨b, hb, hbv, hbμ⟩ := exists_cocycle_isVanishingOn_affine hμ 1
  have hline : ∀ {φ : singularCochain ProjectivePlane ℝ 2}
      {c c' : singularChain ProjectivePlane 2} {w : singularChain ProjectivePlane 3},
      singularCoboundary ℝ ProjectivePlane ℝ 2 φ = 0 →
      singularChainBoundary ProjectivePlane 3 w = c - c' →
      Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
    intro φ c c' w hφ hw
    rw [← sub_eq_zero, ← map_sub, ← hw, ← linearCombination_singularCoboundary_eq (R := ℝ), hφ,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_front hμ.boundary_eq_zero
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_back hμ.boundary_eq_zero
  have hzc : singularChainBoundary ProjectivePlane 4 z = 0 := hz.boundary_eq_zero
  have hbox := singularChainBoundary_boxChain_mem boxMap (A := affine 0) (B := affine 1)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_zero h
      rw [h0, h1] at hq
      norm_num at hq)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_one h
      rw [h0, h1] at hq
      norm_num at hq)
  have hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) z = 1 := by
    rw [(linearCombination_cochainCup_eq_of_homologousRel (isOpen_affine 0) (isOpen_affine 1)
      compl_origin_subset ha hb hav hbv (by rw [hzc]; exact Submodule.zero_mem _) hbox
      (homologousRel_fundamentalCycle_boxChain hz)).1]
    exact linearCombination_cochainCup_boxMap hμ ho ha hb hav hbv ((hline ha hw₁).trans haμ)
      ((hline hb hw₂).trans ((hline hb hw₁).trans hbμ))
  obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ hr ha (hrμ.trans haμ.symm)
  obtain ⟨η', hη'⟩ := exists_coboundary_eq_sub hμ hr hb (hrμ.trans hbμ.symm)
  have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r = cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b +
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 (singularCoboundary ℝ ProjectivePlane ℝ 1 η) b +
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 r (singularCoboundary ℝ ProjectivePlane ℝ 1 η') := by
    rw [hη, hη', ← LinearMap.add_apply, ← map_add, add_sub_cancel, ← map_add, add_sub_cancel]
  have h1 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
      (singularCoboundary ℝ ProjectivePlane ℝ 1 η) b) z = 0 :=
    linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hzc η hb
  have h2 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 r
      (singularCoboundary ℝ ProjectivePlane ℝ 1 η')) z = 0 :=
    linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hzc η' hr
  rw [e, linearCombination_add_cochain, linearCombination_add_cochain, hab, h1, h2, add_zero,
    add_zero]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
