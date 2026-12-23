/-
States of semion configurations on the half space.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.SpoiledState
import Canon.Lemmas.HigherFusion.WalkerWang.BasisState

/-!
# States of semion configurations

A labelling of all edges of the example lattice by signs gives a state of the quasi-local
algebra. On a vertex term its value says whether the labels at the node fuse, on the plaquette
term of the square of the boundary plane it is a diagonal entry. Whatever a local operator makes
of such a state, a single-entry operator of the same volume brings it back.

## Main results

* `HigherFusion.WalkerWang.exists_semion_states`: the all-vacuum and the all-semion state.
* `HigherFusion.WalkerWang.exists_restoring`: the operator that brings the state back.
* `HigherFusion.WalkerWang.infinite_broken`: a local operator mends only finitely many nodes.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice
open scoped ComplexOrder

set_option synthInstance.maxSize 2000

/-- The configuration of all sites given by a labelling. -/
noncomputable def semionSite (lab : Edge → ℤˣ) (s : Site) : Fin (localDim (signTheory true) s) :=
  semionConfig lab {s} ⟨s, Finset.mem_singleton_self s⟩

/-- On a finite volume it is the configuration of the labelling. -/
theorem semionSite_restrict (lab : Edge → ℤˣ) (X : Finset Site) :
    (fun y : X => semionSite lab y) = semionConfig lab X :=
  funext fun _ => rfl

open scoped Classical in
/-- The diagonal entry of a vertex term at the configuration of a labelling. -/
theorem opMatrix_vertexTerm_semion (lab : Edge → ℤˣ) (x : Node) :
    opMatrix (vertexTerm exampleLattice (signTheory true) x)
        (semionConfig lab _) (semionConfig lab _) =
      if lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1) *
          lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2) =
        lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).1) then 1 else 0 := by
  rw [opMatrix, vertexTerm, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply_eq]
  exact if_congr (isAdmissibleAt_semionConfig lab x subset_rfl) rfl rfl

/-- The diagonal entry of the square of the boundary plane at the vacuum is one half. -/
theorem opMatrix_plaquetteTerm_vacuum :
    opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) ((0, 0, 0), 2))
        (semionConfig (fun _ => 1) _) (semionConfig (fun _ => 1) _) = 1 / 2 := by
  classical
  have hone : aroundSquare (fun _ => (1 : ℤˣ)) (fun _ => 1) = fun _ => 1 := funext fun e => by
    unfold aroundSquare
    split
    · rfl
    · split <;> rfl
  have h := plaquetteTerm_semion_entry (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨h₁, -⟩ := surface_plaquetteOp
  beta_reduce at h₁
  rw [hone, h₁] at h
  rw [plaquetteTerm, FusionTheory.WalkerWangTest.toEuclideanCLM_single] at h
  rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply]
  exact h.trans (by simp [map_ofNat])

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory true)) X →⋆ₐ[ℂ] A}

/-- The states of the all-vacuum and of the all-semion labelling: the first has value one at
every vertex term and one half at the square of the boundary plane, the second value zero at
every vertex term. Both are given by diagonal entries. -/
theorem exists_semion_states (hι : IsQuasiLocalAlgebra (localDim (signTheory true)) ι) :
    (∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory true) x)) = 1) ∧
      ω (ι _ (plaquetteTerm exampleLattice (signTheory true) (signBraiding true)
        ((0, 0, 0), 2))) = 1 / 2) ∧
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ X a, ω (ι X a) = opMatrix a (semionConfig (fun _ => -1) X)
        (semionConfig (fun _ => -1) X)) ∧
      ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory true) x)) = 0 := by
  have : Countable Site := inferInstance
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hω, h⟩ := exists_isState_configuration hι (semionSite fun _ => 1)
    refine ⟨ω, hω, fun x => ?_, ?_⟩
    · rw [h, semionSite_restrict, opMatrix_vertexTerm_semion, if_pos (mul_one 1)]
    · rw [h, semionSite_restrict, opMatrix_plaquetteTerm_vacuum]
  · obtain ⟨ω, hω, h⟩ := exists_isState_configuration hι (semionSite fun _ => -1)
    refine ⟨ω, hω, fun X a => by rw [h, semionSite_restrict], fun x => ?_⟩
    rw [h, semionSite_restrict, opMatrix_vertexTerm_semion, if_neg (by decide)]

/-- After a local operator that does not annihilate the state of a configuration, an operator of
the same volume restores it. -/
theorem exists_restoring {lab : Edge → ℤˣ} {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    (h : ∀ X a, ω (ι X a) = opMatrix a (semionConfig lab X) (semionConfig lab X))
    {X : Finset Site} (a : VolumeOp (localDim (signTheory true)) X)
    (ha : ω (star (ι X a) * ι X a) ≠ 0) :
    ∃ (b : VolumeOp (localDim (signTheory true)) X) (z : ℂ), z ≠ 0 ∧
      ∀ y, ω (star (ι X b * ι X a) * y * (ι X b * ι X a)) = z * ω y := by
  classical
  set c := semionConfig lab X
  set q := matrixUnit X c c with hqdef
  have hq : IsStarProjection q :=
    ⟨by rw [IsIdempotentElem, hqdef, matrixUnit_mul, if_pos rfl], star_matrixUnit _ _⟩
  have hq1 : ω (ι X q) = 1 := by
    rw [h, hqdef, opMatrix_matrixUnit, Matrix.single_apply_same]
  obtain ⟨u, hu⟩ : ∃ u, opMatrix a u c ≠ 0 := by
    by_contra hn
    push Not at hn
    refine ha ?_
    rw [← map_star, ← map_mul, h]
    rw [show opMatrix (star a * a) = star (opMatrix a) * opMatrix a from
      (map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm _ _).trans
        (congrArg (· * opMatrix a) ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.map_star' _))]
    simp [Matrix.mul_apply, hn, c]
  have key : matrixUnit X c u * a * q = opMatrix a u c • q := by
    refine opMatrix_injective ?_
    simp only [opMatrix, map_mul, map_smul]
    change opMatrix (matrixUnit X c u) * opMatrix a * opMatrix q = opMatrix a u c • opMatrix q
    simp [hqdef, opMatrix_matrixUnit, Matrix.single_mul_mul_single]
  refine ⟨matrixUnit X c u, star (opMatrix a u c) * opMatrix a u c,
    mul_ne_zero (star_ne_zero.2 hu) hu, fun y => ?_⟩
  have hc := fun w => hω.apply_compress (hq.map (ι X)) hq1 w
  rw [← (hc _).1, ← (hc (ι X q * _)).2]
  rw [show ι X q * (star (ι X (matrixUnit X c u) * ι X a) * y *
      (ι X (matrixUnit X c u) * ι X a)) * ι X q =
      star (ι X (matrixUnit X c u * a * q)) * y * ι X (matrixUnit X c u * a * q) by
    simp only [map_mul, star_mul, ← map_star, hq.isSelfAdjoint.star_eq, mul_assoc]]
  rw [key, map_smul, star_smul, smul_mul_assoc, smul_mul_smul_comm, map_smul, smul_eq_mul,
    ← map_star, hq.isSelfAdjoint.star_eq, (hc _).2, (hc y).1]

/-- Where every vertex has value zero, a local operator leaves infinitely many at zero. -/
theorem infinite_broken (hι : IsQuasiLocalAlgebra (localDim (signTheory true)) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω)
    (hA : ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory true) x)) = 0) {X : Finset Site}
    (a : VolumeOp (localDim (signTheory true)) X) :
    {x : Node | ω (star (ι X a) * (ι _ (vertexTerm exampleLattice (signTheory true) x) * ι X a)) =
      0}.Infinite := by
  obtain ⟨m, hm⟩ := (X.image fun s => (sitePoint s).1).bddAbove
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => firstNode (m + 3 + k, 0, 0)) (fun k k' h => ?_) fun k => ?_
  · simpa [firstNode] using congrArg (fun x : Node => x.1.1) h
  · set x := firstNode (m + 3 + k, 0, 0) with hx
    have hdis : Disjoint X (nodeSites exampleLattice x) := Finset.disjoint_left.2 fun s hs hs' => by
      have h₁ := (sitePoint_nodeSites exampleLattice _ hs').1
      have h₂ := hm (Finset.mem_image_of_mem _ hs)
      simp only [hx, firstNode, abs_le] at h₁
      omega
    set p := ι _ (vertexTerm exampleLattice (signTheory true) x) with hp'
    have hp : IsStarProjection p := (isStarProjection_vertexTerm exampleLattice _ x).map (ι _)
    have h1 : ω (1 - p) = 1 := by rw [map_sub, hω.apply_one, hA, sub_zero]
    have h := (hω.apply_compress hp.one_sub h1 (star (ι X a) * ι X a)).1
    rw [sub_mul, one_mul, map_sub, sub_eq_self] at h
    change ω (star (ι X a) * (p * ι X a)) = 0
    rw [← mul_assoc, ← map_star, hp', (hι.commute_apply hdis (star a) _).eq, mul_assoc, map_star]
    exact h

end HigherFusion.WalkerWang
