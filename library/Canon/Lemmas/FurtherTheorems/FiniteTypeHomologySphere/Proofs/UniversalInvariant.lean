/-
The class modulo Y-equivalence of a punctured homology sphere is a finite type invariant.
-/
import Canon.Lemmas.SharedLemmasB.Witnesses.HomologySphereClasses
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapLagrangian
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.CountableClasses
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.CubeBrackets
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.PuncturedCubes
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Capping

/-!
# The invariant of degree `k` of homology spheres

A homology sphere without an open cube is a homology cube.  Its class in the group of homology
cubes modulo `Y_{k+1}`-equivalence is a finite type invariant of degree `k`.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_isPunctured`: homology spheres give homology cubes.
* `FurtherTheorems.FiniteTypeHomologySphere.exists_invariant`: the invariant.
-/

open AlgebraicTopology FiniteTypeFoundations
open scoped Manifold

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open ClassMod

instance (n g f : ℕ) : Countable (ClassMod n g f) :=
  Function.Surjective.countable (f := mk n) mk_surjective

/-- **A homology sphere without an open cube is a homology cube**, which it caps. -/
theorem exists_isPunctured {N : BordismB.ClosedOrientedManifold 3}
    (hN : HasHomologyOfSphere ℤ 3 N.carrier) :
    ∃ C : Cobordism 0 0, C.IsLagrangian ∧ IsPunctured C N ∧ C.IsCappedBy N := by
  have h := (SharedLemmasB.isIntegralHomologySphere_iff_hasHomologyOfSphere N).2 hN
  obtain ⟨-, -, -, -, _, -⟩ := id h
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  obtain ⟨i, hi, -⟩ := HomologySphereFiltration.exists_isReversedBall N.orientation isOpen_univ
    Set.univ_nonempty
  exact ⟨hi.puncture, isLagrangian_of_isCappedBy hi.isCappedBy_puncture h, isPunctured_puncture hi,
    hi.isCappedBy_puncture⟩

/-- **The class of the punctured manifold modulo `Y_{k+1}`-equivalence is an invariant of
degree `k`.** -/
theorem exists_invariant (k : ℕ) {M : BordismB.ClosedOrientedManifold 3}
    (hM : HasHomologyOfSphere ℤ 3 M.carrier) :
    ∃ v : FreeAbelianGroup (Clasper.YClass M) →+ Additive (ClassMod k 0 0),
      Clasper.IsYInvariantOfDegree M k v ∧
        ∀ (N : BordismB.ClosedOrientedManifold 3) (h : Clasper.YEquivalent 1 M N) (C : Cobordism 0 0)
          (hC : C.IsLagrangian), IsPunctured C N →
            v (FreeAbelianGroup.of (Clasper.YClass.mk M N h)) =
              Additive.ofMul (mk k ⟨Quot.mk _ C, C, rfl, hC⟩) := by
  choose C hC hCN _ using fun N : {N // Clasper.YEquivalent 1 M N} =>
    exists_isPunctured ((SharedLemmasB.isIntegralHomologySphere_iff_hasHomologyOfSphere N.1).1
      (N.2.isIntegralHomologySphere_iff.1
        ((SharedLemmasB.isIntegralHomologySphere_iff_hasHomologyOfSphere M).2 hM)))
  let v : FreeAbelianGroup (Clasper.YClass M) →+ Additive (ClassMod k 0 0) :=
    FreeAbelianGroup.lift (Quot.lift (fun N => Additive.ofMul (mk k ⟨Quot.mk _ (C N), C N, rfl, hC N⟩))
      fun N N' h => congrArg (fun x => Additive.ofMul (mk k x))
        (Subtype.ext ((hCN N).mk_eq (hCN N') h)))
  have hv : ∀ N h, v (FreeAbelianGroup.of (Clasper.YClass.mk M N h)) =
      Additive.ofMul (mk k ⟨Quot.mk _ (C ⟨N, h⟩), C ⟨N, h⟩, rfl, hC ⟨N, h⟩⟩) := fun N h =>
    FreeAbelianGroup.lift_apply_of _ _
  refine ⟨v, fun x hx => ?_, fun N h E hE hEN => ?_⟩
  · induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨N, m, W, hW, hN, hS, rfl⟩ := exists_isScheme hx
      rw [map_sum]
      simp only [map_zsmul, hv]
      exact sum_isCube_eq_zero le_rfl (isCube_of_isScheme hS fun s => hCN ⟨W s, hW s⟩)
    | zero => exact map_zero v
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | neg x _ hx => rw [map_neg, hx, neg_zero]
  · rw [hv]
    exact congrArg (fun x => Additive.ofMul (mk k x))
      (Subtype.ext ((hCN ⟨N, h⟩).mk_eq hEN ⟨Diffeomorph.refl _ _ _, N.orientation.preserves_diffeomorph_refl⟩))

end FurtherTheorems.FiniteTypeHomologySphere

end
