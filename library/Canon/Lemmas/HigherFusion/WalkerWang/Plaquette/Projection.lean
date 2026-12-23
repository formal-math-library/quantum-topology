/-
The plaquette terms of the half space are orthogonal projections.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.PatchConfigurations
import Canon.Lemmas.Quantum.Lattice.IncludeOp

/-!
# Plaquette terms are projections

The plaquette term of a lattice is the plaquette operator of the patch cut down to the
configurations admissible on the loop, which the patch tells apart and which that operator does not
lead out of.  So it is an orthogonal projection, as that operator is, for every lattice and every
theory, and it stays one in every volume.

## Main results

* `HigherFusion.WalkerWang.isStarProjection_plaquetteTerm`: the term is an orthogonal projection.
* `HigherFusion.WalkerWang.plaquetteTerm_mul_self` and
  `HigherFusion.WalkerWang.star_plaquetteTerm`: it is idempotent and self-adjoint.
* `HigherFusion.WalkerWang.isStarProjection_includeOp_plaquetteTerm`: so it is in every volume.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.Doubling FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette}

open scoped Classical in
/-- An entry of the plaquette term. -/
theorem plaquetteTerm_entries (P : Plaquette)
    (c' c : ∀ x : plaquetteSites S P, Fin (localDim T x)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (plaquetteTerm S T B P) c' c =
      if (∀ i, IsAdmissibleAt S T c' (visit S P i).node) ∧
          ∀ i, IsAdmissibleAt S T c (visit S P i).node then
        entries ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ())
          (patchConfig S T P c') (patchConfig S T P c)
      else 0 := by
  rw [plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  exact if_congr forall_and rfl rfl

/-- An orthogonal projection cut down along a map that is injective on a set of indices whose
image it does not lead out of is an orthogonal projection. -/
theorem isStarProjection_of_entries {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {U : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (hU : IsStarProjection U)
    {A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {π : ι → κ} {Q : ι → Prop} [DecidablePred Q]
    (hA : ∀ c' c, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A c' c =
      if Q c' ∧ Q c then (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm U (π c') (π c) else 0)
    (hπ : ∀ ⦃c c'⦄, Q c → Q c' → π c = π c' → c = c')
    (hrange : ∀ ⦃c d⦄, Q c → (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm U d (π c) ≠ 0 →
      ∃ m, Q m ∧ π m = d) :
    IsStarProjection A := by
  set E := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm U with hE
  have hEE : E * E = E := by rw [hE, ← map_mul, hU.1.eq]
  have hEs : star E = E := ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).symm.map_star' U).symm.trans
    (congrArg _ hU.2.star_eq)
  refine ⟨?_, ?_⟩
  · refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
    rw [map_mul]
    refine Matrix.ext fun c' c => ?_
    rw [Matrix.mul_apply, hA]
    simp only [hA]
    by_cases h : Q c' ∧ Q c
    · rw [if_pos h]
      refine Eq.trans ?_ (congrFun (congrFun hEE (π c')) (π c))
      rw [Matrix.mul_apply]
      refine Finset.sum_bij_ne_zero (fun m _ _ => π m)
        (fun _ _ _ => Finset.mem_univ _) (fun m _ hm m' _ hm' he => ?_) (fun d _ hd => ?_)
        fun m _ hm => ?_
      · exact hπ (ite_ne_right_iff.1 (left_ne_zero_of_mul hm)).1.2
          (ite_ne_right_iff.1 (left_ne_zero_of_mul hm')).1.2 he
      · obtain ⟨m, hm, rfl⟩ := hrange h.2 (right_ne_zero_of_mul hd)
        exact ⟨m, Finset.mem_univ _, by rw [if_pos ⟨h.1, hm⟩, if_pos ⟨hm, h.2⟩]; exact hd, rfl⟩
      · rw [if_pos (ite_ne_right_iff.1 (left_ne_zero_of_mul hm)).1,
          if_pos (ite_ne_right_iff.1 (right_ne_zero_of_mul hm)).1]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_contra hm
      exact h ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul hm)).1.1,
        (ite_ne_right_iff.1 (right_ne_zero_of_mul hm)).1.2⟩
  · refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
    refine ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.map_star' A).trans ?_
    refine Matrix.ext fun c' c => ?_
    change star ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A c c') =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A c' c
    rw [hA, hA, apply_ite star, star_zero]
    exact if_congr and_comm (congrFun (congrFun hEs (π c')) (π c)) rfl

/-- **A plaquette term is an orthogonal projection.** -/
theorem isStarProjection_plaquetteTerm (S : HalfSpaceLattice) (T : FusionTheory M)
    (B : T.Braiding) (P : Plaquette) : IsStarProjection (plaquetteTerm S T B P) := by
  classical
  exact isStarProjection_of_entries
    (PlaquetteCurves.isStarProjection_plaquetteOp (plaquetteLoop S P) (mirrorBraiding B)
      (patchBranching S P) ())
    (fun c' c => by convert plaquetteTerm_entries P c' c) (fun _ _ h h' => patchConfig_injOn P h h')
    fun _ _ _ h => exists_patchConfig_eq_of_entries_ne_zero P h

/-- A plaquette term is idempotent. -/
theorem plaquetteTerm_mul_self (S : HalfSpaceLattice) (T : FusionTheory M) (B : T.Braiding)
    (P : Plaquette) : plaquetteTerm S T B P * plaquetteTerm S T B P = plaquetteTerm S T B P :=
  (isStarProjection_plaquetteTerm S T B P).1

/-- A plaquette term is self-adjoint. -/
theorem star_plaquetteTerm (S : HalfSpaceLattice) (T : FusionTheory M) (B : T.Braiding)
    (P : Plaquette) : star (plaquetteTerm S T B P) = plaquetteTerm S T B P :=
  (isStarProjection_plaquetteTerm S T B P).2

/-- A plaquette term is an orthogonal projection in every volume that holds its sites. -/
theorem isStarProjection_includeOp_plaquetteTerm {Λ : Finset Site}
    (h : plaquetteSites S P ⊆ Λ) : IsStarProjection (includeOp h (plaquetteTerm S T B P)) := by
  simpa only [includeHom_apply] using
    (isStarProjection_plaquetteTerm S T B P).map (includeHom (d := localDim T) h)

end HigherFusion.WalkerWang
