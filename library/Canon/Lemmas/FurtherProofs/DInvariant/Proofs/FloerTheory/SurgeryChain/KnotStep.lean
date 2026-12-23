import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSurgeryHomology

/-!
# Integral surgery, one component at a time

An integral surgery on a link of a closed oriented 3-manifold is the surgery with the same
coefficient on the image of any one component in the surgery on the others.  Two integral
surgeries on one knot whose coefficients differ by one are integral surgeries on a knot of one
another.  An integral surgery on a link of the 3-sphere is a rational homology sphere exactly
when the determinant of its linking matrix is not zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.SurgeryChain.isRationalHomologySphere_iff_det_ne_zero`
-/

open scoped Manifold ContDiff

open Set Metric Manifold3 FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.SurgeryChain

open FurtherProofs.DInvariant

section Relabel

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Surgery does not depend on the order of the components. -/
theorem isOrientedDehnSurgery_sublink_perm (hs : IsOrientedDehnSurgery oY T p q oM)
    (σ : Equiv.Perm (Fin n)) :
    IsOrientedDehnSurgery oY (T.sublink σ.toEmbedding) (p ∘ σ) (q ∘ σ) oM := by
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap oY T p q oM).1 hs
  have hsame : ∀ y, y ∈ (L.sublink σ.toEmbedding).complement ↔ y ∈ L.complement := by
    intro y
    rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
    exact ⟨fun h i t => by simpa using h (σ.symm i) t, fun h i t => h (σ i) t⟩
  obtain ⟨hemb, hgs, hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := (L.sublink σ.toEmbedding).complement) (f := g)
    (fun x hx => (hg.contMDiffAt_preservesAt ((hsame x).1 hx)).1)
    (fun x hx => (hg.contMDiffAt_preservesAt ((hsame x).1 hx)).2)
    (fun x hx y hy h => hg.injOn ((hsame x).1 hx) ((hsame y).1 hy) h)
  obtain ⟨hM, hT, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  refine ⟨hM, fun i => hT (σ i), fun y => g y, h ∘ σ, r ∘ σ, s ∘ σ, hemb, hgs, hor,
    fun i => hhs (σ i), fun i => hho (σ i), eq_univ_of_forall fun x => ?_, fun i => hdet (σ i),
    fun i y t u θ hy => hglue (σ i) ⟨y, (hsame y).1 y.2⟩ t u θ hy⟩
  rcases (hcov ▸ mem_univ x : x ∈ _ ∪ _) with ⟨y, hy⟩ | hx
  · exact Or.inl ⟨⟨y, (hsame y).2 y.2⟩, hy⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact Or.inr (mem_iUnion.2 ⟨σ.symm i, z, by simp⟩)

end Relabel

section Sphere

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L)

/-- The relation matrix of a sublink is a principal submatrix. -/
theorem surgeryRelationMatrix_sublink {m : ℕ} (e : Fin m ↪ Fin n) (f : Fin n → ℤ) :
    surgeryRelationMatrix (T.sublink e) (f ∘ e) (fun _ => 1) =
      (surgeryRelationMatrix T f (fun _ => 1)).submatrix e e := by
  ext a b
  rw [Matrix.submatrix_apply, surgeryRelationMatrix_apply, surgeryRelationMatrix_apply]
  rcases eq_or_ne a b with rfl | h
  · simp [Knot.Tube.corePair_sublink]
  · rw [if_neg h, if_neg (e.injective.ne h), Knot.Link.linkingMatrix_apply_of_ne _ _ h,
      Knot.Link.linkingMatrix_apply_of_ne _ _ (e.injective.ne h),
      Knot.Link.sphereLinkingNumber_sublink]

variable {T}

/-- An integral surgery on a link of the 3-sphere is a rational homology sphere exactly when the
determinant of its relation matrix is not zero. -/
theorem isRationalHomologySphere_iff_det_ne_zero {M : BordismB.ClosedOrientedManifold 3}
    {p q : Fin n → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q M.orientation) :
    IsRationalHomologySphere (𝓡 3) M.carrier ↔ (surgeryRelationMatrix T p q).det ≠ 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hs.pathConnectedSpace
  rw [← Int.natAbs_ne_zero, ← hs.firstHomologyOrder_eq_natAbs_det]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2.2
    exact Nat.card_pos.ne'
  · exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
      Nat.finite_of_card_ne_zero h⟩

end Sphere

end FurtherProofs.DInvariant.FloerTheory.SurgeryChain
