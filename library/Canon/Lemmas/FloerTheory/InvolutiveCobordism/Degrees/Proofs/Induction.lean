/-
Integral homology spheres are reached from the three-sphere by integral surgeries on knots through
integral homology spheres.
-/
import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.SlamDunk.Step
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# Integral homology spheres from the three-sphere, one knot at a time

An integral homology sphere is a surgery on an algebraically split link with framings `±1`.  All
sublinks of such a link have surgeries with trivial first homology, so the components may be
added one at a time.

## Main results

* `FloerTheory.InvolutiveCobordism.induction_of_isIntegralHomologySphere`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3

noncomputable section

namespace FloerTheory.InvolutiveCobordism

/-- A surgery on a link of the three-sphere with diagonal unit relation matrix is an integral
homology sphere. -/
theorem isIntegralHomologySphere_of_diagonal {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {M : BordismB.ClosedOrientedManifold 3} {p q : Fin n → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q M.orientation)
    {u : Fin n → ℤ} (hu : surgeryRelationMatrix T p q = Matrix.diagonal u)
    (hunit : ∀ i, IsUnit (u i)) : IsIntegralHomologySphere (𝓡 3) M.carrier := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hs.pathConnectedSpace
  have h : firstHomologyOrder M.carrier = 1 := by
    rw [hs.firstHomologyOrder_eq_natAbs_det, hu, Matrix.det_diagonal, ← Int.isUnit_iff_natAbs_eq]
    exact IsUnit.prod_univ_iff.2 hunit
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    (Nat.card_eq_one_iff_unique.1 h).1⟩

/-- Diffeomorphic closed three-manifolds are integral homology spheres together, as homology is
a functor. -/
theorem isIntegralHomologySphere_of_diffeomorph {M N : BordismB.ClosedOrientedManifold 3}
    (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) (h : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    IsIntegralHomologySphere (𝓡 3) N.carrier := by
  have : ConnectedSpace M.carrier := h.2.2.2.2.1
  have := φ.surjective.connectedSpace φ.continuous
  have := h.2.2.2.2.2
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of M.carrier) (Y := TopCat.of N.carrier)
          φ.toHomeomorph)).toLinearEquiv.symm.toEquiv.subsingleton⟩

variable {P : BordismB.ClosedOrientedManifold 3 → Prop}

/-- The induction for surgeries on links of the three-sphere with diagonal unit matrices. -/
theorem of_diagonal
    (hsphere : P { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                   orientation := Manifold.sphereOrientation 3 })
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      (P M ↔ P N))
    (hknot : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsIntegralHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (a : ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        (P M ↔ P N)) :
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (T : Knot.Tube L) (f : Fin n → ℤ) (N : BordismB.ClosedOrientedManifold 3),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
      ∀ u : Fin n → ℤ, surgeryRelationMatrix T f (fun _ => 1) = Matrix.diagonal u →
        (∀ i, IsUnit (u i)) → P N := by
  intro n
  induction n with
  | zero =>
    intro L T f N hN u _ _
    have h₀ := isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hN.2.1
    rw [Subsingleton.elim f fun _ => 1,
      Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at hN
    rw [Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at h₀
    exact (hdiffeo _ N (h₀.exists_diffeomorph hN)).1 hsphere
  | succ n ih =>
    intro L T f N hN u hu hunit
    obtain ⟨e, M, K, U, -, hM, hU⟩ := SurgeryChain.exists_knot_surgery
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        orientation := Manifold.sphereOrientation 3 } T hN.2.1 f (Fin.last n)
    have hue : surgeryRelationMatrix (T.sublink e) (f ∘ e) (fun _ => 1) =
        Matrix.diagonal (u ∘ e) := by
      rw [SurgeryChain.surgeryRelationMatrix_sublink, hu,
        Matrix.submatrix_diagonal _ _ e.injective]
    have hM' := isIntegralHomologySphere_of_diagonal hM hue fun i => hunit (e i)
    obtain ⟨W, hW, φ, hφ⟩ := hU (f (Fin.last n)) N (by rwa [Function.update_eq_self])
    have hW' := isIntegralHomologySphere_of_diffeomorph φ.symm
      (isIntegralHomologySphere_of_diagonal hN hu hunit)
    exact (hdiffeo W N ⟨φ, hφ⟩).1
      ((hknot M W hM' hW' K U _ hW).1 (ih _ _ _ M hM _ hue fun i => hunit (e i)))

/-- **Integral homology spheres from the three-sphere.**  A property of closed oriented
three-manifolds which holds for the three-sphere, does not see orientation preserving
diffeomorphisms and does not see integral surgery on a knot between integral homology spheres
holds for every integral homology sphere. -/
theorem induction_of_isIntegralHomologySphere
    (hsphere : P { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                   orientation := Manifold.sphereOrientation 3 })
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      (P M ↔ P N))
    (hknot : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsIntegralHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (a : ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        (P M ↔ P N))
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    P M := by
  obtain ⟨S, Φ, hΦ⟩ := M.orientation.exists_orientedHomologySphere_other hM
  obtain ⟨K, f, hlk, hf, hK⟩ :=
    Canon.OrientedHomologySphere.exists_splitLink_integralSurgery S
  set L := Knot.Link.ofPeriodOne K (Equiv.refl _)
  obtain ⟨T, hT, hTo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (subset_univ _)
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    T hTo (p := fun i => f (Equiv.refl _ i)) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := Export.diffeomorphic_of_isSurgery (hN.isSurgery_toSphere hT fun _ => rfl)
    ((Kirby.isSurgery_of_isIntegralSurgery hK (Equiv.refl _)).of_diffeomorphic
      ⟨Φ.symm, hΦ.diffeomorph_symm⟩)
  refine (hdiffeo N M ⟨φ, hφ⟩).1 (of_diagonal hsphere hdiffeo hknot _ _ T _ N hN
    (fun i => f (Equiv.refl _ i)) ?_ fun i => hf _)
  ext a b
  rw [surgeryRelationMatrix_apply]
  rcases eq_or_ne a b with rfl | h
  · simp [Knot.Link.linkingMatrix,
      (Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).1 hT a]
  · rw [if_neg h, Knot.Link.linkingMatrix_apply_of_ne _ _ h, Matrix.diagonal_apply_ne _ h,
      Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne K (Equiv.refl _) h, hlk]
    simp

end FloerTheory.InvolutiveCobordism

end
