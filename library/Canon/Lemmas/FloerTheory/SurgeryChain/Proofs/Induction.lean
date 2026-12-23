/-
Rational homology spheres are reached from the 3-sphere by integral surgeries on knots through
rational homology spheres.
-/
import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.FloerTheory.SurgeryChain.Diagonal
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.FloerTheory.SurgeryChain.RationalSphere
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# Rational homology spheres from the 3-sphere, one knot at a time

A property of closed oriented 3-manifolds which holds for the 3-sphere, is invariant under
orientation preserving diffeomorphisms and is kept, in both directions, by integral surgeries on
knots between rational homology spheres holds for every rational homology sphere.  Start from an
integral surgery on a link with a determinant other than zero.  Where a principal minor is not
zero the component left out is one such surgery away from a surgery on fewer components; where
all of them vanish the framing of any component moves by one by such a surgery, and the
determinant does not change.

## Main results

* `FloerTheory.SurgeryChain.induction_of_isRationalHomologySphere`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3

noncomputable section

namespace FloerTheory.SurgeryChain

variable {P : BordismB.ClosedOrientedManifold 3 → Prop}

/-- The induction for the integral surgeries on links of the 3-sphere. -/
theorem of_det_ne_zero
    (hsphere : P { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                   orientation := Manifold.sphereOrientation 3 })
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      (P M ↔ P N))
    (hknot : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (a : ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        (P M ↔ P N)) :
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (T : Knot.Tube L) (f : Fin n → ℤ) (N : BordismB.ClosedOrientedManifold 3),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
      (surgeryRelationMatrix T f (fun _ => 1)).det ≠ 0 → P N := by
  intro n
  induction n with
  | zero =>
    intro L T f N hN _
    have h₀ := isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hN.2.1
    rw [Subsingleton.elim f fun _ => 1,
      Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at hN
    rw [Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at h₀
    exact (hdiffeo _ N (h₀.exists_diffeomorph hN)).1 hsphere
  | succ n ih =>
    intro L T f N hN hdet
    have hT := hN.2.1
    let Y : BordismB.ClosedOrientedManifold 3 :=
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        orientation := Manifold.sphereOrientation 3 }
    set B := surgeryRelationMatrix T (fun _ => 0) (fun _ => 1)
    have hB := surgeryRelationMatrix_eq_add_diagonal T
    revert N
    rw [hB] at hdet
    refine induction_diagonal B (Q := fun f => ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation → P N)
      ?_ ?_ hdet
    · intro f i hd hm N hN
      obtain ⟨e, M, K, U, he, hM, hU⟩ := exists_knot_surgery Y T hT f i
      have hMd : (surgeryRelationMatrix (T.sublink e) (f ∘ e) fun _ => 1).det ≠ 0 := by
        rwa [surgeryRelationMatrix_sublink, hB, funext he]
      have hMP := ih _ _ _ M hM hMd
      obtain ⟨W, hW, φ, hφ⟩ := hU (f i) N (by rwa [Function.update_eq_self])
      have hN' : IsRationalHomologySphere (𝓡 3) N.carrier :=
        (isRationalHomologySphere_iff_det_ne_zero hN).2 (by rwa [hB])
      have hW' : IsRationalHomologySphere (𝓡 3) W.carrier :=
        (isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hN'
      exact (hdiffeo W N ⟨φ, hφ⟩).1
        ((hknot M W ((isRationalHomologySphere_iff_det_ne_zero hM).2 hMd) hW' K U _ hW).1 hMP)
    · intro f i δ hδ hd hd' hQ N hN
      obtain ⟨e, M, K, U, he, hM, hU⟩ := exists_knot_surgery Y T hT f i
      obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery Y T hT
        (p := Function.update f i (f i + δ)) (q := fun _ => 1) fun _ => isCoprime_one_right
      obtain ⟨W, hW, φ, hφ⟩ := hU (f i) N (by rwa [Function.update_eq_self])
      obtain ⟨W', hW', φ', hφ'⟩ := hU (f i + δ) N' hN'
      obtain ⟨K', U', b, hb⟩ := exists_integral_surgery_of_succ hδ hW hW'
      have hWq := (isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2
        ((isRationalHomologySphere_iff_det_ne_zero hN).2 (by rwa [hB]))
      have hWq' := (isRationalHomologySphere_iff_of_homeomorph φ'.toHomeomorph).2
        ((isRationalHomologySphere_iff_det_ne_zero hN').2 (by rwa [hB]))
      exact (hdiffeo W N ⟨φ, hφ⟩).1 ((hknot W W' hWq hWq' K' U' b hb).2
        ((hdiffeo W' N' ⟨φ', hφ'⟩).2 (hQ N' hN')))

/-- **Rational homology spheres from the 3-sphere.**  A property of closed oriented 3-manifolds
which holds for the 3-sphere, does not see orientation preserving diffeomorphisms and does not see
integral surgery on a knot between rational homology spheres holds for every rational homology
sphere. -/
theorem induction_of_isRationalHomologySphere
    (hsphere : P { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                   orientation := Manifold.sphereOrientation 3 })
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      (P M ↔ P N))
    (hknot : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (a : ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        (P M ↔ P N))
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    P M := by
  have := hM.2.2.2.2.1
  obtain ⟨m, ⟨L, f⟩, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨T, hT, hTo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (subset_univ _)
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    T hTo (p := f) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := Export.diffeomorphic_of_isSurgery
    (SlopeFillings.isSurgery_toSphere_of_eq_one hN hT fun _ => rfl) hL
  exact (hdiffeo N M ⟨φ, hφ⟩).1 (of_det_ne_zero hsphere hdiffeo hknot _ _ T f N hN
    ((isRationalHomologySphere_iff_det_ne_zero hN).1
      ((isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hM)))

end FloerTheory.SurgeryChain
