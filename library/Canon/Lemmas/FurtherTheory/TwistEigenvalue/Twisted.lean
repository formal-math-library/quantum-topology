/-
The Dehn twist of the torus extends over a solid torus in the 3-sphere.
-/
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Conjugate
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreTwist
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidTorus
import Canon.Lemmas.Manifold.TorusMatrixCohomology

/-!
# The Dehn twist of the torus extends over a solid torus

The flat torus bounds the solid torus around the great circle `w = 0` of the 3-sphere in which the
second circle of the plane runs along the great circle and the first one bounds a disk.  The Dehn
twist `Manifold.FlatTorus.dehnTwist` along the first circle extends over this solid torus, by the
twist `(z, w) ↦ (z, w z/|z|)`, so that it adds one turn to a band around the great circle.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_twistedSolidTorus`.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function Manifold.FlatTorus WRT WRT.Clifford

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The flat torus as the product of two circles, the second circle of the plane first. -/
def crossedCircles : flatTorus.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle :=
  circleProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)

/-- Exchanging the two circles reverses the orientation of the torus. -/
theorem preserves_crossedCircles :
    flatTorus.orientation.Preserves (-Surface.torusOrientation) crossedCircles := fun x =>
  (Manifold.Orientation.reverses_prod_swap_of_odd Surface.circleOrientation
    Surface.circleOrientation (by simp) (circleProd x)).comp (preserves_circleProd x)
    ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).contMDiff.mdifferentiableAt (by simp))
    (circleProd.contMDiff.mdifferentiableAt (by simp))

/-- The Dehn twist as a map of pairs of points of the circle. -/
theorem crossedCircles_dehnTwist (x : flatTorus.carrier) :
    crossedCircles (dehnTwist x) =
      ((crossedCircles x).1, (crossedCircles x).2 * (crossedCircles x).1) := by
  obtain ⟨x, rfl⟩ := proj_surjective x
  have hx : x = pt (x 0) (x 1) := by ext i; fin_cases i <;> rfl
  rw [hx, dehnTwist_proj]
  have h : ∀ a b : ℝ, crossedCircles (proj (pt a b)) =
      (Circle.exp (2 * Real.pi * b), Circle.exp (2 * Real.pi * a)) := fun a b =>
    congrArg Prod.swap (circleProd_proj (pt a b))
  rw [h, h, ← Circle.exp_add]
  congr 2
  ring

/-- **The Dehn twist extends over a solid torus of the 3-sphere.**  The 3-sphere is a gluing of two
bordisms `H` and `N` along the flat torus, `H` is the solid torus below the Clifford torus, and the
twist of the 3-sphere about the great circle is a diffeomorphism `φ` of `H` which is the Dehn twist
on the boundary. -/
theorem exists_twistedSolidTorus :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (N : BordismB flatTorus (ClosedOrientedManifold.empty 2))
      (j₁ : H.carrier → (BordismB.sphere 2).carrier) (j₂ : N.carrier → (BordismB.sphere 2).carrier)
      (φ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier),
      BordismB.IsGluing H N (BordismB.sphere 2) j₁ j₂ ∧
      range j₁ = CGP.UnitBall.s3Diffeo ''
        (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
        j₁ (H.outCollar q) =
          CGP.UnitBall.s3Diffeo (Clifford.bicollar (crossedCircles q.2, -(q.1.1 0)))) ∧
      H.orientation.Preserves H.orientation φ ∧
      (∀ w, j₁ (φ w) = CGP.UnitBall.s3Diffeo (coreTwist 1 (CGP.UnitBall.s3Diffeo.symm (j₁ w)))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
        φ (H.outCollar q) = H.outCollar (q.1, dehnTwist q.2) := by
  obtain ⟨H, N, j₁, j₂, hG, hr, ε, hε, hc⟩ :=
    exists_solidTorus crossedCircles preserves_crossedCircles
  let J := CGP.UnitBall.s3Diffeo
  have hJ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation J :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hJ' : (BordismB.sphere 2).orientation.Preserves (Manifold.sphereOrientation 3) J.symm :=
    Manifold.Orientation.Preserves.diffeomorph_symm hJ
  let j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := J.symm ∘ j₁
  have hrj : range j = (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
    rw [range_comp, hr, image_image]
    simp only [J, Diffeomorph.symm_apply_apply, image_id']
  have hmem : ∀ x, x ∈ range j ↔ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := fun x => by
    rw [hrj, mem_compl_iff, SetLike.mem_coe, mem_upper_iff, not_lt]
  have hne : ∀ w, coord₁ (j w : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun w => by
    have h1 := (hmem (j w)).1 (mem_range_self w)
    have h2 := normSq_add (j w)
    exact (normSq₁_pos_iff _).1 (by linarith)
  obtain ⟨φ, hφ, hjφ, hφc⟩ := exists_diffeomorph_comp_eq (W := H) (I := 𝓡 3)
    (oX := Manifold.sphereOrientation 3) (j := j) (Φ := coreTwist 1) (f := dehnTwist)
    (J.symm.continuous.comp hG.1.1) (J.symm.injective.comp hG.2.1.1)
    (fun w hw => ⟨(hG.2.2.2.1 w hw).1.comp _ _ (J.symm.isLocalDiffeomorph _),
      (hJ' _).comp (hG.2.2.2.1 w hw).2 (J.symm.contMDiff.mdifferentiableAt (by simp))
        ((hG.2.2.2.1 w hw).1.mdifferentiableAt (by simp))⟩)
    (fun w _ => ⟨isLocalDiffeomorphAt_coreTwist 1 (hne w), preservesAt_coreTwist 1 (hne w)⟩)
    ⟨fun x hx => (hmem _).2 ((normSq₂_coreTwist 1 x).trans_le ((hmem x).1 hx)),
      fun x _ y _ h => by
        have h := congrArg (coreTwist (-1)) h
        rwa [coreTwist_coreTwist, coreTwist_coreTwist, neg_add_cancel, coreTwist_zero,
          coreTwist_zero] at h,
      fun x hx => ⟨coreTwist (-1) x, (hmem _).2 ((normSq₂_coreTwist _ x).trans_le ((hmem x).1 hx)),
        by rw [coreTwist_coreTwist, add_neg_cancel, coreTwist_zero]⟩⟩
    ⟨ε, hε, fun q hq => by
      have h1 : ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
          j (H.outCollar q) = Clifford.bicollar (crossedCircles q.2, -(q.1.1 0)) := fun q hq => by
        show J.symm (j₁ _) = _
        rw [hc q hq, J.symm_apply_apply]
      refine (congrArg (coreTwist 1) (h1 q hq)).trans ((coreTwist_bicollar 1 _ _ _).trans ?_)
      refine Eq.trans ?_ (h1 (q.1, dehnTwist q.2) hq).symm
      refine congrArg (fun u => Clifford.bicollar (u, -(q.1.1 0))) ?_
      rw [zpow_one]
      exact (crossedCircles_dehnTwist q.2).symm⟩
  refine ⟨H, N, j₁, j₂, φ, hG, hr, ⟨ε, hε, hc⟩, hφ, fun w => ?_, hφc⟩
  rw [← J.apply_symm_apply (j₁ (φ w))]
  exact congrArg J (hjφ w)

end FurtherTheory.TwistEigenvalue
