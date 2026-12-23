/-
The sign at which two circles cross on a surface of a manifold, read in space.
-/
import Canon.Knot.TripleProduct
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SpaceChart
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ToBase

/-!
# Crossing signs read in space

A surface is placed in an oriented manifold, and a map to space preserves orientation.  The sign at
which two curves cross on the surface is, up to a global sign, that of the triple product of their
velocities in space and a vector that points out of the low side.

## Main results

* `FurtherProofs.ContactClass.isPositiveFrame_euclidean_iff`: frames of space.
* `FurtherProofs.ContactClass.sign_tripleProduct_picture`: the sign of a crossing.
* `FurtherProofs.ContactClass.exists_carried`: functions carried to space.
-/

open Set Function FloerAnalysis Canon Knot HeegaardFloer Topology
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The determinant of a frame of space is its triple product. -/
private theorem det_reindex_eq (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)).det
        (fun i => u (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)) =
      tripleProduct (u 0) (u 1) (u 2) := by
  rw [Module.Basis.det_reindex, Module.Basis.det_apply, ← Matrix.det_transpose, tripleProduct]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-- The frames of space that are positive for one orientation or the other. -/
theorem isPositiveFrame_euclidean_iff (x : EuclideanSpace ℝ (Fin 3))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun x)
        (fun i => u (Fin.cast finrank_euclideanSpace_fin i)) ↔
      0 < tripleProduct (u 0) (u 1) (u 2)) ∧
    (IsPositiveFrame ((-Manifold.Orientation.euclidean 3).toFun x)
        (fun i => u (Fin.cast finrank_euclideanSpace_fin i)) ↔
      tripleProduct (u 0) (u 1) (u 2) < 0) := by
  have ho : (Manifold.Orientation.euclidean 3).toFun x =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation :=
    (Module.Basis.orientation_reindex _ _).symm
  have h : (-Manifold.Orientation.euclidean 3).toFun x =
      -(Manifold.Orientation.euclidean 3).toFun x := rfl
  rw [h, ho, ← det_reindex_eq]
  exact ⟨isPositiveFrame_rayOfNeZero _, isPositiveFrame_neg_rayOfNeZero _⟩

/-- The triple product of the images of two vectors of the plane. -/
theorem tripleProduct_plane (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a b : ℂ)
    (v : EuclideanSpace ℝ (Fin 3)) : tripleProduct (L a) (L b) v =
      ((starRingEnd ℂ) a * b).im * tripleProduct (L 1) (L Complex.I) v := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h a, h b]
  simp [tripleProduct, Matrix.det_fin_three]
  ring

variable {X : BasedThreeManifold} {P : PointedDiagram} {ι : P.Surface → X.carrier}
  {h : X.carrier → ℝ} {Ψ : X.carrier → EuclideanSpace ℝ (Fin 3)}

/-- The velocity of a curve on a surface read in space. -/
theorem deriv_picture {c : Circle → P.Surface} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hΨ : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ (ι (c 1))) :
    deriv (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) 0 =
      differential (𝓡 3) (𝓡 3) Ψ (ι (c 1)) (differential 𝓘(ℝ, ℂ) (𝓡 3) ι (c 1) (velocity c 1)) := by
  have e : (fun θ : ℝ => c (1 * Circle.exp θ)) = fun θ => c (Circle.exp θ) := by simp
  have h1 := MOV.mdifferentiableAt_angle hc 1 0
  have h2 := (MOV.velocity_eq_mfderiv h1).trans
    (congrArg (fun f : ℝ → P.Surface => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f 0 (1 : ℝ) : ℂ)) e)
  rw [e] at h1
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) ι (c (Circle.exp 0)) := hι.mdifferentiable (by simp) _
  have h4 : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ (ι (c (Circle.exp 0))) := by rwa [Circle.exp_zero]
  have h5 := mfderiv_comp (0 : ℝ) h4 (h3.comp (0 : ℝ) h1)
  have h6 := mfderiv_comp (0 : ℝ) h3 h1
  have h7 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) 0 (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Ψ (ι (c (Circle.exp 0)))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c (Circle.exp 0)) (velocity c 1)) := by
    rw [h2]
    exact (DFunLike.congr_fun h5 (1 : ℝ)).trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) Ψ _) (DFunLike.congr_fun h6 (1 : ℝ)))
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  rw [Circle.exp_zero] at h7
  exact h7

/-- **The sign of a crossing in space.**  The surface is placed for the opposite orientation, with
the set where the function is negative on its low side. -/
theorem sign_tripleProduct_picture {V : Set X.carrier} {c c' : Circle → P.Surface}
    (hp : MOV.IsPlaced (M := (reversed X).toClosed) P ∅ V ι) (hV : ∀ y, y ∈ V ↔ h y < 0)
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') (h1 : c 1 = c' 1)
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (ι (c 1)))
    (hd : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ (ι (c 1)))
    (hΨ : X.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Ψ (ι (c 1)))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (ι (c 1)) v) :
    Real.sign (tripleProduct (deriv (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) 0)
      (deriv (fun s : ℝ => Ψ (ι (c' (Circle.exp s)))) 0) (differential (𝓡 3) (𝓡 3) Ψ (ι (c 1)) v)) =
      -(crossingSign c c' 1 1 : ℝ) := by
  set L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (differential (𝓡 3) (𝓡 3) Ψ (ι (c 1))).comp
    (differential 𝓘(ℝ, ℂ) (𝓡 3) ι (c 1))
  have e1 : deriv (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) 0 = L (velocity c 1) :=
    deriv_picture hc hp.contMDiff hd
  have e2 : deriv (fun s : ℝ => Ψ (ι (c' (Circle.exp s)))) 0 = L (velocity c' 1) := by
    rw [deriv_picture hc' hp.contMDiff (h1 ▸ hd), ← h1]
    rfl
  have hneg : tripleProduct (L 1) (L Complex.I) (differential (𝓡 3) (𝓡 3) Ψ (ι (c 1)) v) < 0 := by
    obtain ⟨hfin, hpres⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 hΨ.neg_neg
    have h2 := (hpres _).1 (hp.oriented (c 1) v ⟨h, hh, .of_forall hV, hv⟩)
    exact (isPositiveFrame_euclidean_iff _ fun i => differential (𝓡 3) (𝓡 3) Ψ (ι (c 1))
      (![differential 𝓘(ℝ, ℂ) (𝓡 3) ι (c 1) 1, differential 𝓘(ℝ, ℂ) (𝓡 3) ι (c 1) Complex.I, v]
        i)).2.1 h2
  rw [e1, e2, tripleProduct_plane, crossingSign]
  rcases lt_trichotomy ((starRingEnd ℂ) (velocity c 1) * velocity c' 1).im 0 with h2 | h2 | h2
  · rw [sign_neg h2, Real.sign_of_pos (mul_pos_of_neg_of_neg h2 hneg)]
    simp
  · rw [h2, sign_zero, zero_mul, Real.sign_zero]
    simp
  · rw [sign_pos h2, Real.sign_of_neg (mul_neg_of_pos_of_neg h2 hneg)]
    simp

/-- A smooth function is carried along an embedding in space. -/
theorem exists_carried {U V : Set X.carrier} (hΨ : InjOn Ψ V) (hU : IsOpen U) (hUV : U ⊆ V)
    (hl : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ x ∈ V, f (Ψ x) = h x) ∧ IsOpen (Ψ '' U) ∧
      ContDiffOn ℝ ∞ f (Ψ '' U) := by
  have : Nonempty X.carrier := ⟨X.basepoint⟩
  obtain ⟨e, hs, ht, he, -, h2⟩ :=
    Manifold.exists_openPartialHomeomorph_of_injOn hU (hΨ.mono hUV) hl
  have hinv : ∀ x ∈ V, invFunOn Ψ V (Ψ x) = x := fun x hx => hΨ.leftInvOn_invFunOn hx
  refine ⟨h ∘ invFunOn Ψ V, fun x hx => congrArg h (hinv x hx), ht ▸ e.open_target, ?_⟩
  rw [← contMDiffOn_iff_contDiffOn, ← ht]
  refine (hh.comp_contMDiffOn h2).congr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := ht.subset hy
  have h3 : e.symm (Ψ x) = x := by rw [← he, e.left_inv (hs ▸ hx)]
  rw [comp_apply, comp_apply, h3, hinv x (hUV hx)]

end FurtherProofs.ContactClass

end
