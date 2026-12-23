/-
The classes of vector fields without zeros on the surgery along the unknot framed by zero.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Values
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The integers as classes of vector fields

On the surgery along the great circle framed by `0`, which is `S¹ × S²`, the degree on the meridian
sphere is a bijection from the classes of vector fields without zeros to the integers.

## Main results

* `Manifold3.ZeroSurgery.exists_equiv_int`: the bijection; it changes its sign with the field and
  grows by one with a twist along the new core.
* `Manifold3.ZeroSurgery.exists_isSurgeryMap`: the surgery exists, as a closed connected manifold.
-/

open scoped Manifold ContDiff
open Set Metric SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}

/-- **The classes are the integers.**  Opposite fields have opposite numbers, and a twist along the
core of the new solid torus adds one. -/
theorem exists_equiv_int
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) (hT' : IsNewTube φ T') :
    ∃ e : SmoothEulerStructure (𝓡 3) M ≃ ℤ,
      (∀ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
        (hu' : IsRelativeVectorField (𝓡 3) fun x => -u x),
        e (SmoothEulerStructure.mk _ hu') = -e (SmoothEulerStructure.mk u hu)) ∧
      ∀ (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
        (hv : IsRelativeVectorField (𝓡 3) v), IsTwistOn univ T' u v →
          e (SmoothEulerStructure.mk v hv) = e (SmoothEulerStructure.mk u hu) + 1 := by
  have := hφ.1
  have hex : ∀ σ : SmoothEulerStructure (𝓡 3) M, ∃ d : ℤ,
      ∀ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u),
        SmoothEulerStructure.mk u hu = σ → HasSphereDegree φ T' 1 u d := fun σ => by
    induction σ using Quotient.ind with
    | _ w =>
      obtain ⟨d, hd⟩ := exists_hasSphereDegree hφ hT' w.2 le_rfl
      exact ⟨d, fun u hu h => hd.congr hφ hT' le_rfl (Quotient.exact h.symm) w.2⟩
  choose f hf using hex
  have hneg : ∀ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (hu' : IsRelativeVectorField (𝓡 3) fun x => -u x),
      f (SmoothEulerStructure.mk _ hu') = -f (SmoothEulerStructure.mk u hu) := fun u hu hu' =>
    (hf _ _ hu' rfl).unique hφ hT' hu'.2.1 le_rfl ((hf _ u hu rfl).neg hφ hT' hu.2.1 le_rfl)
  have htw : ∀ (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (hv : IsRelativeVectorField (𝓡 3) v), IsTwistOn univ T' u v →
        f (SmoothEulerStructure.mk v hv) = f (SmoothEulerStructure.mk u hu) + 1 :=
    fun u v hu hv h => (hf _ v hv rfl).unique hφ hT' hv.2.1 le_rfl
      (hasSphereDegree_twist hφ hT' hu hv h (hf _ u hu rfl))
  refine ⟨Equiv.ofBijective f ⟨fun σ τ h => ?_, fun n => ?_⟩, hneg, htw⟩
  · induction σ using Quotient.ind with
    | _ u =>
      induction τ using Quotient.ind with
      | _ v => exact Quotient.sound (homologous_of_hasSphereDegree hφ hT' u.2 v.2 (hf _ _ u.2 rfl)
          (h ▸ hf _ _ v.2 rfl))
  · have hup : ∀ (k : ℕ) (m : ℤ), m ∈ range f → m + k ∈ range f := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        intro m hm
        obtain ⟨σ, hσ⟩ := ih m hm
        obtain ⟨u, v, hu, hv, rfl, h⟩ := exists_twist T' σ
        exact ⟨_, (htw u v hu hv h).trans (by rw [hσ]; push_cast; ring)⟩
    have hdown : ∀ m : ℤ, m ∈ range f → -m ∈ range f := by
      rintro m ⟨σ, rfl⟩
      induction σ using Quotient.ind with
      | _ u => exact ⟨_, hneg u.1 u.2 u.2.neg⟩
    obtain ⟨σ, -⟩ := UnknotCharge.exists_isChargeStructure_zero_one hφ
    have h := hup (n + f σ + (n + f σ).natAbs).toNat _
      (hdown _ (hup (n + f σ).natAbs _ ⟨σ, rfl⟩))
    rwa [show -(f σ + ((n + f σ).natAbs : ℤ)) + ((n + f σ + (n + f σ).natAbs).toNat : ℤ) = n by
      omega] at h

/-- The surgery along the great circle framed by `0` exists as a closed connected manifold, with
its new solid torus. -/
theorem exists_isSurgeryMap :
    ∃ (N : BordismB.ClosedOrientedManifold 3)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier)
      (K : Knot.Link (𝓡 3) N.carrier 1) (T' : Knot.Tube K), ConnectedSpace N.carrier ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 N.orientation φ ∧
          IsNewTube φ T' := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast) 0 zero_le_one)
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    (tube 0) (fun i => preserves_sphereOrientation 0 i) (p := 0) (q := 1)
    fun _ => isCoprime_one_right
  have := hN.pathConnectedSpace
  obtain ⟨φ, hφ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 N.orientation).1 hN
  obtain ⟨K, T', hT', -⟩ := UnknotCharge.exists_directedTube_zero hφ
  exact ⟨N, φ, K, T', inferInstance, hφ, hT'⟩

end Manifold3.ZeroSurgery
