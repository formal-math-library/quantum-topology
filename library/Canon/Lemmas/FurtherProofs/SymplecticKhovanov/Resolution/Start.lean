import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SphereFrames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Data
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines

/-!
# Resolutions without planes

## Main results

* `SymplecticKhovanov.isResolution_zero`: a graded submanifold is its own resolution.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov SeidelSmith Set
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- **A graded submanifold is its own resolution**, over no planes. -/
theorem isResolution_zero (K : GradedSubmanifold n) :
    IsResolution (fibre n fun l => (symmetricPoints n l : ℂ)) (fibreVolume n) K.carrier K.grading
      (fun _ : Fin 0 → Bool => K.carrier) (fun _ => K.grading) (withLines 0 K.carrier)
      (fun p => K.grading p.fst) 1 := by
  have h := isGradedLagrangian_withLines (N := 0) K.isGradedLagrangian
  have h1 : ∀ {p : PlaneSpace (Slice n) 0}, p ∈ withLines 0 K.carrier ↔ p.fst ∈ K.carrier :=
    ⟨fun h => h.1, fun h => ⟨h, fun k => k.elim0⟩⟩
  have h2 := (simplyConnected_of_isSpherePower K.isSpherePower).1
  have hK := K.isExactPath.isCompact
  let e : withLines 0 K.carrier ≃ₜ K.carrier :=
    { toFun := fun p => ⟨p.1.fst, p.2.1⟩
      invFun := fun y => ⟨WithLp.toLp 2 (y, 0), h1.2 y.2⟩
      left_inv := fun p => Subtype.ext (WithLp.ofLp_injective 2
        (Prod.ext rfl (Subsingleton.elim _ _)))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact
    { isSubmanifold := h.2.1
      isClosed := by
        have h3 : withLines 0 K.carrier = WithLp.fst ⁻¹' K.carrier := ext fun p => h1
        rw [h3]
        exact hK.isClosed.preimage (by fun_prop)
      isBounded := hK.isBounded.subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.1)
      simplyConnected := e.toHomotopyEquiv.simplyConnectedSpace
      isStablyFramed := isStablyFramed_withLines (isStablyFramed_of_isSpherePower K.isSpherePower)
      mem_quadrants := fun _ _ k => k.elim0
      pos := one_pos
      mem_axes := fun _ _ k => k.elim0
      update_mem := fun _ _ k => k.elim0
      exists_diagonal := ⟨1, one_pos, fun _ _ k => k.elim0⟩
      exists_splitting := fun _ _ k => k.elim0
      mem_zero_iff := fun _ => h1
      mem_corner_iff := fun _ _ => h1
      grading_zero := fun _ _ => by simp [planePoint]
      grading_corner := fun _ _ _ => by simp [planePoint]
      isGradedLagrangian := by simpa using h }

end SymplecticKhovanov
