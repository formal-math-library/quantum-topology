import Canon.Bridge.Proofs.Bord2.Geometry.EmbedCylinder
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Cylinders on oriented submanifolds

The proofs on extended field theories take the cylinder on an oriented submanifold `M` of a normed
space `V` to be the set `ℝ × M` in `ℝ × V`, with signs of its tangent frames. It is the product
manifold `ℝ × M` with the official product orientation, the line first.

## Main results

* `Published2.Links.Submanifold.cylinderDiffeo`: the cylinder is the product `ℝ × M`.
* `Published2.Links.Submanifold.preserves_cylinderDiffeo`: it has the product orientation.
-/

open Canon Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The cylinder on a submanifold `M` is the product of the line and `M`, whatever the signs. -/
def cylinderDiffeo {ε : Type*} [InvolutiveNeg ε] (M : SignedSubmanifold ε d V) :
    (ℝ × M.Space) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 d), 𝓡 (d + 1)⟯ M.cylinder.Space where
  toFun p := M.cylinder.point (p.1, M.incl p.2) ⟨trivial, M.incl_mem p.2⟩
  invFun q := ((M.cylinder.incl q).1, M.point (M.cylinder.incl q).2 (M.cylinder.incl_mem q).2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := M.cylinder.contMDiff_of_incl
    (contMDiff_fst.prodMk_space (M.contMDiff_incl.comp contMDiff_snd))
  contMDiff_invFun := (contDiff_fst.contMDiff.comp M.cylinder.contMDiff_incl).prodMk
    (M.contMDiff_of_incl (contDiff_snd.contMDiff.comp M.cylinder.contMDiff_incl))

/-- The cylinder has the points `(t, p)` of `ℝ × V` with `p` in `M`. -/
theorem incl_cylinderDiffeo {ε : Type*} [InvolutiveNeg ε] (M : SignedSubmanifold ε d V)
    (p : ℝ × M.Space) : M.cylinder.incl (cylinderDiffeo M p) = (p.1, M.incl p.2) :=
  rfl

/-- **The cylinder on an oriented submanifold** `M` is `ℝ × M` with the product orientation. -/
theorem preserves_cylinderDiffeo (M : SignedSubmanifold ℤˣ d V) :
    (Manifold.lineOrientation.prod (.ofOther M.orientation)).Preserves
      (.ofOther M.cylinder.orientation) (cylinderDiffeo M) := fun p => by
  refine SignedSubmanifold.preservesAt_prod_cylinder (c := id) (g := id) (a := 1)
    ((cylinderDiffeo M).contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id
    mdifferentiableAt_id (.of_forall (incl_cylinderDiffeo M)) (finrank_self ℝ)
    finrank_euclideanSpace_fin ?_ ?_ (Manifold.Orientation.preservesAt_id _ _)
  · have h := isPositiveFrame_orientation_self
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
    rwa [show ⇑((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) = fun _ => 1
      from funext fun i => by simp] at h
  · rw [mfderiv_id]
    exact one_pos

end Published2.Links.Submanifold
