import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Published.TensorCat.RegradeMonoidal

/-!
# Two functors between twisted categories of graded vector spaces

For two 3-cocycles `ω` and `ω'` on a group `G`, the functor `TensorCat.VecG.relabel` from
`Vec_G^ω` to `Vec_G^ω'` keeps the homogeneous bases, their degrees and the matrices.  The functor
`Published.TensorCat.regrade` is defined along any group homomorphism.  The first is the second
along the identity of `G`.  So are the monoidal structures: both are given by a function
`ψ : G → G → kˣ`, whose coboundary is the quotient of `ω` by `ω'`, and multiply `δ_g ⊗ δ_h` by
`ψ g h`.

## Main results

* `Published.Links.Regrade.relabel`: the functors agree.
* `Published.Links.Regrade.isTensorCochain_id_iff`: the conditions on `ψ` agree.
* `Published.Links.Regrade.tensorator`: the tensor isomorphisms agree.
* `Published.Links.Regrade.relabelMonoidal`: the monoidal structures agree.
-/

open CategoryTheory groupCohomology

universe u v

namespace Published.Links.Regrade

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω ω' : mulCocycles₃ G kˣ}
  {ψ : G → G → kˣ}

/-- The functor `TensorCat.VecG.relabel` between the categories of graded vector spaces twisted by
`ω` and by `ω'` is the functor `Published.TensorCat.regrade` along the identity homomorphism. -/
theorem relabel (ω ω' : mulCocycles₃ G kˣ) :
    TensorCat.VecG.relabel (ω := ω) ω' = Published.TensorCat.regrade ω ω' (MonoidHom.id G) :=
  rfl

/-- A function `ψ` is a monoidal structure on the functor along the identity if and only if the
cocycles `ω` and `ω'` differ by its coboundary. -/
theorem isTensorCochain_id_iff :
    Published.TensorCat.IsTensorCochain ω ω' (MonoidHom.id G) ψ ↔
      ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
  refine forall₃_congr fun a b c => ?_
  rw [MonoidHom.id_apply, MonoidHom.id_apply, MonoidHom.id_apply, mul_right_comm,
    mul_comm _ (ω'.1 a b c), mul_comm (ψ a (b * c)), ← mul_assoc, eq_comm]

/-- The tensor isomorphism `TensorCat.VecG.tensorator` of a function `ψ` is
`Published.TensorCat.regradeTensorIso` for the identity homomorphism: both multiply `δ_g ⊗ δ_h` by
`ψ g h`. -/
theorem tensorator (ω' : mulCocycles₃ G kˣ) (ψ : G → G → kˣ) (X Y : TensorCat.VecG k ω) :
    TensorCat.VecG.tensorator (ω' := ω') ψ X Y =
      Published.TensorCat.regradeTensorIso ω' (MonoidHom.id G) ψ X Y :=
  rfl

/-- The monoidal structure `TensorCat.VecG.relabelMonoidal` for cocycles that differ by the
coboundary of `ψ` is `Published.TensorCat.regradeMonoidal` for the identity homomorphism. -/
theorem relabelMonoidal
    (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c) :
    TensorCat.VecG.relabelMonoidal ψ h =
      Published.TensorCat.regradeMonoidal (isTensorCochain_id_iff.2 h) :=
  rfl

end Published.Links.Regrade
