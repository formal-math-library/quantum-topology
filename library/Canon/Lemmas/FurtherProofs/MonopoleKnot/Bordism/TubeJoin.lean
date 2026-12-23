/-
Composites of bordisms which arise from cylinders by joining two tubes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic

/-!
# Joined tubes

Two three-manifolds are glued crosswise along copies of a surface.  The trace is a bordism `W`, and
another one, `W'`, leads back.  Their composite arises from a cylinder: two tubes, the products of
the surface and a disc, are taken out, and the ends of the rest are joined.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.IsTubeJoin W W' L`: the condition, with the rest `L`.
-/

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

/-- The composite of `W` and `W'` consists of `L` and of a cylinder which joins two ends of `L`.
With another bordism from `K` to itself in place of the latter, the result is the cylinder over
`Y`. -/
structure IsTubeJoin {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} (W : Bordism Y Y') (W' : Bordism Y' Y)
    (L : Bordism (Fin.cons K Y) (Fin.cons K Y)) : Prop where
  exists_composite : ∃ (X C : Bordism Y Y) (R : Bordism (fun _ : Fin 1 => K) fun _ => K),
    ∃ j j' l l' f c, X.IsComposite W W' j j' ∧ C.IsClosure L R l l' ∧ X.IsDiffeomorphism C f ∧
      R.IsCylinder c
  exists_cylinder : ∃ (X C : Bordism Y Y) (R : Bordism (fun _ : Fin 1 => K) fun _ => K),
    ∃ l l' f c, X.IsCylinder c ∧ C.IsClosure L R l l' ∧ X.IsDiffeomorphism C f

end FurtherProofs.MonopoleKnot.Bordism
