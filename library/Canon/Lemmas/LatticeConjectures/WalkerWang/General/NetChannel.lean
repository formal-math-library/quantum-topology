import Canon.Lemmas.LatticeConjectures.Modular.WordProduct
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Channels of two layers of the nets of one curve

Two layers of the same selected points with the labels `s` and `t` are projected, sheet by sheet,
to one channel at each point: in the top sheet the first layer passes over, in the bottom one
under.

## Main definitions

* `LatticeConjectures.Modular.sheetChannel`: the projection of two pairs of words.
* `LatticeConjectures.Modular.netChannel`: the projection of two bundles of an edge.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) {s t : M}
  (ch : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u)

/-- The point of a channel: its label and the direction of the curve there. -/
noncomputable abbrev channelPoint (x : Γ.SidePoint L.mid L.corner) : M × Bool :=
  ((ch x).1, isExit L x)

/-- Two layers of sheeted words projected to the channels, the first one over in the top sheet and
under in the bottom one. -/
noncomputable def sheetChannel (w : Bool → List (Γ.SidePoint L.mid L.corner)) :
    sheetPair L T (fun _ => s) w ⊗ sheetPair L T (fun _ => t) w ⟶
      pointsPair T (channelPoint L ch) w :=
  letI := B.braidedCategory
  (@wordChannel M _ _ T (reverseBraiding T.Obj) _ _ _ ch (isExit L) (w false),
    wordChannel ch (isExit L) (w true))

/-- Two bundles of an edge projected to the channels. -/
noncomputable def netChannel (e : E) :
    letI := B.braidedCategory
    netBundle L act dir T (fun _ => s) e ⊗ netBundle L act dir T (fun _ => t) e ⟶
      (tensor T.Obj).obj (pointsPair T (channelPoint L ch) (bundleWord L act dir e)) :=
  letI := B.braidedCategory
  μ (tensor T.Obj) _ _ ≫ (tensor T.Obj).map (sheetChannel L B ch (bundleWord L act dir e))

end LatticeConjectures.Modular
