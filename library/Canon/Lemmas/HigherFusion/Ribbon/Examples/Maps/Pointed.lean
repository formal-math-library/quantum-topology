import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.CompactOpen

/-!
# Maps that are the base point on a given part

For a space `P` with a part `s` and a pointed space `(X, o)` this is the space of maps from `P`
to `X` that are `o` on `s`.  A family of maps that keep the parts acts on these spaces, and a
homotopy of such families gives a homotopy.

## Main definitions

* `HigherFusion.MapsExample.PointedMaps o s`: the maps that are `o` on `s`.
* `HigherFusion.MapsExample.PointedMaps.pre`: precomposition.
* `HigherFusion.MapsExample.PointedMaps.family`: precomposition with a family, jointly.
* `HigherFusion.MapsExample.PointedMaps.homotopyPre`: the homotopy of precompositions.
-/

open Set Topology

noncomputable section

namespace HigherFusion.MapsExample

variable {X : Type} [TopologicalSpace X] (o : X) {P Q S Z : Type} [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace S] [TopologicalSpace Z]

/-- The continuous maps that are the base point on a part. -/
def PointedMaps (s : Set P) : Type :=
  {g : C(P, X) // ∀ x ∈ s, g x = o}

namespace PointedMaps

variable {o} {s : Set P} {t : Set Q} {u : Set S}

/-- The topology is the compact-open one. -/
instance topologicalSpace : TopologicalSpace (PointedMaps o s) :=
  inferInstanceAs (TopologicalSpace {g : C(P, X) // ∀ x ∈ s, g x = o})

/-- The value at a point. -/
def eval (g : PointedMaps o s) (x : P) : X :=
  g.1 x

/-- On the part the value is the base point. -/
theorem eval_of_mem (g : PointedMaps o s) {x : P} (hx : x ∈ s) : g.eval x = o :=
  g.2 x hx

/-- Maps with the same values are equal. -/
theorem ext {g h : PointedMaps o s} (e : ∀ x, g.eval x = h.eval x) : g = h :=
  Subtype.ext (ContinuousMap.ext e)

/-- Evaluation is continuous in the map and the point, on a locally compact space. -/
theorem continuous_eval [LocallyCompactSpace P] :
    Continuous fun p : PointedMaps o s × P => p.1.eval p.2 :=
  ContinuousEval.continuous_eval.comp'
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The base point as a constant map. -/
def base (o : X) (s : Set P) : PointedMaps o s :=
  ⟨ContinuousMap.const P o, fun _ _ => rfl⟩

/-- A continuous family of maps into a space of pointed maps, from its values. -/
def ofValues (v : C(Z × P, X)) (h : ∀ z, ∀ x ∈ s, v (z, x) = o) : C(Z, PointedMaps o s) :=
  ⟨fun z => ⟨v.curry z, h z⟩, v.curry.continuous.subtype_mk _⟩

/-- Precomposition with a map that keeps the parts. -/
def pre (φ : C(P, Q)) (hφ : MapsTo φ s t) : C(PointedMaps o t, PointedMaps o s) :=
  ⟨fun g => ⟨g.1.comp φ, fun _ hx => g.2 _ (hφ hx)⟩,
    (φ.continuous_precomp.comp continuous_subtype_val).subtype_mk _⟩

/-- Precomposition with a family of maps that keep the parts, in the map and the member. -/
def family [LocallyCompactSpace Q] (Φ : C(Z × P, Q)) (hΦ : ∀ z, ∀ x ∈ s, Φ (z, x) ∈ t) :
    C(PointedMaps o t × Z, PointedMaps o s) :=
  ofValues ⟨fun p => p.1.1.eval (Φ (p.1.2, p.2)), continuous_eval.comp'
      ((continuous_fst.comp continuous_fst).prodMk
        (Φ.continuous.comp' ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
    fun _ _ hx => eval_of_mem _ (hΦ _ _ hx)

/-- A homotopy through maps that keep the parts gives a homotopy of precompositions. -/
def homotopyPre [LocallyCompactSpace Q] {φ ψ : C(P, Q)} {hφ : MapsTo φ s t}
    {hψ : MapsTo ψ s t} (H : φ.Homotopy ψ) (hH : ∀ r, ∀ x ∈ s, H (r, x) ∈ t) :
    (pre (o := o) φ hφ).Homotopy (pre ψ hψ) where
  toFun p := family H.toContinuousMap hH (p.2, p.1)
  continuous_toFun := (family H.toContinuousMap hH).continuous.comp continuous_swap
  map_zero_left g := ext fun x => congrArg g.eval (H.apply_zero x)
  map_one_left g := ext fun x => congrArg g.eval (H.apply_one x)

end PointedMaps

end HigherFusion.MapsExample

end
