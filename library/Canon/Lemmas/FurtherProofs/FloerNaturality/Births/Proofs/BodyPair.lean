/-
Pairs of handlebodies with a common boundary and a Chern class.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Surface.Basic

/-!
# Pairs of handlebodies

Two handlebodies with a common boundary surface are two normal subgroups of its fundamental group.
A `Spin^c` structure on their union enters through the values of its first Chern class: these are
integers for the windings of maps from the surface to the circle that die on both sides.

## Main definitions

* `FurtherProofs.FloerNaturality.BodyPair F`: pairs of handlebodies with boundary `F`;
* `FurtherProofs.FloerNaturality.Cut.addCut`, `FurtherProofs.FloerNaturality.Cut.addDual`: one
  more handle, over which the circle of a cut or a dual circle bounds;
* `FurtherProofs.FloerNaturality.BodyPair.IsExchange`: exchanges of circles for dual ones.
-/

noncomputable section

open Set Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The windings along the loops that die in a body. -/
def Body.windings (V : Body F) : Submodule ℤ (H1 F →ₗ[ℤ] ℤ) :=
  Submodule.span ℤ {L | ∃ (γ : C(Circle, F)) (p : Path F.point F.point),
    (∀ t : unitInterval, p t = γ (Circle.exp (2 * Real.pi * t))) ∧
      FundamentalGroup.fromPath (.mk p) ∈ V ∧ degree γ = L}

/-- The circles `a` are a complete system of the body: as many as the genus of the surface, which is
positive. -/
structure Body.IsCompleteSystem (V : Body F) {g : ℕ} (a : Fin g → SimpleClosedCurve (𝓡 2) F) :
    Prop where
  pos : 0 < g
  isOfType : Surface.IsOfType F g 0 0
  isOfSystem : V.IsOfSystem a

/-- The windings that die in two bodies, with the values of the class `κ` there. -/
def chernLabel (V X : Body F) (κ : H1 F) : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ) :=
  {z | z.1 ∈ V.windings ⊓ X.windings ∧ z.1 κ = z.2}

/-- Two handlebodies with the boundary `F` and the values of a first Chern class on the windings
that die in both. -/
@[ext]
structure BodyPair (F : BasedSurface) where
  /-- The first handlebody. -/
  lower : Body F
  /-- The second handlebody. -/
  upper : Body F
  /-- The windings that die in both, with the values of the class. -/
  label : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)
  exists_lower : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), lower.IsCompleteSystem a
  exists_upper : ∃ (g : ℕ) (b : Fin g → SimpleClosedCurve (𝓡 2) F), upper.IsCompleteSystem b
  exists_label : ∃ κ, label = chernLabel lower upper κ

/-- Complete systems `b` of `X` and `b'` of `X'`: some circles of `b` are exchanged for dual ones
that bound in `V`. -/
structure IsExchangeSystem (V X X' : Body F) {g : ℕ} (b b' : Fin g → SimpleClosedCurve (𝓡 2) F) :
    Prop where
  left : X.IsCompleteSystem b
  right : X'.IsCompleteSystem b'
  disjoint (i j : Fin g) (hij : i ≠ j) : Disjoint (b i).range (b' j).range
  exchange (i : Fin g) : (b i).range = (b' i).range ∨ V.Bounds (b' i) ∧
    (b i).IsTransverse (b' i) ∧ ∃ x, (b i).range ∩ (b' i).range = {x}

/-- The second pair has the same first handlebody, and some circles of the second one are exchanged
for dual circles that bound in the first one. -/
structure BodyPair.IsExchange (P Q : BodyPair F) : Prop where
  lower_eq : Q.lower = P.lower
  label_subset : P.label ⊆ Q.label
  exists_system : ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F),
    IsExchangeSystem P.lower P.upper Q.upper b b'

namespace Cut

variable (K : Cut F)

/-- The handlebody with one more handle, over which the circle of the cut bounds. -/
def addCut (V : Body K.base) : Body F :=
  Subgroup.normalClosure {l | ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
    (∀ t, p t ∉ K.curve.range) ∧ (∀ t, q t = K.cap.toFun (p t)) ∧
      FundamentalGroup.fromPath (.mk q) ∈ V ∧ FundamentalGroup.fromPath (.mk p) = l}

/-- The handlebody with one more handle, over which the dual circle `e` bounds. -/
def addDual (e : K.Dual) (X : Body K.base) : Body F :=
  Subgroup.normalClosure ({l | ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
    (∀ t, p t ∉ K.curve.range ∪ e.curve.range) ∧ (∀ t, q t = K.cap.toFun (p t)) ∧
      FundamentalGroup.fromPath (.mk q) ∈ X ∧ FundamentalGroup.fromPath (.mk p) = l} ∪
    {l | ∃ (u : Path F.point (e.curve 0)) (p : Path (e.curve 0) (e.curve 0)),
      (∀ t, p t = e.curve t) ∧ FundamentalGroup.fromPath (.mk ((u.trans p).trans u.symm)) = l})

/-- The class `κ'` of the surface is the class `κ` of the capped surface off the circle. -/
def LiftsClass (κ : H1 K.base) (κ' : H1 F) : Prop :=
  ∃ (u : C(K.base, Circle)) (u' : C(F, Circle)), cls u = κ ∧ cls u' = κ' ∧
    ∀ x ∉ K.curve.range, u' x = u (K.cap.toFun x)

end Cut

end FurtherProofs.FloerNaturality
