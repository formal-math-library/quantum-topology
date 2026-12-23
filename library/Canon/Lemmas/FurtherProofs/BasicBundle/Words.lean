/-
Bundles on a curve glued by words in the root elements, and the values of vacua at them.
-/
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops
import Canon.Lemmas.FurtherProofs.LoopAtlas.Elementary
import Canon.Lemmas.FurtherProofs.VerlindeLoops.Basic

/-!
# Words and bundles

A word in the root elements of a group, with coefficients in the functions on the overlap of two
charts of a curve, glues trivial bundles on the charts to a bundle on the curve.  If the second
chart contains a point outside the first one, the expansions of the coefficients at this point give
a vector of each vacuum module, and a vacuum of the first chart has a value at the word.

## Main definitions

* `HopfAlgebra.CellDatum.word`: the product of the root elements of a word.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedBy`: a bundle glued by a point of the group.
* `ClassicalLanglands.Picard.TwoChartCurve.GluesSame`: points that glue isomorphic bundles.
* `ClassicalLanglands.Picard.TwoChartCurve.Disc`: the expansions at the point.
* `HopfAlgebra.CellDatum.VacuumModule`: the vacuum module of a level.
* `HopfAlgebra.CellDatum.VacuumModule.value`: the value of a linear form at a word.
-/

noncomputable section

open HopfAlgebra TensorProduct LieAlgebra.AffineLaurent
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.CellDatum

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type*} [CommRing R] [Algebra k R]

/-- The product of the root elements of a word. -/
def word (w : List (ι × R)) : Points k H R :=
  (w.map fun p => D.x p.1 p.2).prod

end HopfAlgebra.CellDatum

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R]

/-- The family is **glued by** the point `γ` of the group over the overlap: it has trivialisations
over the charts, and `γ` takes that over the second one to that over the first. -/
def IsGluedBy (T : TwoChartTorsor H C R) (γ : Points k H (R ⊗[k] C.A)) : Prop :=
  ∃ (τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) T.P₀)
    (τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) T.P₁),
    AffineTorsor.translateLeft γ (T.ι₁.comp τ₁ fun _ => (AlgHom.commutes _ _).symm) =
      T.ι₀.comp τ₀ fun _ => (AlgHom.commutes _ _).symm

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.Picard.TwoChartCurve

section

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)
  [CommRing R] [Algebra k R]

/-- Two points of the group over the overlap glue isomorphic bundles: they differ by points over
the first chart on the left and over the second one on the right. -/
def GluesSame (γ γ' : Points k H (R ⊗[k] C.A)) : Prop :=
  ∃ (ε : Points k H (R ⊗[k] C.A₀)) (δ : Points k H (R ⊗[k] C.A₁)),
    γ = pointsMap k H ((C.res₀ R).restrictScalars k) ε * γ' *
      pointsMap k H ((C.res₁ R).restrictScalars k) δ

end

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- The expansions of the functions on the overlap at a point of the second chart which is the
complement of the first one. -/
structure Disc {k : Type u} [Field k] (C : TwoChartCurve k) where
  /-- The expansion. -/
  exp : C.A →ₐ[k] LaurentSeries k
  mem_range_iff (a : C.A) : a ∈ C.i₁.range ↔ exp a ∈ LaurentSeries.degreeGE 0
  exists_sub_mem (f : LaurentSeries k) (n : ℤ) : ∃ a, exp a - f ∈ LaurentSeries.degreeGE n
  /-- The variable is a quotient of functions. -/
  exists_eq_X_mul : ∃ a b, b ≠ 0 ∧ exp a = HahnSeries.single 1 1 * exp b

end ClassicalLanglands.Picard.TwoChartCurve

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y) {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  (hκ : κ.lieInvariant (PointDerivation ℂ H)) (hκs : κ.IsSymm)

/-- The **vacuum module** of level `ℓ`: it is simple, has one line of vectors killed by the loops
without poles, and is universal among the modules with such a vector on which the root loops with a
simple pole act nilpotently. -/
structure VacuumModule (ℓ : ℕ) where
  /-- The module. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℂ V]
  /-- The action. -/
  ρ : LevelModule hκ hκs (ℓ : ℂ) V
  isSmooth : IsSmoothModule ρ
  /-- The vacuum vector. -/
  v₀ : V
  isVacuumModule : D.IsVacuumModule ρ v₀
  eq_bot_or_top (S : Submodule ℂ V) (hS : ∀ u, ∀ v ∈ S, ρ.toLieHom u v ∈ S) : S = ⊥ ∨ S = ⊤
  mem_span (v : V)
    (hv : ∀ f ∈ LaurentSeries.degreeGE 0, ∀ x, ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0) :
    v ∈ Submodule.span ℂ {v₀}
  exists_hom (W : Type) [AddCommGroup W] [Module ℂ W] (π : LevelModule hκ hκs (ℓ : ℂ) W) (w : W)
    (hreg : ∀ f ∈ LaurentSeries.degreeGE 0, ∀ x, π.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0)
    (hnil : ∀ i, ∃ k : ℕ,
      (π.toLieHom (loop hκ hκs (HahnSeries.single (-1) 1 ⊗ₜ D.rootVector i)) ^ k) w = 0) :
    ∃ F : V →ₗ[ℂ] W, F v₀ = w ∧ ∀ u v, F (ρ.toLieHom u v) = π.toLieHom u (F v)

namespace VacuumModule

variable {D hκ hκs} {ℓ : ℕ}

instance (N : D.VacuumModule hκ hκs ℓ) : AddCommGroup N.V := N.addCommGroup

instance (N : D.VacuumModule hκ hκs ℓ) : Module ℂ N.V := N.module

variable (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ} (E : C.Disc)

/-- The vacua of the first chart: the linear forms killed by its functions. -/
def vacua : Submodule ℂ (Module.Dual ℂ N.V) where
  carrier := {φ | ∀ a x v, φ (N.ρ.toLieHom (loop hκ hκs (E.exp (C.i₀ a) ⊗ₜ x)) v) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' h h' a x v := by rw [LinearMap.add_apply, h, h', add_zero]
  smul_mem' c φ h a x v := by rw [LinearMap.smul_apply, h, smul_zero]

/-- The value of a linear form at the vector of a word. -/
def value (φ : Module.Dual ℂ N.V) {R : Type} [CommRing R] [Algebra ℂ R]
    (w : List (ι × R ⊗[ℂ] C.A)) : R :=
  evalForm R φ (D.wordVector N.isSmooth N.v₀
    (w.map fun p => (p.1, LaurentSeries.expand E.exp R p.2)))

end VacuumModule

end HopfAlgebra.CellDatum
