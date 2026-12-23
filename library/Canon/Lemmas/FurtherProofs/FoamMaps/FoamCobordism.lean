/-
Auxiliary choices on the cobordisms of foams.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamBifold
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite
import Canon.Lemmas.FurtherProofs.Webs.Collars

/-!
# Cobordisms of foams

The auxiliary choices on the completed cobordism of a foam, and good ones.  The perturbations on the
ends may be exchanged; a composite stays one.

## Main definitions

* `FurtherProofs.FoamMaps.FoamCobordism`, `FurtherProofs.FoamMaps.FoamCobordism.IsGood`
* `InstantonWeb.CylinderCobordism.perturb`: the cobordism with other perturbations on its ends.
* `FurtherProofs.FoamMaps.Composite.perturb`
-/

open Set InstantonWeb FoamBifolds

noncomputable section

namespace FurtherProofs.FoamMaps

section Foams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}

/-- Auxiliary choices on the completed cobordism of a foam with the balls `ρ` at infinity. -/
abbrev FoamCobordism (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) (ρ : ℝ → ℝ) : Type _ :=
  CylinderCobordism a.data.metric a.data.perturbation b.data.metric b.data.perturbation
    (foamSharpSet F ρ) (markedTube ρ) (hopfBand ρ)

/-- Good choices have convex charts, the metric of a foam, and regular moduli spaces of dimension at
most one. -/
structure FoamCobordism.IsGood (X : FoamCobordism F a b ρ) : Prop where
  convex (i : X.atlas.Index) : Convex ℝ (X.atlas.domain i)
  isFoamMetric : IsFoamMetric X.metric
  isGoodUpTo : X.IsGoodUpTo 1

end Foams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}

/-- The cobordism with other perturbations on its ends. -/
def _root_.InstantonWeb.CylinderCobordism.perturb (X : CylinderCobordism g π g' π' S₁ U₁ w₁)
    (p : CollarPerturbation A U w) (q : CollarPerturbation A' U' w') :
    CylinderCobordism g π g' π' S₁ U₁ w₁ :=
  { X with
    leftCollar := p.start
    rightCollar := q.start
    collar_pos := ⟨p.pos, q.pos⟩
    leftPerturbation := p.profile
    rightPerturbation := q.profile }

/-- A composite stays one with other perturbations. -/
def Composite.perturb {X : CylinderCobordism g π g' π' S₁ U₁ w₁}
    {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂} {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃}
    (h : Composite X Y Z) (p : CollarPerturbation A U w) (q : CollarPerturbation A'' U'' w'') :
    Composite X Y (Z.perturb p q) :=
  { h with }

end FurtherProofs.FoamMaps
