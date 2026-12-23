/-
Marked bundles over a cobordism of foams with a given puncture.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Webs.EndSymmetries

/-!
# Marked bundles with a given puncture

A bundle over a cobordism of foams without its tetrahedral points is that of many marked bundles:
near each of the points it may be filled in several ways.

## Main definition

* `InstantonWeb.CylinderCobordism.IsFilling`: such marked bundles.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle.Ends (Puncture)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {hb : ∀ i, Convex ℝ (b.atlas.domain i)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {c d : MarkedConnection X.atlas U₄ w₄}
  {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {hdα : X.left.IsAsymptotic d α (Iic (-1))} {hdβ : X.right.IsAsymptotic d β (Ici 2)}
  {C : Set (Bifold X.atlas)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ} {κ ι : Type}
  {N : κ → SliceDatum (𝓡 3)} {N₀ : ι → SliceDatum (𝓡 3)} {ε : κ → ℝ} {O : Opens (Bifold X.atlas)}
  {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀} (q : ι → Bifold X.atlas)
  (K : Set (Bifold X.atlas)) (W : m.bundle.Ends N ε) (j : OpenPartialHomeomorph O (Bifold X.atlas))
  (W₀ : F₀.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1))

/-- Near `C` the bundle of the model `m'` is that of `m`, with the same ends.  Without the points
`q i` it is the bundle with the ends `W₀`. -/
structure IsFilling
    (m' : (X.bifoldEnds ha hb hdα hdβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (hm : ∀ x, 0 < m.ends.time x → x ∈ C) (hW : ∀ x, 0 < W.time x → x ∈ C) : Prop where
  isRelative : m'.bundle.IsRelative m.bundle C
  ends_eq : m'.ends = isRelative.ends m.ends hm
  nonempty_puncture : Nonempty (Puncture W₀ (isRelative.ends W hW) j q K)

end InstantonWeb.CylinderCobordism
