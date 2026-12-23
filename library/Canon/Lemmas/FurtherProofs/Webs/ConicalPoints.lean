/-
Cobordisms of foams which are cones near their tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices
import Canon.Lemmas.FurtherProofs.Orbifold.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Webs.EndSymmetries
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion

/-!
# Tetrahedral points of cobordisms

Near its tetrahedral points the cobordism of a foam is a cone over an orbifold, with all bundles
over it.  So over the orbifold it has the properties for which sums over all bundles satisfy a
boundary formula.

## Main definition

* `InstantonWeb.CylinderCobordism.IsConical`: cobordisms with such points.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.isConical_bundle`: their bundles over the orbifold.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}

local instance : BorelSpace M := ⟨rfl⟩

section Points

variable (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (hX : ∀ i, Convex ℝ (X.atlas.domain i)) (N₀ : ModTwoSlice) (q : ι → Bifold X.atlas)
  (c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)) (r : ι → ℝ)
  (O : Opens (Bifold X.atlas)) (C : Set (Bifold X.atlas)) (ν : ℕ)

/-- Near the points `q i` the cobordism is a cone over the link `N₀`, with all its bundles.  The
rest is `O`, where bubbles take away the dimension `ν` or more.  The marked region `C` contains none
of the points. -/
structure IsConical : Prop where
  isMarkedRegion : X.IsMarkedRegion C
  isLink : N₀.IsLink
  injective : q.Injective
  isConeAt {P : BifoldBundle X.atlas} {B : FrameOneForm X.atlas} (hB : P.IsConnection B)
    {T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F : QuaternionBundle T}
    {U : Bifold X.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Bifold X.atlas → Matrix (Fin 4) (Fin 4) ℝ} :
    T.IsIsometry (metricFrame X.metric X.isOriented hX) (.refl _) →
      F.IsBundleMap (quaternionBundle X.metric X.isOriented hX hB) (.refl _) U D 0 →
        ∀ i, F.IsConeAt N₀.datum (q i) (c i) (r i)
  isClopenOnStrata (i : ι) : IsClopenOnStrata 𝓘(ℝ, Coord 4) {q i}
  mem_iff (x : Bifold X.atlas) : x ∈ O ↔ ∀ i, x ≠ q i
  hasIndexStep : HasIndexStep ν 𝓘(ℝ, Coord 4) O
  not_isClopenOnStrata (x : Bifold X.atlas) : x ∈ O → ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x}
  notMem (i : ι) : q i ∉ C

end Points

variable [ConnectedSpace M]
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {N₀ : ModTwoSlice} {q : ι → Bifold X.atlas}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {ν : ℕ}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {e : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic e α (Iic (-1))}
  {hβ : X.right.IsAsymptotic e β (Ici 2)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}

/-- **The bundles** over such cobordisms. -/
theorem IsConical.isConical_bundle (h : X.IsConical hX N₀ q c r O C ν) (haf : Official.IsFree a)
    (hbf : Official.IsFree b)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
    (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ) :
    ModTwoSlice.IsConical (N := fun e => (hN e).slice) m.bundle m.ends (X.endGroup ha hb α β) N₀ q c
      r O C ν where
  isLink := h.isLink
  injective := h.injective
  isConeAt := h.isConeAt m.isConnection m.isIsometry m.isBundleMap
  isClopenOnStrata := h.isClopenOnStrata
  mem_iff := h.mem_iff
  hasIndexStep := h.hasIndexStep
  isSharp := (isSharp X.atlas).openPart O
  not_isClopenOnStrata x hx := by
    have : T2Space (Bifold X.atlas) := inferInstanceAs (T2Space (ℝ × M))
    exact h.not_isClopenOnStrata x.1 x.2 hx.of_openPart
  hasSignChart x := (hasSignChart X.atlas x.1).openPart
  isClosed := h.isMarkedRegion.isClosed
  mem _ hx := h.isMarkedRegion.mem_of_time_pos hδ m hx
  notMem := h.notMem
  exists_time_pos V hV hV' := by
    have : PreconnectedSpace (Bifold X.atlas) := inferInstanceAs (PreconnectedSpace (ℝ × M))
    obtain ⟨y⟩ := ‹ConnectedSpace M›.toNonempty
    exact h.isMarkedRegion.exists_time_pos hδ m (x := ((2 : ℝ), y))
      (h.isMarkedRegion.mem_of_lt (.inr one_lt_two)) (FurtherProofs.Orbifold.isClopenOnStrata hV)
        (hV.eq_univ hV' ▸ mem_univ _)
  exists_time_pos_strata V hV := fun ⟨x, hx, hxC⟩ =>
    h.isMarkedRegion.exists_time_pos hδ m hxC hV hx
  isSymmetryGroup := X.isSymmetryGroup_endGroup haf hbf hT hT'

end InstantonWeb.CylinderCobordism
