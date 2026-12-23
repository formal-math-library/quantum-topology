/-
The marked region and the ends of a cobordism of foams.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# The marked region of a cobordism

Bubbles change the bundle over a cobordism of foams, but not over a closed set which contains the
ends and the marked region, if the strata of its points have ends.

## Main definition

* `InstantonWeb.CylinderCobordism.IsMarkedRegion X C`: such a set.

## Main result

* `InstantonWeb.CylinderCobordism.IsMarkedRegion.hasOuterExtension`: gauge transformations extend
  from small holes at its points.
-/

open scoped Manifold ContDiff Quaternion
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}

/-- The closed set `C` contains the ends and the marked region, which can be moved to any time.  All
components of strata with points in `C` have ends. -/
structure IsMarkedRegion [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
    (C : Set (Bifold X.atlas)) : Prop where
  isClosed : IsClosed C
  mem_of_lt {p : ℝ × M} : p.1 < 0 ∨ 1 < p.1 → p ∈ (C : Set (ℝ × M))
  subset : U₄ ⊆ (C : Set (ℝ × M))
  exists_motion (t : ℝ) : ∃ h : ℝ × (ℝ × M) → ℝ × M,
    ContinuousOn h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) ∧
      MapsTo h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) (U₄ \ (S₄ ∪ w₄)) ∧
        ∀ p ∈ U₄ \ (S₄ ∪ w₄), h (0, p) = p ∧ (h (1, p)).1 = t
  exists_lt {p : Bifold X.atlas} {V : Set (Bifold X.atlas)} (t : ℝ) : p ∈ C →
    IsClopenOnStrata 𝓘(ℝ, Coord 4) V → p ∈ V → ∃ q ∈ V, t < |(q : ℝ × M).1|

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {C : Set (Bifold X.atlas)} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {hb : ∀ i, Convex ℝ (b.atlas.domain i)} {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}

/-- The ends of the orbifold lie in the marked region. -/
theorem IsMarkedRegion.mem_of_time_pos (h : X.IsMarkedRegion C) (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {x : Bifold X.atlas} (hx : 0 < m.ends.time x) : x ∈ C := by
  obtain ⟨e, p, hp, hpx⟩ := m.ends.isEndSystem.exists_map_eq hx
  have h1 := ((m.ends.endAt e).mem_source_map p).1 hp
  have h2 := (X.bifoldEnds ha hb hα hβ).sign_mul_time δ e p.1
  rw [hpx.symm.trans (m.map_eq e p h1)]
  rcases e with i | i
  · have h3 : 0 < -1 * p.1 := h1
    have h4 : -1 * _ = -1 * p.1 + (0 + δ) := h2
    exact h.mem_of_lt (.inl (show (X.bifoldEnds ha hb hα hβ).time δ _ _ < 0 by linarith))
  · have h3 : 0 < 1 * p.1 := h1
    have h4 : 1 * _ = 1 * p.1 + (1 + δ) := h2
    exact h.mem_of_lt (.inr (show 1 < (X.bifoldEnds ha hb hα hβ).time δ _ _ by linarith))

/-- The strata of the points of the marked region have ends. -/
theorem IsMarkedRegion.exists_time_pos (h : X.IsMarkedRegion C) (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {x : Bifold X.atlas} (hx : x ∈ C) {V : Set (Bifold X.atlas)}
    (hV : IsClopenOnStrata 𝓘(ℝ, Coord 4) V) (hxV : x ∈ V) : ∃ q ∈ V, 0 < m.ends.time q := by
  obtain ⟨q, hq, hqt⟩ := h.exists_lt (1 + δ) hx hV hxV
  refine ⟨q, hq, ?_⟩
  obtain hq | hq := lt_abs.1 hqt
  · have h1 : 1 + δ < 1 * (q : ℝ × M).1 := by linarith
    exact (m.time_collar_pos_iff hδ (.inr 0) (p := q)
      ((le_add_of_nonneg_right hδ).trans_lt h1)).2 h1
  · have h1 : 0 + δ < -1 * (q : ℝ × M).1 := by linarith
    exact (m.time_collar_pos_iff hδ (.inl 0) (p := q)
      ((le_add_of_nonneg_right hδ).trans_lt h1)).2 h1

/-- **Gauge transformations extend from small holes** in the marked region. -/
theorem IsMarkedRegion.hasOuterExtension (h : X.IsMarkedRegion C) (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {x : Bifold X.atlas} (hx : x ∈ C) : m.bundle.HasOuterExtension x :=
  m.ends.isEndSystem.hasOuterExtension_of_mem (fun _ => h.exists_time_pos hδ m hx)
    fun k => (m.ends.endAt k).isIdentification

end InstantonWeb.CylinderCobordism
