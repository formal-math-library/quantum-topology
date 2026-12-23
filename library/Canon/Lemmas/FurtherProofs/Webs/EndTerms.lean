/-
The perturbations of a cobordism of foams on its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds
import Canon.Lemmas.FurtherProofs.Webs.Collars

/-!
# The perturbations on the ends of a cobordism of foams

* `InstantonWeb.CylinderCobordism.exists_cutoff_eq_zero`: the time when they begin.
* `InstantonWeb.CylinderCobordism.exists_isTermOf`: those of the slices are regular terms over the
  orbifolds.
-/

open scoped Manifold ContDiff
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

namespace InstantonWeb.CylinderCobordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'} {π' : Perturbation A' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}

/-- **The perturbations of a cobordism** begin some time after its compact part. -/
theorem exists_cutoff_eq_zero (X : CylinderCobordism g π g' π' S₄ U₄ w₄) :
    ∃ δ > 0, ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0 := by
  obtain ⟨δ, hδ, h⟩ := X.leftEnd.collar
  obtain ⟨δ', hδ', h'⟩ := X.rightEnd.collar
  exact ⟨min δ δ', lt_min hδ hδ', fun s hs => and_assoc.1 ⟨(h s).1 (hs.trans (min_le_left _ _)),
    (h' s).1 (hs.trans (min_le_right _ _))⟩⟩

end

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}

local instance : BorelSpace M := ⟨rfl⟩

/-- **The perturbations of the slices** at the ends as terms over the orbifolds, and half of the
time when those of the cobordism begin. -/
theorem exists_isTermOf
    (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
    (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w') :
    ∃ (T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions)
      (T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions),
      IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T ∧
      IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T' ∧
      (∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo) ∧
      ∃ δ > 0, ∀ s ≤ δ + δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
        X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨T, hT, hN, -⟩ := exists_isRegularModTwo a ha (isSlight_compl_regular a.atlas) α
  obtain ⟨T', hT', hN', -⟩ := exists_isRegularModTwo b hb (isSlight_compl_regular b.atlas) β
  obtain ⟨δ, hδ, h⟩ := X.exists_cutoff_eq_zero
  exact ⟨T, T', hT, hT', Sum.rec (fun _ => hN) fun _ => hN', δ / 2, half_pos hδ,
    by rwa [add_halves]⟩

end InstantonWeb.CylinderCobordism
