/-
The circles of a triple as one arrangement with the jumps of a periodic domain.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CirclePosition
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# The arrangement of a triple

The circles of three families in general position form one arrangement, and a periodic domain
is constant near every point off them with its three lists of coefficients as jumps.

## Main results

* `FloerTheory.NegativeDefinite.isArrangement_triple`: the arrangement.
* `FloerTheory.NegativeDefinite.hasJump_triple`: the jumps.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- **The circles of a triple form an arrangement.** -/
theorem isArrangement_triple (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) :
    IsArrangement (Sum.elim (Sum.elim a b) c) := by
  have hfin : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' →
      Crosses g g' → ∀ i j, (range (g i) ∩ range (g' j)).Finite := fun {g g'} hg hg' hgg' i j =>
    (finite_curves_inter hg hg' hgg').subset (inter_subset_inter
      (subset_iUnion (fun j => range (g j)) i) (subset_iUnion (fun j => range (g' j)) j))
  have hsame : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → ∀ i j, i ≠ j →
      (range (g i) ∩ range (g j)).Finite := fun hg i j hne =>
    finite_empty.subset (hg.disjoint hne).inter_eq.subset
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((k | k) | k)
    exacts [ha.injective k, hb.injective k, hc.injective k]
  · rintro ((k | k) | k)
    exacts [ha.contMDiff k, hb.contMDiff k, hc.contMDiff k]
  · rintro ((k | k) | k)
    exacts [ha.velocity_ne_zero k, hb.velocity_ne_zero k, hc.velocity_ne_zero k]
  · rintro ((i | i) | i) ((j | j) | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [hsame ha i j fun h => hij (by rw [h]), hfin ha hb hab i j, hfin ha hc hac i j,
      inter_comm (range (a j)) _ ▸ hfin ha hb hab j i, hsame hb i j fun h => hij (by rw [h]),
      hfin hb hc hbc i j, inter_comm (range (a j)) _ ▸ hfin ha hc hac j i,
      inter_comm (range (b j)) _ ▸ hfin hb hc hbc j i, hsame hc i j fun h => hij (by rw [h])]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point is off the circles of a triple as off the curves of the arrangement. -/
theorem notMem_iUnion_triple_iff {p : S} :
    p ∉ (⋃ i, range (Sum.elim (Sum.elim a b) c i)) ↔ p ∈ offTriple a b c := by
  simp [offTriple, Manifold3.circleSet, and_assoc]

variable {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ}

/-- **A periodic domain is locally constant off the circles.** -/
theorem eventually_eq_triple (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {p : S}
    (hp : p ∉ ⋃ i, range (Sum.elim (Sum.elim a b) c i)) : ∀ᶠ w in 𝓝 p, P w = P p := by
  have hopen : IsOpen (offTriple a b c) :=
    ((((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).union
        (isClosed_iUnion_of_finite hc.isClosed_range)).isOpen_compl :)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hp' := notMem_iUnion_triple_iff.1 hp
  filter_upwards [(hopen.connectedComponentIn (x := p)).mem_nhds
    (mem_connectedComponentIn hp')] with w hw
  exact hP.1 p hp' w hw

omit [RiemannSurface S] in
/-- **The jumps of a periodic domain along the arrangement.** -/
theorem hasJump_triple (hP : HasPeriodicBoundary a b c z P ja jb jc) (k : (Fin d ⊕ Fin d) ⊕ Fin d)
    (θ : ℝ) (hk : ∀ k', k' ≠ k → Sum.elim (Sum.elim a b) c k (Circle.exp θ) ∉
      range (Sum.elim (Sum.elim a b) c k')) :
    HasJump P (Sum.elim (Sum.elim a b) c k) θ (Sum.elim (Sum.elim ja jb) jc k) := by
  rcases k with (k | k) | k
  · refine Translates.hasJump_of_hasCircleJump (hP.2.2.1 k) ?_
    rintro ((h' | h') | h')
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inr j)) (by simp)
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inr j) (by simp)
    · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
      exact hk (Sum.inl (Sum.inl j)) (by simpa using hj) h''
  · refine Translates.hasJump_of_hasCircleJump (hP.2.2.2.1 k) ?_
    rintro ((h' | h') | h')
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inl j)) (by simp)
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inr j) (by simp)
    · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
      exact hk (Sum.inl (Sum.inr j)) (by simpa using hj) h''
  · refine Translates.hasJump_of_hasCircleJump (hP.2.2.2.2 k) ?_
    rintro ((h' | h') | h')
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inl j)) (by simp)
    · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inr j)) (by simp)
    · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
      exact hk (Sum.inr j) (by simpa using hj) h''

end FloerTheory.NegativeDefinite

end
