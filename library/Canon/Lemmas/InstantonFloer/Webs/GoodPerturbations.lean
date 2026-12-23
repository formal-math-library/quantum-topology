/-
Good perturbations are those with surjective linearised equations on Sobolev completions.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.InstantonFloer.Webs.FredholmIndex

/-!
# Good perturbations and Sobolev completions

On a closed bifold the conditions on a good perturbation of the Chern-Simons functional, which ask
for smooth solutions of the linearised equations, are those on the operators from the sections of
class `L²_1` to those of class `L²`.

## Main result

* `InstantonWeb.isGoodUpTo_iff_surjective`: good perturbations.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Supplements

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- Smooth sections over the cylinder which agree on the charts are equal. -/
theorem AgreeOnCharts.eq_of_mem {P : BifoldBundle A} {u v : ℝ → FramePair A}
    (h : AgreeOnCharts u v) (hu : u ∈ cylinderSections P) (hv : v ∈ cylinderSections P) :
    u = v := by
  funext t
  refine Prod.ext (funext₂ fun i x => ?_) (funext₂ fun i x => ?_) <;> by_cases hx : x ∈ A.domain i
  · exact (h t i x hx).1
  · rw [(hu.1 t).1.2.1 i x hx, (hv.1 t).1.2.1 i x hx]
  · exact (h t i x hx).2
  · rw [(hu.1 t).2.2.1 i x hx, (hv.1 t).2.2.1 i x hx]

/-- **A perturbation is `d`-good if the linearised equations are onto between Sobolev completions.**
On a closed bifold with convex charts let `X P` be the smooth sections with compact support over the
cylinder, for the bundle `P`, and `E P k` their completion in the norm of `L²_k`, taken over a
finite cover by compact parts `K i` of the charts.  The perturbation is `d`-good exactly if every
critical marked connection is non-degenerate and, along every trajectory `B` between two of them,
the Fredholm operator from `E P 1` to `E P 0` which extends `d/dt + D_B` is onto, unless its index
is greater than `d`. -/
theorem isGoodUpTo_iff_surjective [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] (hA : A.IsOriented) (hA' : ∀ i, Convex ℝ (A.domain i)) {g : BifoldMetric A}
    {π : Perturbation A U w} {d : ℤ} {X : BifoldBundle A → Submodule ℝ (ℝ → FramePair A)}
    (hX : ∀ P u, u ∈ X P ↔ u ∈ cylinderSections P ∧ HasCompactSupport u) {s : Finset A.Index}
    {K : A.Index → Set (Coord 3)} (hK : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ A.domain i)
    (hs : ⋃ i ∈ s, A.chart i '' K i = univ) {E : BifoldBundle A → ℕ → Type*}
    [∀ P k, NormedAddCommGroup (E P k)] [∀ P k, NormedSpace ℝ (E P k)]
    [∀ P k, CompleteSpace (E P k)] {J : ∀ P k, X P →ₗ[ℝ] E P k} (hJ : ∀ P k, DenseRange (J P k))
    (hE : ∀ P k (u : X P), ‖J P k u‖ₑ = ∑ i ∈ s, ∑ j ∈ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ j fun p : ℝ × Coord 3 => ((u.1 p.1).1 i p.2, (u.1 p.1).2 i p.2)) 2
        (volume.restrict (univ ×ˢ K i))) :
    IsGoodUpTo g π d ↔ ∀ c : MarkedConnection A U w, c.form ∈ criticalForms g π c.spin →
      IsNondegenerate g π c.spin c.form ∧ ∀ β ∈ criticalForms g π c.spin,
        ∀ B : ℝ → FrameOneForm A, IsFlowLine g π c.spin c.form β B →
          ∃ T : E c.bundle 1 →L[ℝ] E c.bundle 0, T.IsFredholm ∧
            (∀ u : X c.bundle, ∃ v : X c.bundle,
              AgreeOnCharts (linearizedOperator g π c.spin B u) v ∧ T (J _ 1 u) = J _ 0 v) ∧
            (T.toLinearMap.index ≤ d → Function.Surjective T) := by
  have hT (c : MarkedConnection A U w) {β : FrameOneForm A} {B : ℝ → FrameOneForm A}
      (h : c.form ∈ criticalForms g π c.spin) (hβ : β ∈ criticalForms g π c.spin)
      (h' : IsNondegenerate g π c.spin c.form) (hβ' : IsNondegenerate g π c.spin β)
      (hB : IsFlowLine g π c.spin c.form β B) :=
    exists_isFredholm_hasIndex_iff hA h hβ h' hβ' hB (hX c.bundle) hK hs (hJ c.bundle) (hE c.bundle)
  rw [isGoodUpTo_iff_isGoodOver hA hA']
  have hβ' (hn : ∀ c : MarkedConnection A U w, c.form ∈ criticalForms g π c.spin →
      IsNondegenerate g π c.spin c.form) (c : MarkedConnection A U w) {β : FrameOneForm A}
      (hβ : β ∈ criticalForms g π c.spin) : IsNondegenerate g π c.spin β :=
    hn ⟨c.bundle, β, hβ.1, c.spin, c.isMarking⟩ hβ
  refine ⟨fun h c hc => ⟨(h c hc).1, fun β hβ B hB => ?_⟩, fun h c hc => ⟨(h c hc).1,
    fun β hβ B hB k hk hi => ?_⟩⟩
  · obtain ⟨T, h1, h2, h3, h4⟩ :=
      hT c hc hβ (h c hc).1 (hβ' (fun c hc => (h c hc).1) c hβ) hB
    exact ⟨T, h1, h2, fun hd => h4.1 ((h c hc).2 β hβ B hB _ hd ((h3 _).2 rfl))⟩
  · obtain ⟨T, h1, h2, h3, h4⟩ :=
      hT c hc hβ (h c hc).1 (hβ' (fun c hc => (h c hc).1) c hβ) hB
    obtain ⟨T', -, h2', h4'⟩ := (h c hc).2 β hβ B hB
    obtain rfl : T' = T := by
      refine ContinuousLinearMap.coeFn_injective ((hJ c.bundle 1).equalizer T'.continuous
        T.continuous (funext fun u => ?_))
      obtain ⟨v, hv, e⟩ := h2 u
      obtain ⟨v', hv', e'⟩ := h2' u
      obtain rfl : v' = v := Subtype.ext <| AgreeOnCharts.eq_of_mem
        (fun t i x hx => ⟨(hv' t i x hx).1.symm.trans (hv t i x hx).1,
          (hv' t i x hx).2.symm.trans (hv t i x hx).2⟩)
        ((hX c.bundle _).1 v'.2).1 ((hX c.bundle _).1 v.2).1
      exact e'.trans e.symm
    exact h4.2 (h4' (((h3 k).1 hi).trans_le hk))

end InstantonWeb
