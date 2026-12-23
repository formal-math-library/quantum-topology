/-
The end at a collision of two levels of twisted curves at a generic structure.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Genericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsLateZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.RegularModel

/-!
# The end at a collision of twisted curves

At a structure regular for the twisted curves of a birth a collision of two levels is one end of
the maps with a clock: the regular model at the curve of the collision has the split and the zeros
that the end asks for.

## Main results

* `BorderedFloer.Isotopy.exists_isEndAt_of_collision`: **the end**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}

/-- An operator whose kernel has rank zero is injective. -/
private theorem injective_of_rank_ker {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {A : W →L[ℝ] L}
    (h : Module.rank ℝ A.ker = ((0 : ℕ) : Cardinal)) : Injective A :=
  LinearMap.ker_eq_bot.1 (Submodule.rank_eq_zero.1 (h.trans Nat.cast_zero))

/-- A curve with chords needs positive genus. -/
theorem genus_pos_of_chords {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : H.IsCurve J x y ρs Pm Pp E u v) (hρs : ρs ≠ []) : 0 < H.genus := by
  obtain ⟨w, hw, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  obtain ⟨t, -, -, -, hp⟩ := (isSimpleCurve_of_isCurve h).exists_height_data h.nonempty_chords hw
  have hmem := (hp (t ⟨0, List.length_pos_iff.2 hρs⟩)).2 ⟨_, rfl⟩
  rw [← SymmetricProductSpace.card_points (stripForm w (1, t ⟨0, List.length_pos_iff.2 hρs⟩))]
  exact Multiset.card_pos_iff_exists_mem.2 ⟨_, hmem⟩

/-- **The end at a collision.** -/
theorem exists_isEndAt_of_collision (hH : H.IsBirth) (he : Topology.IsEmbedding e)
    {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hVc : closure V ⊆ H.endChart.source) {K : H.structuresSplitOver V}
    (hK₀ : H.IsRegularStructure p K 0 {0}) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (hone : H.embeddedIndex x y n ρs = 1) {l : ℕ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hend : (l, w) ∈ H.collisionEnds (K.1 : H.StructureFamily) x y n ρs) :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H (K.1 : H.StructureFamily) x y n ρs))
      (w.prodMk Orbits.clock) N L := by
  have ⟨hl, hcard, hzero', hw⟩ := hend
  have hV : V ∈ 𝓝 H.puncture := hVo.mem_nhds hpV
  obtain ⟨Va, hVa⟩ := exists_isAngularField hH
  obtain ⟨s⟩ := nonempty_flatSystem (H := H.1)
  have ⟨hwn, X, _, _, Pm, Pp, E, u, v, hc, hwT⟩ := hw
  have := hc.source.1
  have := hc.source.2
  have hg : 0 < H.genus := genus_pos_of_chords hc (by simp)
  refine (exists_regularModel K hV hVc s hVa hg hc ⟨w, hwT, hwn⟩ hwT (d := 0)
    (by exact_mod_cast hzero') (.inl ⟨rfl, rfl⟩) hp hp'
    (hK₀.movesByTranslation hg x y n _ (by exact_mod_cast hzero') w hw)).elim fun _ h =>
      (h.2 1 one_pos).elim fun ι h => h.elim fun iι h =>
      h.elim fun M h => h.elim fun t' h => h.elim fun δ h => h.elim fun ξ h =>
        h.elim fun hK h => ?_
  replace h := h.2.2
  have ht' := h.1
  have hcen := h.2.1
  have hsep := h.2.2.1
  have hE := h.2.2.2.1
  have hord := h.2.2.2.2.1
  have hδ := h.2.2.2.2.2.2.2.1
  have hu := h.2.2.2.2.2.2.2.2.1
  have hread := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeq := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzero := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hker := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclose := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hξ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  refine M.exists_isEndAt_collision he hc hV K.2 rfl hm hρs hone hl rfl hwT ⟨w, hwT, hwn⟩ hend ht'
    hcen hsep hE hp hp' hδ hδ2 hread hu hK hKeq hdom hzero ⟨injective_of_rank_ker hker, hsurj⟩
    (fun w => ?_) fun _ S _ _ _ hS wn hwn' hlim => ?_
  · obtain ⟨Θ, hΘ⟩ := hK₀.exists_chart x y n ρs 1 (.inr rfl) (by exact_mod_cast hone) w
    exact ⟨Θ.trans (EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΘ⟩
  obtain ⟨η₀, hη₀, hclose⟩ := hclose
  have : FiniteDimensional ℝ ((M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _)).ker := hF.finite_ker
  exact East.LevelSplit.exists_lateZeros S hH hc hVo hpV K.2 rfl hm rfl hcard hS ⟨w, hwT, hwn⟩
    (by norm_num [hone, hzero']) hwT hord ht' hcen hsep hE (half_pos hδ.pos) hη₀ hclose hp hp' _ hξ
    (by simpa [CurveModel.structureDomain, sectionIncl_apply] using hdom) _
    (fun θ => (M.coe_structureDeriv (hv := (isSimpleCurve_of_isCurve hc).isStripMap)
      (hL := M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (hL' := SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) (hp' := hp')
      (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) hp K hdom (0, θ)).trans
        (by simp [sectionIncl_apply]))
    hF.isClosed_range hwn' hlim

end BorderedFloer.Isotopy
