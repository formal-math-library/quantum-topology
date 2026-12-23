/-
Weighted paths of smooth sections of a metric bundle over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Readings

/-!
# Weighted paths of sections over orbifolds

A weighted path of sections of a metric bundle over a closed orbifold can be tested in coordinates
of the manifold over the orbifold, and has a derivative at each point.

## Main results

* `FurtherProofs.Orbifold.IsReadingPath.isWeightedOn`: the components of a weighted path.
* `FurtherProofs.Orbifold.isReadingPath_of_forall`: paths given in coordinates.
* `FurtherProofs.Orbifold.hasDerivAt_apply`: the derivative at a point.
-/

open scoped Manifold ContDiff
open Set Module UniformSpace
open FurtherProofs.InstantonKnot
  (IsWeightedOn exists_derivative hasSmoothCore_of_isDirac weightedPaths)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [CompactSpace X] {n : ℕ}
  {T : MetricFrame I X n}

variable (T) in
/-- Each point lies under one of the windows of the readings. -/
theorem MetricFrame.exists_mem_window (x : X) :
    ∃ c : T.chartIndex, ∃ v ∈ T.window c, proj v = x := by
  obtain ⟨c, hc, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((T.sum_weight x).trans_ne one_ne_zero)
  obtain ⟨v, hv, rfl⟩ := T.tsupport_weight_subset c (subset_tsupport _ h)
  exact ⟨⟨c, hc⟩, v, hv, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : ℝ → ℝ}
  {p : ℝ → SmoothSection F} {E' G : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The components of a weighted path** over a window. -/
theorem IsReadingPath.isWeightedOn (hp : IsReadingPath F.readings w p) (hw : ∀ t, 0 ≤ w t)
    (c : T.chartIndex) {U : Set E'} (hU : IsOpen U) {φ : E' → Cover I X}
    (hφ : ContMDiffOn 𝓘(ℝ, E') I ∞ φ U) (hφc : MapsTo φ U (T.window c)) {L : E' → V →L[ℝ] G}
    (hL : ContDiffOn ℝ ∞ L U) : IsWeightedOn w U fun z => L z.2
      (F.cover.read (T.cover.index (lift (c : X))) (p z.1 ∘ proj) (φ z.2)) := by
  refine ((hp c).transfer (F.readings.isOpen_domain c) hw hU (ψ := fun z => chart I (c : X) (φ z))
    (((contMDiffOn_extChartAt (n := ∞)).comp hφ fun z hz => ?_).contDiffOn) (fun z hz => ?_)
      hL).congr hU fun t z hz => ?_
  · simpa using T.window_subset_source c (hφc hz)
  · exact (T.image_window c).subset (mem_image_of_mem _ (hφc hz))
  · have e := (chart I (c : X)).left_inv (T.window_subset_source c (hφc hz))
    exact congrArg (fun v => L z (F.cover.read (T.cover.index (lift (c : X))) (p t ∘ proj) v))
      e.symm

/-- **Paths given in coordinates.**  A path of sections is weighted if near each point of each
window it is a smooth linear image of a weighted function. -/
theorem isReadingPath_of_forall (hw : ∀ t, 0 ≤ w t)
    (h : ∀ c : T.chartIndex, ∀ v ∈ T.window c, ∃ (W : Set (Cover I X)) (ψ : Cover I X → E')
      (U : Set E') (f : ℝ × E' → G) (L : Cover I X → G →L[ℝ] V), IsOpen W ∧ v ∈ W ∧ IsOpen U ∧
        ContMDiffOn I 𝓘(ℝ, E') ∞ ψ W ∧ MapsTo ψ W U ∧ IsWeightedOn w U f ∧
          ContMDiffOn I 𝓘(ℝ, G →L[ℝ] V) ∞ L W ∧ ∀ t, ∀ z ∈ W,
            F.cover.read (T.cover.index (lift (c : X))) (p t ∘ proj) z = L z (f (t, ψ z))) :
    IsReadingPath F.readings w p := fun c => by
  refine .of_forall_exists hw fun y hy => ?_
  obtain ⟨W, ψ, U, f, L, hW, hvW, hU, hψ, hm, hf, hL, e⟩ := h c _ hy.2
  have hc : ContMDiffOn 𝓘(ℝ, E) I ∞ (chart I (c : X)).symm (T.windowImage c) :=
    (contMDiffOn_extChartAt_symm _).mono inter_subset_left
  have hO := hc.continuousOn.isOpen_inter_preimage (T.isOpen_windowImage c) hW
  refine ⟨_, hO, ⟨hy, hvW⟩, (hf.transfer hU hw hO (ψ := fun y => ψ ((chart I (c : X)).symm y))
    (L := fun y => L ((chart I (c : X)).symm y)) ?_ (fun y hy => hm hy.2) ?_).congr hO
      fun t y hy => e t _ hy.2⟩
  · exact (hψ.comp (hc.mono inter_subset_left) fun y hy => hy.2).contDiffOn
  · exact (hL.comp (hc.mono inter_subset_left) fun y hy => hy.2).contDiffOn

variable {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E} {D : End ℝ (SmoothSection F)} {a b}
  (h : F.readings.IsDirac bas D a b)

/-- **The derivative at a point** of a weighted path. -/
theorem hasDerivAt_apply {r s : ℝ} (hp : p ∈ weightedPaths h.solvableOperator r s)
    {q : SmoothSection F} {t : ℝ}
    (hq : HasDerivAt (fun s => (p s : Completion (SmoothSection F))) q t) (x : X) :
    HasDerivAt (fun s => p s x) (q x) t := by
  obtain ⟨q', -, hq'⟩ := exists_derivative (hasSmoothCore_of_isDirac h) hp
  obtain rfl : q = q' t := by
    have h1 := hq' 0 t
    simp only [SpectralFlow.SolvableOperator.embed_zero] at h1
    exact Completion.coe_injective _ (hq.unique h1)
  obtain ⟨c, v, hv, rfl⟩ := T.exists_mem_window x
  obtain ⟨L, -, hL⟩ :=
    h.exists_contDiffOn_evaluation (k := 0) (m := 1 + Fintype.card ι) (by omega) c
  set φ := F.cover.turn (T.cover.index (lift (c : X))) v
  have key (u : SmoothSection F) : u (proj v) = φ.symm
      (L (chart I (c : X) v) (h.solvableOperator.embed (1 + Fintype.card ι) u)) := by
    rw [hL _ ((T.image_window c).subset (mem_image_of_mem _ hv))]
    refine (φ.symm_apply_apply (u (proj v))).symm.trans (congrArg _ ?_)
    exact congrArg (F.cover.read (T.cover.index (lift (c : X))) (u ∘ proj))
      ((chart I (c : X)).left_inv (T.window_subset_source c hv)).symm
  simp only [key]
  exact φ.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    ((L (chart I (c : X) v)).hasFDerivAt.comp_hasDerivAt t (hq' (1 + Fintype.card ι) t))

end FurtherProofs.Orbifold
