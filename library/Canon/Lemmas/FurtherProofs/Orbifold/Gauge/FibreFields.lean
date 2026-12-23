/-
Fields of linear maps between the fibres of two bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Fields of linear maps over orbifolds

Let linear maps from the fibres of one bundle over an orbifold to those of another one be given.
They are smooth in all gauges of the manifold over the orbifold, if this holds near the chosen point
over each point, at the regular points and at the chosen one.  So smooth fields are carried to
smooth fields by linear maps between the fibres.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.contMDiffOn_field`: fields which are smooth in all gauges.
* `FurtherProofs.Orbifold.MetricBundle.IsFibreLift.comp`: linear maps between the fibres and
  parallel maps.
* `FurtherProofs.Orbifold.MetricBundle.IsFibreLift.exists_field`: fields which are carried over.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {Y : X → V →L[ℝ] W} {y : Cover I X} {k l : T.cover.Index}

/-- The field `Y` in the gauge `k`. -/
private def readField (F : MetricBundle T V) (F' : MetricBundle T W) (Y : X → V →L[ℝ] W)
    (k : T.cover.Index) (y : Cover I X) : V →L[ℝ] W :=
  (F'.cover.turn k y : W →L[ℝ] W) ∘L Y (proj y) ∘L ((F.cover.turn k y).symm : V →L[ℝ] V)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem readField_carry {m : Move I X} (h : IsMatched m y) (hk : y ∈ T.cover.source k) :
    readField F F' Y (T.carry m k) (move m y) = readField F F' Y k y := by
  simp only [readField, F.turn_carry h hk, F'.turn_carry h hk, proj_move m h.1]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem readField_change (k l : T.cover.Index) : readField F F' Y k = fun y =>
    F'.cover.change k l y ∘L readField F F' Y l y ∘L F.cover.change l k y := by
  funext y
  ext v
  simp [readField, InstantonKnot.MetricBundle.change_apply]

/-- A change of the gauge. -/
private theorem continuousWithinAt_readField {s : Set (Cover I X)} (hk : y ∈ T.cover.source k)
    (hl : y ∈ T.cover.source l) (h : ContinuousWithinAt (readField F F' Y l) s y) :
    ContinuousWithinAt (readField F F' Y k) s y := by
  rw [readField_change k l]
  exact (F'.cover.contMDiffAt_change hk hl).continuousAt.continuousWithinAt.clm_comp
    (h.clm_comp (F.cover.contMDiffAt_change hl hk).continuousAt.continuousWithinAt)

/-- Near the chosen point over `x` the field `Y` is given by a smooth one on the manifold. -/
private def IsFieldAt (F : MetricBundle T V) (F' : MetricBundle T W) (Y : X → V →L[ℝ] W)
    (θ : Cover I X → V →L[ℝ] W) (x : X) : Prop :=
  ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ θ (lift x) ∧ ∀ᶠ y in 𝓝[insert (lift x) regular] lift x, ∀ v,
    F'.cover.turn (T.cover.index (lift x)) y (Y (proj y) v) =
      θ y (F.cover.turn (T.cover.index (lift x)) y v)

variable {θ : Cover I X → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The field in a gauge near another point of the fibre. -/
private theorem IsFieldAt.eventually (h : IsFieldAt F F' Y θ (proj y)) :
    ∀ᶠ z in 𝓝[insert (lift (proj y)) regular] lift (proj y), readField F F' Y
      (T.carry (base y) (T.cover.index (lift (proj y)))) (move (base y) z) = θ z := by
  have hk := T.cover.mem_source_index (lift (I := I) (proj y))
  filter_upwards [h.2, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((move (base y)).open_source.inter (T.cover.isOpen_source _)).mem_nhds
      ⟨lift_mem_source y, hk⟩)] with z hz hz' hzs
  rw [readField_carry (hz'.elim (fun e => e ▸ isMatched_base y) fun hr => ⟨hzs.1, .inl hr⟩) hzs.2]
  ext v
  refine (hz _).trans (congrArg (θ z) ?_)
  simp

/-- The field is continuous along the regular points. -/
private theorem continuousWithinAt_field (hY : ∀ x, ∃ θ, IsFieldAt F F' Y θ x)
    (hk : y ∈ T.cover.source k) : ContinuousWithinAt (readField F F' Y k) regular y := by
  obtain ⟨θ, h⟩ := hY (proj y)
  have hl := T.mem_source_carry (lift_mem_source y) (T.cover.mem_source_index (lift (proj y)))
  rw [move_base] at hl
  refine continuousWithinAt_readField hk hl ?_
  have h1 := h.eventually
  have h2 := h1.self_of_nhdsWithin (mem_insert _ _)
  have h3 := map_move_nhdsWithin (lift_mem_source y)
  rw [move_base] at h2 h3
  rw [ContinuousWithinAt, h2, ← h3, tendsto_map'_iff]
  exact h.1.continuousAt.continuousWithinAt.tendsto.congr'
    (EventuallyEq.symm (h1.filter_mono (nhdsWithin_mono _ (subset_insert _ _))))

/-- **A field of linear maps is smooth** in all gauges, if near the chosen point over each point it
is given by a smooth field on the manifold, at the regular points and at the chosen one. -/
theorem contMDiffOn_field [I.Boundaryless] (hY : ∀ x, ∃ θ : Cover I X → V →L[ℝ] W,
      ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ θ (lift x) ∧
        ∀ᶠ y in 𝓝[insert (lift x) regular] lift x, ∀ v,
          F'.cover.turn (T.cover.index (lift x)) y (Y (proj y) v) =
            θ y (F.cover.turn (T.cover.index (lift x)) y v)) (k : T.cover.Index) (p : V) :
    ContMDiffOn I 𝓘(ℝ, W) ∞ (fun y => F'.cover.turn k y (Y (proj y) ((F.cover.turn k y).symm p)))
      (T.cover.source k) := by
  intro y hk
  obtain ⟨θ, h⟩ : ∃ θ, IsFieldAt F F' Y θ (proj y) := hY (proj y)
  set m := base y
  set l := T.carry m (T.cover.index (lift (proj y)))
  have hs : lift (proj y) ∈ (move m).source := lift_mem_source y
  have hl := T.mem_source_carry hs (T.cover.mem_source_index (lift (proj y)))
  have ht := (move m).map_source hs
  have hy := (move m).left_inv hs
  have h3 := map_move_nhdsWithin hs
  rw [show move m (lift (proj y)) = y from move_base y] at hl ht hy h3
  have h1 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ (θ ∘ (move m).symm) y :=
    ContMDiffAt.comp_of_eq h.1 ((contMDiffOn_move_symm m).contMDiffAt
      ((move m).open_target.mem_nhds ht)) hy
  have h2 : readField F F' Y l =ᶠ[𝓝 y] θ ∘ (move m).symm := by
    refine eventuallyEq_of_regular ?_ ?_ ?_
    · filter_upwards [(T.cover.isOpen_source l).mem_nhds hl] with z hz
        using continuousWithinAt_field hY hz
    · exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (h1.of_le zero_le)).mono
        fun z hz => hz.continuousAt.continuousWithinAt
    · rw [← h3]
      refine eventually_map.2 ?_
      filter_upwards [h.eventually.filter_mono (nhdsWithin_mono _ (subset_insert _ _)),
        mem_nhdsWithin_of_mem_nhds ((move m).open_source.mem_nhds hs)] with z hz hz'
      rw [Function.comp_apply, (move m).left_inv hz']
      exact hz
  have h4 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ (readField F F' Y k) y := by
    rw [readField_change k l]
    exact (F'.cover.contMDiffAt_change hk hl).clm_comp
      ((h1.congr_of_eventuallyEq h2).clm_comp (F.cover.contMDiffAt_change hl hk))
  exact (h4.clm_apply (contMDiffAt_const (c := p))).contMDiffWithinAt

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

section

variable {G : MetricBundle T' V} {G' : MetricBundle T' W} {P : X → V →L[ℝ] V} {Q : X' → W →L[ℝ] W}
  {p : Cover I X → V →L[ℝ] V} {q : Cover I' X' → W →L[ℝ] W}

omit [FiniteDimensional ℝ W] in
/-- **Smooth fields are carried over** by linear maps between the fibres. -/
theorem IsFibreLift.exists_field (hP : F.IsFibreLift G j.symm P (j x) e.symm p)
    (hQ : G'.IsFibreLift F' j Q x e q) (hY : ∀ k v, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun y => F'.cover.turn k y (Y (proj y) ((F.cover.turn k y).symm v))) (T.cover.source k)) :
    ∃ θ : Cover I' X' → V →L[ℝ] W, ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] W) ∞ θ (lift x) ∧
      ∀ᶠ y in 𝓝[insert (lift x) regular] lift x, ∀ v,
        G'.cover.turn (T'.cover.index (lift x)) y (Q (proj y) (Y (j (proj y)) (P (j (proj y)) v))) =
          θ y (G.cover.turn (T'.cover.index (lift x)) y v) := by
  obtain ⟨L, hL, hL'⟩ := hP.exists_read
  obtain ⟨L₁, hL₁, hL₁'⟩ := hQ.exists_read
  set k := T.cover.index (lift (j x))
  have hk : lift (j x) ∈ T.cover.source k := T.cover.mem_source_index _
  have hx := hQ.lift_mem_source
  have he : ContMDiffAt I' I ∞ e (lift x) := hQ.contMDiffAt hx
  have hY' : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ (readField F F' Y k) (lift (j x)) :=
    InstantonKnot.contMDiffAt_clm_of_apply fun v =>
      (hY k v).contMDiffAt ((T.cover.isOpen_source k).mem_nhds hk)
  refine ⟨fun y => L₁ y ∘L readField F F' Y k (e y) ∘L L (e y),
    hL₁.clm_comp ((hY'.comp_of_eq he hQ.apply_lift).clm_comp (hL.comp_of_eq he hQ.apply_lift)), ?_⟩
  rw [j.left_inv hQ.mem_source] at hL'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds hL₁', mem_nhdsWithin_of_mem_nhds (hQ.tendsto_lift.eventually hL')]
    with y hy hye h1 h2 v
  have h3 : e y ∈ insert (lift (j x)) regular :=
    hy.imp (fun h => by rw [h, hQ.apply_lift]) (hQ.mem_regular_iff hye).2
  rw [← hQ.apply_eq hye hy, ← hQ.proj_apply hye, ← hP.apply_eq (e.map_source hye) h3, h1]
  have h4 := h2 v
  rw [e.left_inv hye] at h4
  refine congrArg (L₁ y) ?_
  show _ = readField F F' Y k (e y) (L (e y) (G.cover.turn _ y v))
  rw [← h4]
  simp [readField]

end

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Linear maps between the fibres and parallel maps. -/
theorem IsFibreLift.comp {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] {W₀ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] {F₀ : MetricBundle T V₀}
    {G : MetricBundle T' W} {G₀ : MetricBundle T' W₀} {P : X' → V →L[ℝ] W}
    {p : Cover I' X' → V →L[ℝ] W} (h : G.IsFibreLift F j P x e p) {R : W →L[ℝ] W₀}
    {S : V₀ →L[ℝ] V} (hR : IsParallel G G₀ R) (hS : IsParallel F₀ F S) :
    G₀.IsFibreLift F₀ j (fun x => R ∘L P x ∘L S) x e fun y => R ∘L p y ∘L S where
  toIsLift := h.toIsLift
  exists_read := by
    obtain ⟨L, hL, hL'⟩ := h.exists_read
    refine ⟨fun y => R ∘L L y ∘L S, contMDiffAt_const.clm_comp (hL.clm_comp contMDiffAt_const), ?_⟩
    filter_upwards [hL', (T'.cover.isOpen_source _).mem_nhds (T'.cover.mem_source_index (lift x)),
      h.tendsto_lift.eventually ((T.cover.isOpen_source _).mem_nhds
        (T.cover.mem_source_index (lift (j x))))] with y hy h1 h2 v
    refine (hR.turn h1 _).trans (congrArg R ((hy _).trans (congrArg (L y) (hS.turn h2 v))))
  apply_eq hy hy' := by rw [h.apply_eq hy hy']

end FurtherProofs.Orbifold.MetricBundle
