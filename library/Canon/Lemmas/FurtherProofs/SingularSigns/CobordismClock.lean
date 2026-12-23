/-
The time on a cobordism of singular instanton homology is a clock.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelTime
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismTime

/-!
# The clock of a cobordism

The time on the ends of a cobordism of singular instanton homology is a smooth function on the
orbifold, since it is parallel on the ends and is cut off where they begin.

## Main results

* `FarTopology.Excision.CobordismData.isSmoothFunction_time`: the time is smooth.
* `FarTopology.Excision.CobordismData.isClock_time`: the time is a clock.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb SingularInstanton
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A function on a bifold is smooth at a point if it is so in a chart. -/
theorem isSmoothFunctionAt_of_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Bifold A → V} {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hf : ContDiffAt ℝ ∞ (fun y => f (A.chart i y)) x) :
    IsSmoothFunctionAt 𝓘(ℝ, Coord n) f (A.chart i x) := by
  obtain ⟨U, ψ, hU, hxU, -, hψ, -, hs, hp⟩ := A.exists_lift _ i _ (chosen i x).coord_mem x hx
    (chart_chosen i x)
  have h1 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, V) ∞
      ((fun y => f (A.chart i y)) ∘ ψ ∘ Over.coord) (chosen i x) :=
    ContMDiffAt.comp_of_eq hf.contMDiffAt ((hs.contDiffAt (hU.mem_nhds hxU)).contMDiffAt.comp _
      Over.contMDiff_coord.contMDiffAt) hψ
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Over.contMDiff_coord.continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds hxU), (Over.isOpen_index_eq (chosen i x).index).mem_nhds rfl] with y hy hi
  have h2 := hp _ hy
  rw [← show y.index = _ from hi, chart_coord] at h2
  exact congrArg f h2.symm

end FurtherProofs.Orbifold.Official

namespace FarTopology.Excision.CobordismData

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄}

/-- The time on a cobordism is smooth in the charts. -/
theorem contDiffOn_time (i : E.atlas.Index) :
    ContDiffOn ℝ ∞ (fun z => time left right (E.atlas.chart i z)) (E.atlas.domain i) := by
  refine (E.leftEnd.contDiffOn_of_time (f := endTime left (Iio (-1)))
    (η := fun t => t * Real.smoothTransition (-t - 1)) ?_ (fun t ht => ?_) (fun t ht y => ?_)
    (fun m => endTime_of_notMem) (fun t ht => ?_) (fun t ht => ?_) i).add
    (E.rightEnd.contDiffOn_of_time (f := endTime right (Ioi 1))
      (η := fun t => t * Real.smoothTransition (t - 1)) ?_ (fun t ht => ?_) (fun t ht y => ?_)
      (fun m => endTime_of_notMem) (fun t ht => ?_) (fun t ht => ?_) i)
  · exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [notMem_Iio.1 ht]), mul_zero]
  · rw [endTime_collar E.leftEnd.injOn ht, abs_of_neg (by linarith [mem_Iio.1 ht])]
  · have ht : t < -1 := ht
    refine ⟨(t - 1) / 2, mem_Iio.2 (by linarith), ?_⟩
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · have ht : t < -1 := ht
    have h : {s ∈ Iio (-1) | |t| ≤ |s|} = Iic t := by
      ext s
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : s < -1 := h.1
        have h2 := h.2
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h2
        exact mem_Iic.2 (by linarith)
      · have h1 : s ≤ t := h
        refine ⟨mem_Iio.2 (by linarith), ?_⟩
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
    rw [h]
    exact E.isEndPair.2.2.1 t ht
  · exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [notMem_Ioi.1 ht]), mul_zero]
  · rw [endTime_collar E.rightEnd.injOn ht, abs_of_pos (by linarith [mem_Ioi.1 ht])]
  · have ht : 1 < t := ht
    refine ⟨(t + 1) / 2, mem_Ioi.2 (by linarith), ?_⟩
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · have ht : 1 < t := ht
    have h : {s ∈ Ioi 1 | |t| ≤ |s|} = Ici t := by
      ext s
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : 1 < s := h.1
        have h2 := h.2
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h2
        exact mem_Ici.2 h2
      · have h1 : t ≤ s := h
        refine ⟨mem_Ioi.2 (by linarith), ?_⟩
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        exact h1
    rw [h]
    exact E.isEndPair.2.2.2 t ht

/-- **The time is smooth** over the bifold. -/
theorem isSmoothFunction_time [LindelofSpace W] :
    IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right) := by
  refine isSmoothFunction_iff.2 fun p => ?_
  obtain ⟨i, x, hx, rfl⟩ := E.atlas.exists_chart p
  exact isSmoothFunctionAt_of_chart hx
    ((E.contDiffOn_time i).contDiffAt ((E.atlas.isOpen_domain i).mem_nhds hx))

variable [Nonempty X.Y] [Nonempty X'.Y] {α : MarkedConnection a.atlas univ X.curve}
  {β : MarkedConnection b.atlas univ X'.curve} {c : MarkedConnection E.atlas univ w₄}
  {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {S : ∀ e, SliceTerm (E.slices α β e).quaternions} {δ : ℝ} [LindelofSpace W]
  (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ)

/-- **The time is a clock** over the orbifold with its ends. -/
theorem isClock_time (hδ : 1 ≤ δ) :
    m.ends.IsClock (time left right) fun e =>
      Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + δ) where
  contMDiff := isSmoothFunction_time
  apply_map k p hp := by
    refine (congrArg (time left right) (m.map_eq k p hp)).trans ?_
    have h1 := BifoldEnds.sign_mul_time (E.bifoldEnds hα hβ) δ k p.1
    have h2 : ∀ t : ℝ, 2 ≤ |t| → t * Real.smoothTransition (|t| - 1) = t := fun t ht => by
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    obtain k | k := k
    · have h3 : -1 * p.1 > 0 := hp
      set t := (E.bifoldEnds hα hβ).time δ (.inl k) p.1
      have h4 : -1 * t = -1 * p.1 + (1 + δ) := h1
      have h5 : t ∈ Iio (-1) := show t < -1 by linarith
      refine (congrArg₂ (· + ·) (endTime_collar E.leftEnd.injOn h5 p.2)
        (endTime_of_notMem (disjoint_left.1 E.isEndPair.1
          ⟨(t, p.2), ⟨h5, trivial⟩, rfl⟩))).trans ?_
      rw [h2 t (by rw [abs_of_neg] <;> linarith)]
      show t + 0 = p.1 + -1 * (1 + δ)
      linarith
    · have h3 : 1 * p.1 > 0 := hp
      set t := (E.bifoldEnds hα hβ).time δ (.inr k) p.1
      have h4 : 1 * t = 1 * p.1 + (1 + δ) := h1
      have h5 : t ∈ Ioi 1 := show 1 < t by linarith
      refine (congrArg₂ (· + ·) (endTime_of_notMem (disjoint_right.1 E.isEndPair.1
          ⟨(t, p.2), ⟨h5, trivial⟩, rfl⟩)) (endTime_collar E.rightEnd.injOn h5 p.2)).trans ?_
      rw [h2 t (by rw [abs_of_pos] <;> linarith)]
      show 0 + t = p.1 + 1 * (1 + δ)
      linarith

end FarTopology.Excision.CobordismData
