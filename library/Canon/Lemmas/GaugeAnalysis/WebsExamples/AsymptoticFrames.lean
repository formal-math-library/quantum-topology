/-
A connection on an end tends to no connection with other frames or other pieces of the marking.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel

/-!
# Changes of frames between two charts of an end

Over the round sphere with its two stereographic charts the bundle whose frames differ by a fixed
rotation from one chart to the other agrees with the trivial bundle of the cylinder within each
chart, and its zero connection is the slice of the zero connection of the cylinder at every time.
It is not the limit of that connection, as limits share the changes of frames between all charts.
With the whole sphere marked, the limit's pieces must moreover be pieces on the end: the same zero
connection lifted on the charts over all times tends to nothing lifted on the charts of the sphere.

## Main results

* `GaugeAnalysis.WebsExamples.exists_not_isAsymptotic_frames`: such an end and such a pair.
* `GaugeAnalysis.WebsExamples.exists_not_isAsymptotic_pieces`: other pieces, all else in agreement.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel InstantonWeb.CylinderModel

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- Frames turned by a fixed angle in each chart, on an atlas without local groups. -/
def turnedBundle (hA : ∀ i, ∀ s ∈ signGroup (A.axes i), s = 1) (θ : A.Index → ℝ) :
    BifoldBundle A where
  transition i j _ _ := rotation (θ j - θ i)
  isRotation _ _ _ _ _ _ _ := isRotation_rotation _
  transition_self i x _ := by simp [rotation_zero]
  transition_comp i j l x y z _ _ _ _ _ := by
    rw [← rotation_add]
    congr 1
    ring
  exists_extension i j U ψ _ := ⟨fun _ => rotation (θ j - θ i), contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action i x _ s hs h1 := absurd (hA i s hs) h1

/-- The product connection in turned frames, with nothing marked. -/
def turnedConnection (hA : ∀ i, ∀ s ∈ signGroup (A.axes i), s = 1) (θ : A.Index → ℝ) :
    MarkedConnection A (∅ : Set M) ∅ where
  bundle := turnedBundle hA θ
  form _ _ _ := 0
  isConnection := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, fun i j U ψ _ r _ _ μ => ?_⟩
    · rw [star_zero_end, neg_zero]
    · simp [turnedBundle, pderiv, smul_zero_end]
  spin :=
    { pieces := ∅
      isOpen_piece := fun _ h => h.elim
      exists_piece := fun m h => h.1.elim
      lift := fun _ _ _ _ => 1
      liftsRotation := fun _ h => h.elim
      lift_comp := fun _ h => h.elim
      continuousOn_lift := fun _ h => h.elim }
  isMarking := ⟨rfl, fun m h => h.1.2.elim⟩

/-- The product connection in unturned frames, marked everywhere by a lift on given pieces. -/
def markedProduct (hA : ∀ i, ∀ s ∈ signGroup (A.axes i), s = 1)
    (pieces : Set (A.Index × Set (Coord n)))
    (hopen : ∀ p ∈ pieces, IsOpen p.2 ∧ p.2 ⊆ A.domain p.1)
    (hcover : ∀ m, ∃ p ∈ pieces, ∃ x ∈ p.2, A.chart p.1 x = m) (hS : S = ∅) :
    MarkedConnection A (univ : Set M) ∅ where
  bundle := turnedBundle hA fun _ => 0
  form _ _ _ := 0
  isConnection := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_,
      fun i j U ψ _ r _ _ μ => ?_⟩
    · rw [star_zero_end, neg_zero]
    · simp [turnedBundle, pderiv, smul_zero_end]
  spin :=
    { pieces := pieces
      isOpen_piece := fun p hp => ⟨(hopen p hp).1, fun x hx =>
        ⟨⟨(hopen p hp).2 hx, fun s hs _ => hA p.1 s hs⟩, trivial, by simp [hS]⟩⟩
      exists_piece := fun m _ => hcover m
      lift := fun _ _ _ _ => 1
      liftsRotation := fun _ _ _ _ _ _ _ _ _ => by
        simpa [turnedBundle, rotation_zero] using liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => mul_one 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  isMarking := ⟨rfl, fun _ h => h.1.1.elim⟩

/-- The round cylinder over the sphere is an end before the time `0`. -/
def roundEnd :
    ProductEnd (cylinderMetric ∅ signGroup_empty_eq (by simp)) sphereMetric (Iio (0 : ℝ)) where
  index b := (b, some false)
  axes_index _ := rfl
  domain_index _ := rfl
  chart_index b t _ x _ := by
    change ((timeCons t x) 0, signedPoint (standardSigns b) (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl
  gram_index b t _ x _ := by
    change blockOne (roundGram (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl

/-- **Agreement within charts is not enough**: an end with a connection and a candidate limit
which agree in each chart and differ exponentially little, without the second being the limit. -/
theorem exists_not_isAsymptotic_frames :
    ∃ (c : MarkedConnection (cylinderAtlas ∅ signGroup_empty_eq (by simp))
        (∅ : Set (ℝ × Sphere3)) ∅)
      (α : MarkedConnection sphereCharts (∅ : Set Sphere3) ∅),
      (∀ i x y, sphereCharts.IsRegularPoint i x → sphereCharts.IsRegularPoint i y →
        sphereCharts.chart i x = sphereCharts.chart i y → ∀ t ∈ Iio (0 : ℝ),
          c.bundle.transition (roundEnd.index i) (roundEnd.index i) (timeCons t x) (timeCons t y) =
            α.bundle.transition i i x y) ∧
        α.spin.pieces = ∅ ∧
        IsExpSmall (Iic (-1))
          (fun t => roundEnd.oneFormPath c.form t - ((0 : FrameZeroForm sphereCharts), α.form)) ∧
        ¬ roundEnd.IsAsymptotic c α (Iic (-1)) := by
  refine ⟨turnedConnection (fun _ => signGroup_empty_eq) fun _ => 0,
    turnedConnection (A := sphereCharts) (fun _ _ h => mem_signGroup_empty.1 h) (fun b : Bool => if b then Real.pi else 0),
    fun i x y _ _ _ t _ => by simp [turnedConnection, turnedBundle, rotation_zero],
    rfl, ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩, fun h => ?_⟩
  · simp [turnedConnection, ProductEnd.oneFormPath, ProductEnd.slice]
  · have hc : sphereCharts.chart false (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        sphereCharts.chart true (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      refine Subtype.ext (coord_ext fun k => ?_)
      change (signedPoint (standardSigns false) _ : Four) k = (signedPoint (standardSigns true) _ : Four) k
      fin_cases k <;> simp [standardSigns, signedPoint_apply]
    have e := h.1 false true _ _ ⟨mem_univ _, isFree_empty _⟩ ⟨mem_univ _, isFree_empty _⟩ hc (-1)
      (by norm_num)
    have e' := congrArg (fun v : End3 => v (EuclideanSpace.single 1 1) 1) e
    simp [turnedConnection, turnedBundle, rotation,
      ofMatrix_apply] at e'
    linarith

/-- **The pieces of the limit are pieces on the end**: with the whole sphere marked, an end with a
connection and a candidate limit which agree in all changes of frames and lifts and differ
exponentially little, without the second being the limit. -/
theorem exists_not_isAsymptotic_pieces :
    ∃ (c : MarkedConnection (cylinderAtlas ∅ signGroup_empty_eq (by simp))
        (univ : Set (ℝ × Sphere3)) ∅)
      (α : MarkedConnection sphereCharts (univ : Set Sphere3) ∅),
      (∀ i j x y, ∀ t ∈ Iio (0 : ℝ),
          c.bundle.transition (roundEnd.index i) (roundEnd.index j) (timeCons t x) (timeCons t y) =
            α.bundle.transition i j x y) ∧
        (∀ p q x y, ∀ t ∈ Iio (0 : ℝ),
          c.spin.lift (roundEnd.index p.1, {z | z 0 ∈ Iio (0 : ℝ) ∧ spacePart z ∈ p.2})
              (roundEnd.index q.1, {z | z 0 ∈ Iio (0 : ℝ) ∧ spacePart z ∈ q.2}) (timeCons t x)
              (timeCons t y) = α.spin.lift p q x y) ∧
        IsExpSmall (Iic (-1))
          (fun t => roundEnd.oneFormPath c.form t - ((0 : FrameZeroForm sphereCharts), α.form)) ∧
        ¬ roundEnd.IsAsymptotic c α (Iic (-1)) := by
  let A₄ := cylinderAtlas ∅ signGroup_empty_eq (by simp)
  refine ⟨markedProduct (A := A₄) (fun _ => signGroup_empty_eq)
      {p | p.1.2 = none ∧ p.2 = A₄.domain p.1}
      (fun p hp => by rw [hp.2]; exact ⟨A₄.isOpen_domain _, subset_rfl⟩) (fun m => ?_) rfl,
    markedProduct (A := sphereCharts) (fun _ _ h => mem_signGroup_empty.1 h) {p | p.2 = univ}
      (fun p hp => by rw [hp]; exact ⟨isOpen_univ, subset_rfl⟩) (fun m => ?_) rfl,
    fun i j x y t _ => rfl, fun p q x y t _ => rfl,
    ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, x, -, hx⟩ := sphereCharts.exists_chart m.2
    exact ⟨((b, none), A₄.domain (b, none)), ⟨rfl, rfl⟩, joinTime m.1 x, ⟨trivial, trivial⟩, Prod.ext rfl hx⟩
  · obtain ⟨b, x, -, hx⟩ := sphereCharts.exists_chart m
    exact ⟨(b, univ), rfl, x, trivial, hx⟩
  · simp [markedProduct, ProductEnd.oneFormPath, ProductEnd.slice]
  · exact Option.some_ne_none false (h.2.1 (true, univ) rfl).1

end GaugeAnalysis.WebsExamples

end
