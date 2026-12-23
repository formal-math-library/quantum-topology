/-
Connections on a product end whose changes of frames are not those of the limit.
-/
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Canon.Lemmas.TopologicalTheories.Excision.SpaceModel

/-!
# Changes of frames and of lifts at a cylindrical end

Flat space in two charts gives an end with two product charts.  On it the product connection is
asymptotic to the product connection; it is not asymptotic to the product connection in frames
that differ by a half turn between the two charts, nor to the product connection with the lift
that changes sign between them, though in both cases all forms agree.

* `GaugeAnalysis.Excision.isAsymptotic_pairProduct`: the example.
* `GaugeAnalysis.Excision.not_isAsymptotic_pairTurned`: another change of frames is refused; in this
  example the pieces of the lift see only one of the charts.
* `GaugeAnalysis.Excision.not_isAsymptotic_pairSigned`: another lift is refused.
-/

noncomputable section

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

namespace GaugeAnalysis.Excision

/-- The domains of flat 4-space in one chart for the whole and two for its early end. -/
def pairDomain : Option Bool → Set (Coord 4)
  | none => univ
  | some _ => {z | z 0 < -1}

theorem isOpen_pairDomain : ∀ i, IsOpen (pairDomain i)
  | none => isOpen_univ
  | some _ => isOpen_lt
      (show Continuous fun z : Coord 4 => z 0 by fun_prop) continuous_const

/-- Flat 4-space in these charts. -/
def pairAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ where
  Index := Option Bool
  axes _ := ∅
  card_axes _ := by simp
  domain := pairDomain
  isOpen_domain := isOpen_pairDomain
  stable_domain _ s hs x hx := by
    rw [mem_signGroup_empty.1 hs]
    simpa using hx
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨none, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift i j x hx y hy h := ⟨pairDomain i ∩ pairDomain j, id,
    (isOpen_pairDomain i).inter (isOpen_pairDomain j), ⟨hx, (show x = y from h) ▸ hy⟩,
    inter_subset_left, h, fun _ hr => hr.2, contDiffOn_id, fun _ _ => rfl⟩

/-- Its flat metric. -/
def pairMetric : BifoldMetric pairAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have e' : jacobian ψ r = 1 := by
      ext a b
      simp [jacobian, e.fderiv_eq, fderiv_id, Matrix.one_apply]
    simp [e']

/-- The end over the times before `-1`, with the two charts of space. -/
def pairEnd : CylindricalEnd pairMetric SpaceModel.twoChartMetric LineModel.lineCollar
    (Iio (-1)) where
  index := some
  index_injective := Option.some_injective _
  isHalfLine := ⟨_, .inl rfl⟩
  injOn := LineModel.injOn_lineCollar _
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := LineModel.productGram_one.symm

/-- The trivial bundle of an atlas without stabilisers. -/
def plainBundle {n : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Coord n) W]
    (A : BifoldAtlas n (𝓡 n) W ∅) (hA : ∀ i, A.axes i = ∅) : BifoldBundle A where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action i _ _ _ hs h1 := absurd (mem_signGroup_empty.1 (hA i ▸ hs)) h1

/-- A bundle on space in two charts whose frames differ by a half turn. -/
def turnedBundle : BifoldBundle doubleAtlas where
  transition i j _ _ := rotation ((weight j - weight i) * Real.pi)
  isRotation _ _ _ _ _ _ _ := isRotation_rotation _
  transition_self i _ _ := by simp [rotation_zero]
  transition_comp i j l _ _ _ _ _ _ _ _ := by
    rw [← rotation_add]
    congr 1
    ring
  exists_extension _ _ _ _ _ := ⟨fun _ => _, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The zero form is a connection of a bundle with constant changes of frames. -/
theorem isConnection_zero {n : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Coord n) W]
    {A : BifoldAtlas n (𝓡 n) W ∅} (P : BifoldBundle A)
    (hP : ∀ i j, ∃ c, ∀ x y, P.transition i j x y = c) : P.IsConnection 0 := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => star_zero_end.trans neg_zero.symm,
    fun i j U ψ _ r _ _ μ => ?_⟩
  obtain ⟨c, hc⟩ := hP i j
  simp [pderiv, hc, smul_zero_end]

/-- The product connection of flat 4-space with the plain lift on all three charts. -/
def pairConnection : MarkedConnection pairAtlas univ ∅ where
  bundle := plainBundle pairAtlas fun _ => rfl
  form := 0
  isConnection := isConnection_zero _ fun _ _ => ⟨1, fun _ _ => rfl⟩
  spin :=
    { pieces := range fun i : pairAtlas.Index => (i, pairAtlas.domain i)
      isOpen_piece := by
        rintro p ⟨i, rfl⟩
        exact ⟨pairAtlas.isOpen_domain i, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
      exists_piece := fun m _ => ⟨_, ⟨none, rfl⟩, m, mem_univ _, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := fun _ _ _ _ _ _ _ _ _ => liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The sign of a chart. -/
def chartSign (i : Bool) : ℍ[ℝ] := if i then -1 else 1

/-- The product connection of space in two charts, the lift being multiplied by `s i` in the chart
`i`. -/
def pairLimit (s : Bool → ℍ[ℝ]) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MarkedConnection doubleAtlas univ ∅ where
  bundle := plainBundle doubleAtlas fun _ => rfl
  form := 0
  isConnection := isConnection_zero _ fun _ _ => ⟨1, fun _ _ => rfl⟩
  spin :=
    { pieces := range fun i : doubleAtlas.Index => (i, univ)
      isOpen_piece := by
        rintro p ⟨i, rfl⟩
        exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, by simp⟩⟩
      exists_piece := fun m _ => ⟨_, ⟨false, rfl⟩, m, mem_univ _, rfl⟩
      lift := fun p q _ _ => s q.1 * s p.1
      liftsRotation := fun p _ q _ _ _ _ _ _ => by
        rcases hs p.1 with h | h <;> rcases hs q.1 with h' | h' <;>
          simp [h, h', plainBundle, liftsRotation_one, liftsRotation_neg_one]
      lift_comp := fun p _ q _ o _ _ _ _ _ _ _ _ _ => by
        rcases hs q.1 with h | h <;> simp [h]
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The product connection in the turned frames, with the lift over the first chart only. -/
def pairTurned : MarkedConnection doubleAtlas univ ∅ where
  bundle := turnedBundle
  form := 0
  isConnection := isConnection_zero _ fun _ _ => ⟨_, fun _ _ => rfl⟩
  spin :=
    { pieces := {(false, univ)}
      isOpen_piece := by
        rintro p rfl
        exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, by simp⟩⟩
      exists_piece := fun m _ => ⟨_, rfl, m, mem_univ _, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x - y - -
        simpa [turnedBundle, rotation_zero] using liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

theorem mem_pieces_pairConnection (i : Bool) :
    (pairEnd.index i, {z : Coord 4 | z 0 ∈ Iio (-1) ∧ spacePart z ∈ (univ : Set (Coord 3))}) ∈
      pairConnection.spin.pieces :=
  ⟨some i, Prod.ext rfl (Set.ext fun z => by simp [pairAtlas, pairDomain])⟩

theorem isExpSmall_zero (T : Set ℝ) :
    IsExpSmall (A := doubleAtlas) T fun t =>
      pairEnd.oneFormPath pairConnection.form t -
        ((0 : FrameZeroForm doubleAtlas), (0 : FrameOneForm doubleAtlas)) := by
  refine ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨?_, fun μ => ?_⟩⟩⟩
  all_goals
    simp [CylindricalEnd.oneFormPath, CylindricalEnd.slice, pairConnection,
      show (fun _ : ℝ × Coord 3 => (0 : End3)) = 0 from rfl]

/-- The product connection tends to the product connection. -/
theorem isAsymptotic_pairProduct :
    pairEnd.IsAsymptotic pairConnection (pairLimit (fun _ => 1) fun _ => .inl rfl) (Iic (-2)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => ?_, isExpSmall_zero _⟩
  · rintro p ⟨i, rfl⟩
    exact mem_pieces_pairConnection i
  · exact (one_mul (1 : ℍ[ℝ])).symm

/-- For the limit in turned frames the pieces correspond and the forms agree; the lift is `1` on
both sides by definition. -/
theorem asymptotic_clauses_pairTurned :
    (∀ p ∈ pairTurned.spin.pieces, (pairEnd.index p.1,
        {z : Coord 4 | z 0 ∈ Iio (-1) ∧ spacePart z ∈ p.2}) ∈ pairConnection.spin.pieces) ∧
      IsExpSmall (Iic (-2)) fun t => pairEnd.oneFormPath pairConnection.form t -
        ((0 : FrameZeroForm doubleAtlas), pairTurned.form) :=
  ⟨by rintro p rfl; exact mem_pieces_pairConnection false, isExpSmall_zero _⟩

/-- **Another change of frames is no asymptotic limit.** -/
theorem not_isAsymptotic_pairTurned :
    ¬ pairEnd.IsAsymptotic pairConnection pairTurned (Iic (-2)) := by
  rintro ⟨h, -⟩
  have h1 := h false true 0 0 ⟨mem_univ _, isFree_empty _⟩ ⟨mem_univ _, isFree_empty _⟩ rfl (-2)
    (by norm_num)
  have h2 := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 1) h1
  simp [pairConnection, plainBundle, pairTurned, turnedBundle, weight, rotation, ofMatrix_apply] at h2
  linarith

/-- **Another lift is no asymptotic limit.** -/
theorem not_isAsymptotic_pairSigned :
    ¬ pairEnd.IsAsymptotic pairConnection
      (pairLimit chartSign fun i => by cases i <;> simp [chartSign]) (Iic (-2)) := by
  rintro ⟨-, -, h, -⟩
  have h1 := h _ ⟨false, rfl⟩ _ ⟨true, rfl⟩ 0 (mem_univ _) 0 (mem_univ _) rfl (-2) (by norm_num)
  have h2 := congrArg (fun q : ℍ[ℝ] => q.re) h1
  simp [pairConnection, pairLimit, chartSign] at h2
  linarith

end GaugeAnalysis.Excision
