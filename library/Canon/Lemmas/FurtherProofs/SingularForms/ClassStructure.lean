/-
The complex structure of a vector field on classes of sections over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Spaces
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace
import Canon.Lemmas.FurtherProofs.SingularForms.TestSections

/-!
# The complex structure on classes of sections

A smooth vector field over the complement turns pairs of forms.  At each point this is a linear map,
and its coefficients are smooth.  So it acts on the classes of measurable sections over the
cylinder.  The transposed maps keep the smooth sections with compact support.  So forms which
integrate against such sections are carried to such forms.

## Main definition

* `FurtherProofs.Orbifold.classStructure V G w`: the action on classes of sections.  Its values
  vanish outside the complement `V`.

## Main results

* `FurtherProofs.Orbifold.IsSphere.neg_comp_classStructure_mem`: the forms are kept.
* `FurtherProofs.Orbifold.classStructure_eq`, `FurtherProofs.Orbifold.toClass_complexStructure`:
  the action on sections of the weighted spaces and on smooth sections with compact support.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (imaginary)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The components of a vector field and of its one-form, and the coefficients of the star. -/
private abbrev Coefficients : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)

/-- The complex structure at a point. -/
private def turn (c : Coefficients) (z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (-∑ a, c.1 a • z.2 a, fun a => c.2.1 a • z.1 +
    ∑ d, c.2.2 a d • (c.2.1 (d + 1) • z.2 (d + 2) - c.2.1 (d + 2) • z.2 (d + 1)))

/-- The negative of the transposed complex structure at a point. -/
private def turnBack (c : Coefficients) (y : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (-∑ a, c.2.1 a • y.2 a, fun a => c.1 a • y.1 + (c.2.1 (a + 1) • ∑ i, c.2.2 i (a + 2) • y.2 i -
    c.2.1 (a + 2) • ∑ i, c.2.2 i (a + 1) • y.2 i))

private theorem inner_turn (c : Coefficients) (y z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    ⟪(turnBack c y).1, z.1⟫ + ∑ a, ⟪(turnBack c y).2 a, z.2 a⟫ =
      -(⟪y.1, (turn c z).1⟫ + ∑ a, ⟪y.2 a, (turn c z).2 a⟫) := by
  simp only [turn, turnBack, Fin.sum_univ_three, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right,
    Fin.reduceAdd, Fin.isValue]
  ring

private theorem turn_zero (c : Coefficients) : turn c 0 = 0 := by
  simp [turn, Prod.ext_iff, funext_iff]

private theorem continuous_turn :
    Continuous fun z : Coefficients × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => turn z.1 z.2 := by
  unfold turn
  fun_prop

private theorem contDiff_turnBack :
    ContDiff ℝ ∞ fun z : Coefficients × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => turnBack z.1 z.2 := by
  unfold turnBack
  fun_prop

/-- The coefficients for the vector field `w` and the Gram matrix `G`. -/
private def coefficients (G : Gram) (w : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ]) : Coefficients :=
  (fun a => w a x, fun a => ∑ d, G x a d * w d x, fun a d => (√(G x).det)⁻¹ * G x a d)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]}
  {w : Fin 3 → ℍ[ℝ] → ℝ}

private theorem complexStructure_eq (u : Pair) (x : ℍ[ℝ]) :
    ((complexStructure G w u).1 x, fun a => (complexStructure G w u).2 a x) =
      turn (coefficients G w x) (u.1 x, fun a => u.2 a x) :=
  Prod.ext rfl (funext fun a => congrArg ((∑ d, G x a d * w d x) • u.1 x + ·)
    (Finset.smul_sum.trans (Finset.sum_congr rfl fun _ _ => smul_smul _ _ _)))

private theorem valueAt_complexStructure (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (fun t => complexStructure G w (u t)) p =
      turn (coefficients G w (toQuaternion p.2)) (valueAt u p) :=
  complexStructure_eq (u p.1) (toQuaternion p.2)

private theorem smoothOn_coefficients (h : IsSphere V G A₀ R F r) (hw : ∀ a, SmoothOn (w a) V) :
    SmoothOn (coefficients G w) V := by
  have h1 (a) : ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] => ∑ d, G (‖p‖⁻¹ • p) a d * w d (‖p‖⁻¹ • p))
      {p | ‖p‖⁻¹ • p ∈ V} :=
    ContDiffOn.sum fun d _ => (h.isReading.smoothOn_gram a d).mul (hw d)
  have h2 := (smoothOn_sqrt_det h.isReading.smoothOn_gram fun x hx => Real.sqrt_pos.1
    (h.isReading.sqrt_det hx ▸ inv_pos.2 (h.isReading.det_pos hx))).2.1
  exact (contDiffOn_pi.2 hw).prodMk ((contDiffOn_pi.2 h1).prodMk (contDiffOn_pi.2 fun a =>
    contDiffOn_pi.2 fun d => ContDiffOn.mul h2 (h.isReading.smoothOn_gram a d)))

/-- **The complex structure on classes of sections**.  Its values vanish outside `V`. -/
def classStructure (V : Set ℍ[ℝ]) (G : Gram) (w : Fin 3 → ℍ[ℝ] → ℝ) :
    SectionClass → SectionClass :=
  mapClass fun u t => SingularInstanton.restrict V (complexStructure G w (u t))

private theorem valueAt_restrict (u : SectionClass) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (fun t => SingularInstanton.restrict V (complexStructure G w (ofClass u t))) p =
      ({p | toQuaternion p.2 ∈ V} : Set (ℝ × EuclideanSpace ℝ (Fin 4))).indicator
        (fun p => turn (coefficients G w (toQuaternion p.2)) (u p)) p := by
  by_cases hp : toQuaternion p.2 ∈ V
  · rw [indicator_of_mem (show p ∈ {p | toQuaternion p.2 ∈ V} from hp), ← valueAt_ofClass]
    refine Eq.trans ?_ (complexStructure_eq (ofClass u p.1) (toQuaternion p.2))
    exact Prod.ext (indicator_of_mem hp _) (funext fun a => indicator_of_mem hp _)
  · rw [indicator_of_notMem (show p ∉ {p | toQuaternion p.2 ∈ V} from hp)]
    exact Prod.ext (indicator_of_notMem hp _) (funext fun a => indicator_of_notMem hp _)

private theorem aestronglyMeasurable_restrict [I.Boundaryless] (h : IsSphere V G A₀ R F r)
    (hw : ∀ a, SmoothOn (w a) V) (u : SectionClass) : AEStronglyMeasurable (valueAt fun t =>
      SingularInstanton.restrict V (complexStructure G w (ofClass u t))) cylinderMeasure := by
  have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V} :=
    measurable_snd h.measurableSet
  have h2 : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      coefficients G w (toQuaternion p.2)) (cylinderMeasure.restrict {p | toQuaternion p.2 ∈ V}) :=
    ContinuousOn.aestronglyMeasurable
      ((SmoothOn.continuousOn (smoothOn_coefficients h hw) h.subset_sphere).comp
        (continuous_toQuaternion.comp continuous_snd).continuousOn fun p hp => hp) h1
  have h3 := continuous_turn.comp_aestronglyMeasurable
    (h2.prodMk (u.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
  exact ((aestronglyMeasurable_indicator_iff h1).2 h3).congr
    (.of_forall fun p => (valueAt_restrict u p).symm)

/-- The transposed structure keeps the smooth sections with compact support. -/
private theorem exists_turnBack (h : IsSphere V G A₀ R F r) (hw : ∀ a, SmoothOn (w a) V)
    {η : PairPath} (hη : η ∈ (cylinderData V G).testSections) :
    ∃ η' ∈ (cylinderData V G).testSections, ∀ p, valueAt η' p =
      turnBack (coefficients G w (toQuaternion p.2)) (valueAt η p) := by
  obtain ⟨h1, h2, h3, K, hK, hKV, h0⟩ := hη
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => turnBack (coefficients G w (‖p.2‖⁻¹ • p.2))
      ((η p.1).1 (‖p.2‖⁻¹ • p.2), fun a => (η p.1).2 a (‖p.2‖⁻¹ • p.2)))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V} :=
    contDiff_turnBack.comp_contDiffOn (((smoothOn_coefficients h hw).comp contDiffOn_snd
      fun _ hp => hp).prodMk ((h1.mono h.subset_ne_zero).prodMk
        (contDiffOn_pi.2 fun a => (h2 a).mono h.subset_ne_zero)))
  refine ⟨fun t => (fun x => (turnBack (coefficients G w x) ((η t).1 x, fun a => (η t).2 a x)).1,
    fun a x => (turnBack (coefficients G w x) ((η t).1 x, fun a => (η t).2 a x)).2 a),
    h.mem_testSections h4.fst (fun a => contDiffOn_pi.1 h4.snd a) (fun t x => ⟨?_, fun a => ?_⟩)
      hK hKV (fun t x hx => ?_), fun p => rfl⟩
  · exact imaginary.neg_mem (imaginary.sum_mem fun a _ => imaginary.smul_mem _ ((h3 t x).2 a))
  · exact imaginary.add_mem (imaginary.smul_mem _ (h3 t x).1) (imaginary.sub_mem
      (imaginary.smul_mem _ (imaginary.sum_mem fun i _ => imaginary.smul_mem _ ((h3 t x).2 i)))
      (imaginary.smul_mem _ (imaginary.sum_mem fun i _ => imaginary.smul_mem _ ((h3 t x).2 i))))
  · simp [turnBack, (h0 t x hx).1, (h0 t x hx).2]

/-- **The complex structure keeps the forms** which integrate against smooth sections with compact
support. -/
theorem IsSphere.neg_comp_classStructure_mem [I.Boundaryless] (h : IsSphere V G A₀ R F r)
    (hw : ∀ a, SmoothOn (w a) V) {q : SectionClass → ℝ} (hq : q ∈ (cylinderData V G).forms) :
    (fun u => -q (classStructure V G w u)) ∈ (cylinderData V G).forms := by
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  obtain ⟨η', hη', h1⟩ := exists_turnBack h hw hη
  refine ⟨_, ⟨η', hη', rfl⟩, funext fun u => ?_⟩
  unfold integralAgainst
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toClass (aestronglyMeasurable_restrict h hw u)] with p hp
  have h2 : valueAt (ofClass (classStructure V G w u)) p =
      ({p | toQuaternion p.2 ∈ V} : Set (ℝ × EuclideanSpace ℝ (Fin 4))).indicator
        (fun p => turn (coefficients G w (toQuaternion p.2)) (u p)) p :=
    (valueAt_ofClass _ p).trans (hp.trans (valueAt_restrict u p))
  rw [h2, h1, valueAt_ofClass]
  by_cases hp : toQuaternion p.2 ∈ V
  · rw [indicator_of_mem (show p ∈ {p | toQuaternion p.2 ∈ V} from hp)]
    exact (inner_turn _ _ _).symm
  · obtain ⟨-, -, -, K, -, hKV, h0⟩ := hη
    have h3 := h0 p.1 (toQuaternion p.2) fun h4 => hp (hKV _ h4)
    simp [valueAt, turnBack, h3.1, h3.2]

/-- On sections over the complement the complex structure is applied to a representative. -/
theorem classStructure_eq {u : SectionClass} {ε : ℝ} (hu : u ∈ (cylinderData V G).values ε) :
    classStructure V G w u = mapClass (fun u t => complexStructure G w (u t)) u := by
  refine toClass_congr ?_
  filter_upwards [hu.1] with p hp
  rw [valueAt_restrict, valueAt_complexStructure, valueAt_ofClass]
  by_cases hV : toQuaternion p.2 ∈ V
  · exact indicator_of_mem (s := {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V}) hV _
  · rw [hp.2.2 hV, turn_zero]
    exact indicator_of_notMem (s := {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V}) hV _

/-- The complex structure on the class of a smooth section with compact support. -/
theorem toClass_complexStructure {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) :
    toClass (fun t => complexStructure G w (φ t)) =
      mapClass (fun u t => complexStructure G w (u t)) (toClass φ) := by
  refine toClass_congr ?_
  filter_upwards [valueAt_ofClass_toClass (SobolevData.aestronglyMeasurable_of_test hφ)] with p hp
  rw [valueAt_complexStructure, valueAt_complexStructure, hp]

end FurtherProofs.Orbifold
