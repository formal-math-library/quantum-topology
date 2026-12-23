import Canon.Lemmas.ComplementaryLemmas.GenericMap.SmoothLocus
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Sheet data of a cusp

The map `(x, y) ↦ (x³ + xy, y)` of the plane has the semicubical parabola `27y₀² + 4y₁³ = 0` as its
critical values: two fold arcs that end in a cusp at the origin. The plane is one chart of cusp type
for this graphic, and every pair of maps that are cusp sheet data gives sheet data on it, with the
smaller set of sheets outside the parabola and the larger one inside. -/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap.PlanarCusp

/-! ### The semicubical parabola -/

/-- The curve `27y₀² + 4y₁³ = 0`. -/
def parabola : Set (Fin 2 → ℝ) := {y | 27 * y 0 ^ 2 + 4 * y 1 ^ 3 = 0}

/-- The part of the curve on which `-εy₀` is positive. -/
def arc (ε : ℤˣ) : Set (Fin 2 → ℝ) := {y ∈ parabola | 0 < -((ε : ℤ) : ℝ) * y 0}

theorem mem_parabola {y : Fin 2 → ℝ} : y ∈ parabola ↔ 27 * y 0 ^ 2 + 4 * y 1 ^ 3 = 0 := Iff.rfl

theorem mem_parabola_iff {y : Fin 2 → ℝ} :
    y ∈ parabola ↔ ∃ s : ℝ, y 0 = -2 * s ^ 3 ∧ y 1 = -3 * s ^ 2 := by
  have h : y ∈ parabola ↔ (y 0 / 2) ^ 2 = (-(y 1) / 3) ^ 3 := by
    rw [mem_parabola]
    constructor <;> intro h
    · linear_combination (1 / 108) * h
    · linear_combination 108 * h
  rw [h, ← CuspForm.exists_cube_iff]
  exact exists_congr fun s => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The cusp map `(x, y) ↦ (x³ + xy, y)` of the plane. -/
def cuspMap (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 ^ 3 + x 0 * x 1, x 1]

theorem fderiv_cuspMap (a u : Fin 2 → ℝ) :
    fderiv ℝ cuspMap a u = ![(3 * a 0 ^ 2 + a 1) * u 0 + a 0 * u 1, u 1] := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 a
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 a
  have h (i : Fin 2) : DifferentiableAt ℝ (fun x => cuspMap x i) a := by
    fin_cases i
    · exact ((h0.pow 3).add (h0.mul h1)).differentiableAt
    · exact h1.differentiableAt
  rw [fderiv_pi h]
  funext i
  fin_cases i
  · refine (congrArg (· u) ((h0.pow 3).add (h0.mul h1)).fderiv).trans ?_
    simp
    ring
  · exact congrArg (· u) h1.fderiv

/-- The critical values of the cusp map form the semicubical parabola. -/
theorem graphic_cuspMap :
    Manifold.graphic 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) cuspMap = parabola := by
  have hs (a : Fin 2 → ℝ) :
      Function.Surjective (fderiv ℝ cuspMap a) ↔ 3 * a 0 ^ 2 + a 1 ≠ 0 := by
    constructor
    · intro h hD
      obtain ⟨u, hu⟩ := h ![1, 0]
      rw [fderiv_cuspMap, hD] at hu
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      simp at h0 h1
      simp [h1] at h0
    · intro hD w
      refine ⟨![(w 0 - a 0 * w 1) / (3 * a 0 ^ 2 + a 1), w 1], ?_⟩
      rw [fderiv_cuspMap]
      funext i
      fin_cases i
      · simp
        field_simp
        ring
      · rfl
  ext y
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq,
    mem_parabola_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha : 3 * a 0 ^ 2 + a 1 = 0 := not_not.1 fun h => ha ((hs a).2 h)
    refine ⟨a 0, ?_, ?_⟩
    · show a 0 ^ 3 + a 0 * a 1 = _
      linear_combination a 0 * ha
    · show a 1 = _
      linear_combination ha
  · rintro ⟨s, h0, h1⟩
    refine ⟨![s, -3 * s ^ 2], fun h => (hs _).1 h (by simp), funext fun i => ?_⟩
    fin_cases i
    · show s ^ 3 + s * (-3 * s ^ 2) = y 0
      rw [h0]
      ring
    · exact h1.symm

theorem mem_arc_iff {ε : ℤˣ} {y : Fin 2 → ℝ} :
    y ∈ arc ε ↔ ∃ s : ℝ, 0 < ((ε : ℤ) : ℝ) * s ∧ y 0 = -2 * s ^ 3 ∧ y 1 = -3 * s ^ 2 := by
  constructor
  · rintro ⟨h, hε⟩
    obtain ⟨s, h0, h1⟩ := mem_parabola_iff.1 h
    refine ⟨s, ?_, h0, h1⟩
    rw [h0] at hε
    by_contra hs
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hs)) (sq_nonneg s)]
  · rintro ⟨s, hs, h0, h1⟩
    refine ⟨mem_parabola_iff.2 ⟨s, h0, h1⟩, ?_⟩
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    rw [h0]
    nlinarith [mul_pos hs (sq_pos_of_ne_zero hs0)]

/-- An arc is the graph of a function on `y₁ < 0`. -/
theorem arc_eq (ε : ℤˣ) :
    arc ε = {y | y 1 < 0 ∧ y 0 = -((ε : ℤ) : ℝ) * (2 * √((-y 1 / 3) ^ 3))} := by
  have hε := CuspForm.units_sq ε
  ext y
  rw [mem_arc_iff]
  constructor
  · rintro ⟨s, hs, h0, h1⟩
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    refine ⟨by rw [h1]; nlinarith [sq_pos_of_ne_zero hs0], ?_⟩
    have h : (-y 1 / 3) ^ 3 = (((ε : ℤ) : ℝ) * s) ^ 2 * (s ^ 2) ^ 2 := by
      rw [h1, mul_pow, hε]
      ring
    rw [h, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hs.le, Real.sqrt_sq (sq_nonneg s), h0]
    linear_combination (2 * s ^ 3) * hε
  · rintro ⟨h1, h0⟩
    have h1 : 0 < -y 1 / 3 := by linarith
    refine ⟨((ε : ℤ) : ℝ) * √(-y 1 / 3), ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← sq, hε, one_mul]
      exact Real.sqrt_pos.2 h1
    · have h : √((-y 1 / 3) ^ 3) = √(-y 1 / 3) ^ 3 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        linear_combination (-√(-y 1 / 3) ^ 4 - √(-y 1 / 3) ^ 2 * (-y 1 / 3) - (-y 1 / 3) ^ 2) *
          Real.sq_sqrt h1.le
      rw [h0, h]
      linear_combination (2 * ((ε : ℤ) : ℝ) * √(-y 1 / 3) ^ 3) * hε
    · rw [mul_pow, hε, one_mul, Real.sq_sqrt h1.le]
      ring

theorem isPreconnected_arc (ε : ℤˣ) : IsPreconnected (arc ε) := by
  have h : arc ε = (fun s : ℝ => ![-2 * s ^ 3, -3 * s ^ 2]) '' {s | 0 < ((ε : ℤ) : ℝ) * s} := by
    ext y
    rw [mem_arc_iff]
    refine exists_congr fun s => and_congr_right fun _ => ⟨fun h => ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
    funext i
    fin_cases i
    · exact h.1.symm
    · exact h.2.symm
  rw [h]
  refine IsPreconnected.image (Convex.isPreconnected ?_) _ (Continuous.continuousOn ?_)
  · exact convex_halfSpace_gt (f := fun s : ℝ => ((ε : ℤ) : ℝ) * s) ⟨fun x y => by ring,
      fun c x => by simp only [smul_eq_mul]; ring⟩ 0
  · refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun s : ℝ => -2 * s ^ 3
      fun_prop
    · show Continuous fun s : ℝ => -3 * s ^ 2
      fun_prop

theorem eq_zero_of_mem_parabola {y : Fin 2 → ℝ} (h : y ∈ parabola) (h0 : y 0 = 0) : y = 0 := by
  obtain ⟨s, hs0, hs1⟩ := mem_parabola_iff.1 h
  have hs : s = 0 := by
    rw [h0] at hs0
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
  funext i
  fin_cases i
  · exact h0
  · simp [hs1, hs]

theorem arc_disjoint {ε ε' : ℤˣ} {y : Fin 2 → ℝ} (h : y ∈ arc ε) (h' : y ∈ arc ε') : ε = ε' := by
  have h := h.2
  have h' := h'.2
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    first | rfl | (push_cast at h h'; linarith)

theorem union_eq : (⋃ ε, arc ε) ∪ ((∅ : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∪
    (({0} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = parabola := by
  ext y
  simp only [Finset.coe_empty, union_empty, Finset.coe_singleton, mem_union, mem_iUnion,
    mem_singleton_iff]
  refine ⟨fun h => h.elim (fun ⟨_, h⟩ => h.1) fun h => by simp [h, mem_parabola], fun h => ?_⟩
  rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
  · exact Or.inl ⟨1, h, by push_cast; linarith⟩
  · exact Or.inr (eq_zero_of_mem_parabola h h0)
  · exact Or.inl ⟨-1, h, by push_cast; linarith⟩

theorem prism_parabola : prism parabola univ = Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    (SingularityType.cusp.normalForm 1) := by
  rw [CuspForm.normalForm_cusp, CuspForm.graphic_cuspF _ (CuspForm.units_sq 1)]
  ext y
  simp only [prism, mem_ofPred_eq, mem_univ, and_true, mem_parabola_iff]
  simp

theorem prism_arc (ε : ℤˣ) :
    prism (arc ε) univ = foldGraphic (SingularityType.cusp.normalForm 1) ε := by
  rw [CuspForm.normalForm_cusp, CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq 1)]
  ext y
  simp only [prism, mem_ofPred_eq, mem_univ, and_true, mem_arc_iff]
  simp

/-- The planar graphic of the cusp map: the two arcs, of index `+1` on the left and `-1` on the
right, and the cusp at the origin. -/
def graphic : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := ℤˣ
  curve := arc
  foldIndex := id
  morse := ∅
  morseIndex := fun p => absurd p.2 (Finset.notMem_empty _)
  cusp := {0}
  cuspIndex := fun _ => 1
  subset := subset_univ _
  isPreconnected := isPreconnected_arc
  isLocalGraph := fun ε p hp => by
    rw [arc_eq] at hp ⊢
    refine ⟨fun t => -((ε : ℤ) : ℝ) * (2 * √((-t / 3) ^ 3)), ?_, {q | q 1 < 0},
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp.1, ?_⟩
    · have h : 0 < -p 1 / 3 := by linarith [hp.1]
      exact contDiffAt_const.mul (contDiffAt_const.mul
        (ContDiffAt.sqrt (by fun_prop) (pow_pos h 3).ne'))
    · ext q
      simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
      tauto
  closure_subset := fun ε y hy => by
    have hcl : closure (arc ε) ⊆ parabola ∩ {y | 0 ≤ -((ε : ℤ) : ℝ) * y 0} :=
      closure_minimal (fun y hy => ⟨hy.1, hy.2.le⟩)
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_le continuous_const (by fun_prop)))
    obtain ⟨h, h0⟩ := hcl hy.1
    rcases (show 0 ≤ -((ε : ℤ) : ℝ) * y 0 from h0).lt_or_eq with h0 | h0
    · exact Or.inl (Or.inl ⟨h, h0⟩)
    · refine Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 (eq_zero_of_mem_parabola h ?_)))
      have := CuspForm.units_sq ε
      linear_combination ((ε : ℤ) : ℝ) * h0 - y 0 * this
  disjoint := fun ε => by
    simp only [Finset.coe_empty, empty_union, Finset.coe_singleton, disjoint_singleton_right]
    exact fun h => by simpa using h.2
  disjoint_morse_cusp := by simp
  transverse := fun ε ε' h p hp => absurd (arc_disjoint hp.1 hp.2) h
  no_triple := fun c p h => absurd (c.injective (arc_disjoint (h 0) (h 1))) (by decide)
  morse_model := fun p => absurd p.2 (Finset.notMem_empty _)
  cusp_model := fun p => by
    have hp : ![p.1 0, p.1 1, 0] = (0 : Fin 3 → ℝ) := by
      rw [Finset.mem_singleton.1 p.2]
      funext i
      fin_cases i <;> rfl
    have hε (ε : ℤˣ) : (⋃ (c : ℤˣ) (_ : id c = ε), arc c) = arc ε := by simp
    rw [hp]
    refine ⟨id, SwapCharts.isFlagChartAt_id 0, rfl, univ, univ_mem, ?_, fun ε => ?_⟩
    · rw [union_eq, prism_parabola, preimage_id]
    · beta_reduce
      rw [hε, prism_arc, preimage_id]

theorem locus_eq : graphic.locus = parabola := union_eq

theorem foldLocus_eq (ε : ℤˣ) : graphic.foldLocus ε = arc ε := by
  show (⋃ (c : ℤˣ) (_ : id c = ε), arc c) = arc ε
  simp

theorem smoothFold_eq (ε : graphic.Curve) : graphic.smoothFold ε = arc ε := by
  refine sdiff_eq_left.2 (disjoint_left.2 fun y hy hy' => ?_)
  obtain ⟨ε', h, h'⟩ := mem_iUnion₂.1 hy'
  exact h (arc_disjoint h' hy)

/-- The plane is a chart of cusp type. -/
theorem kindIn_univ : graphic.kindIn univ = .cusp 0 := by
  classical
  exact if_pos ⟨0, mem_univ _, Finset.mem_coe.2 (Finset.mem_singleton_self _)⟩

/-! ### The two regions -/

/-- Whether a point lies inside the parabola. -/
def inside (q : Fin 2 → ℝ) : Bool := decide (27 * q 0 ^ 2 + 4 * q 1 ^ 3 < 0)

theorem continuous_inside : Continuous fun q : ↥(univ \ graphic.locus) => inside q.1 := by
  have hc : Continuous fun q : ↥(univ \ graphic.locus) => 27 * q.1 0 ^ 2 + 4 * q.1 1 ^ 3 :=
    (show Continuous fun q : Fin 2 → ℝ => 27 * q 0 ^ 2 + 4 * q 1 ^ 3 by fun_prop).comp
      continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have h : (fun q : ↥(univ \ graphic.locus) => inside q.1) ⁻¹' {true} =
        {q | 27 * q.1 0 ^ 2 + 4 * q.1 1 ^ 3 ≤ 0} := by
      ext q
      simp only [inside, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h => q.2.2 (locus_eq.symm.subset h)⟩
    exact h ▸ isClosed_le hc continuous_const
  · have h : (fun q : ↥(univ \ graphic.locus) => inside q.1) ⁻¹' {true} =
        {q | 27 * q.1 0 ^ 2 + 4 * q.1 1 ^ 3 < 0} := by
      ext q
      simp [inside]
    exact h ▸ isOpen_lt hc continuous_const

/-- The region inside the parabola for `true`, outside for `false`. -/
def part (b : Bool) : Set (Fin 2 → ℝ) := {q ∈ parabolaᶜ | inside q = b}

/-- Each region is swept out by the vertical half lines that end on the parabola. -/
theorem part_eq (b : Bool) : part b = (fun u : ℝ × ℝ =>
    ![-2 * u.1 ^ 3, -3 * u.1 ^ 2 + (if b then -1 else 1) * u.2]) '' univ ×ˢ Ioi 0 := by
  have key (s : ℝ) (q : Fin 2 → ℝ) (h : -2 * s ^ 3 = q 0) :
      27 * q 0 ^ 2 + 4 * q 1 ^ 3 = 4 * (q 1 ^ 3 - (-3 * s ^ 2) ^ 3) := by
    rw [← h]
    ring
  have hodd : Odd 3 := by decide
  ext q
  constructor
  · rintro ⟨hq, hb⟩
    obtain ⟨s, hs⟩ : q 0 ∈ range fun s : ℝ => -2 * s ^ 3 := by
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨1 + |q 0|, ?_⟩ ⟨-(1 + |q 0|), ?_⟩
      · nlinarith [abs_nonneg (q 0), neg_abs_le (q 0), pow_nonneg (abs_nonneg (q 0)) 3]
      · nlinarith [abs_nonneg (q 0), le_abs_self (q 0), pow_nonneg (abs_nonneg (q 0)) 3]
    have hk := key s q hs
    have h0 : q 1 - -3 * s ^ 2 ≠ 0 := fun h => hq (by
      rw [mem_parabola, hk, sub_eq_zero.1 h]
      ring)
    refine ⟨(s, |q 1 - -3 * s ^ 2|), ⟨mem_univ _, mem_Ioi.2 (abs_pos.2 h0)⟩, funext fun i => ?_⟩
    fin_cases i
    · exact hs
    · show -3 * s ^ 2 + (if b then -1 else 1) * |q 1 - -3 * s ^ 2| = q 1
      cases b
      · have h := of_decide_eq_false hb
        rw [hk, not_lt] at h
        have h : -3 * s ^ 2 ≤ q 1 := hodd.pow_le_pow.1 (by linarith)
        rw [abs_of_nonneg (by linarith)]
        simp
      · have h := of_decide_eq_true hb
        rw [hk] at h
        have h : q 1 < -3 * s ^ 2 := hodd.pow_lt_pow.1 (by linarith)
        rw [abs_of_neg (by linarith)]
        simp
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    have ht : 0 < t := ht
    cases b
    · have h : (-3 * s ^ 2) ^ 3 < (-3 * s ^ 2 + 1 * t) ^ 3 := hodd.pow_lt_pow.2 (by linarith)
      have hk : 27 * (-2 * s ^ 3) ^ 2 + 4 * (-3 * s ^ 2 + 1 * t) ^ 3 > 0 := by linarith
      exact ⟨hk.ne', decide_eq_false hk.not_gt⟩
    · have h : (-3 * s ^ 2 + -1 * t) ^ 3 < (-3 * s ^ 2) ^ 3 := hodd.pow_lt_pow.2 (by linarith)
      have hk : 27 * (-2 * s ^ 3) ^ 2 + 4 * (-3 * s ^ 2 + -1 * t) ^ 3 < 0 := by linarith
      exact ⟨hk.ne, decide_eq_true hk⟩

theorem isPreconnected_part (b : Bool) : IsPreconnected (part b) := by
  rw [part_eq]
  refine (isPreconnected_univ.prod isPreconnected_Ioi).image _ (Continuous.continuousOn ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · show Continuous fun u : ℝ × ℝ => -2 * u.1 ^ 3
    fun_prop
  · show Continuous fun u : ℝ × ℝ => -3 * u.1 ^ 2 + (if b then -1 else 1) * u.2
    fun_prop

/-- A point of each region. -/
def base (b : Bool) : Fin 2 → ℝ := ![0, if b then -1 else 1]

theorem base_mem (b : Bool) : base b ∈ part b := by
  cases b
  · have h : (0 : ℝ) < 27 * 0 ^ 2 + 4 * 1 ^ 3 := by norm_num
    exact ⟨h.ne', decide_eq_false h.not_gt⟩
  · have h : 27 * 0 ^ 2 + 4 * (-1 : ℝ) ^ 3 < 0 := by norm_num
    exact ⟨h.ne, decide_eq_true h⟩

theorem part_subset (b : Bool) : part b ⊆ univ \ graphic.locus :=
  fun _ h => ⟨mem_univ _, fun h' => h.1 (locus_eq.subset h')⟩

/-- The components of the plane without the parabola are the inside, `true`, and the outside. -/
def sideEquiv : ConnectedComponents ↥(univ \ graphic.locus) ≃ Bool × (Fin 0 → Bool) where
  toFun := fun C => (continuous_inside.connectedComponentsLift C, Fin.elim0)
  invFun := fun r => .mk ⟨base r.1, part_subset _ (base_mem r.1)⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact FoldLine.mk_eq_mk_of_mem (isPreconnected_part (inside q.1)) (part_subset _) (base_mem _)
      ⟨fun h => q.2.2 (locus_eq.symm.subset h), rfl⟩
  right_inv := fun r => Prod.ext (base_mem r.1).2 (Subsingleton.elim _ _)

/-- The region beside a point of an arc is the inside on the side that the fold opens into. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(univ \ graphic.locus)} {p : Fin 2 → ℝ}
    {ε σ : ℤˣ} (hp : p ∈ arc ε) (hC : IsSideAt C p σ) :
    sideEquiv C = (decide (σ = ε), Fin.elim0) := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 2 * (-((ε : ℤ) : ℝ) * p 0) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos two_pos hp.2))
  obtain ⟨s, ⟨⟨h, rfl⟩, hs'⟩, hs⟩ := ((hC.and hsmall).and self_mem_nhdsWithin).exists
  have hs : (0 : ℝ) < s := hs
  refine Prod.ext ?_ rfl
  show decide (27 * (p 0 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 0) ^ 2 +
    4 * (p 1 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 1) ^ 3 < 0) = _
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one,
    decide_eq_decide]
  have hp1 := mem_parabola.1 hp.1
  have hp2 := hp.2
  have hσ := CuspForm.units_sq σ
  have key : 27 * (p 0 + ((σ : ℤ) : ℝ) * s) ^ 2 + 4 * p 1 ^ 3 =
      27 * s * (2 * (((σ : ℤ) : ℝ) * p 0) + s) := by
    linear_combination hp1 + 27 * s ^ 2 * hσ
  rw [key]
  rw [← neg_pos, ← neg_mul, neg_mul_comm, mul_pos_iff_of_pos_left (by positivity)]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
    push_cast at hp2 hs' ⊢ <;> simp <;> linarith

/-- Each arc is one piece of the graphic. -/
theorem componentSet_eq {ε : ℤˣ} (C : ConnectedComponents ↥(univ ∩ graphic.smoothFold ε)) :
    ComplementaryLemmas.componentSet C = arc ε := by
  have hA : arc ε ⊆ univ ∩ graphic.smoothFold ε :=
    (smoothFold_eq ε).symm.subset.trans (univ_inter _).symm.subset
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
  exact Subset.antisymm (fun q ⟨h, _⟩ => (smoothFold_eq ε).subset h.2) fun q hq => ⟨hA hq,
    FoldLine.mk_eq_mk_of_mem (isPreconnected_arc ε) hA hq ((smoothFold_eq ε).subset p.2.2)⟩

/-- No smooth curve `h = 0` with `dh ≠ 0` contains an arc near the cusp. -/
theorem fderiv_eq_zero {ε : ℤˣ} {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffAt ℝ ∞ h 0)
    (hg : ∀ᶠ q in 𝓝 0, q ∈ arc ε → h q = 0) : fderiv ℝ h 0 = 0 := by
  have hε := CuspForm.units_sq ε
  let c : ℝ → Fin 2 → ℝ := fun s => 0 + (s ^ 3 • ![-2 * ((ε : ℤ) : ℝ), 0] + s ^ 2 • ![0, -3])
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous c).tendsto' 0 0 (by simp [c])).mono_left nhdsWithin_le_nhds
  have hz : ∀ᶠ s in 𝓝[>] (0 : ℝ), h (c s) = 0 := by
    filter_upwards [hc.eventually hg, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    refine hs (mem_arc_iff.2 ⟨((ε : ℤ) : ℝ) * s, by rwa [← mul_assoc, ← sq, hε, one_mul], ?_, ?_⟩)
    · show 0 + (s ^ 3 * (-2 * ((ε : ℤ) : ℝ)) + s ^ 2 * 0) = _
      linear_combination (2 * ((ε : ℤ) : ℝ) * s ^ 3) * hε
    · show 0 + (s ^ 3 * 0 + s ^ 2 * -3) = _
      linear_combination (3 * s ^ 2) * hε
  have h0 : h 0 = 0 := tendsto_nhds_unique (hh.continuousAt.tendsto.comp hc)
    (tendsto_const_nhds.congr' (hz.mono fun s hs => hs.symm))
  obtain ⟨e1, e0⟩ := ComplementaryLemmas.fderiv_eq_zero_of_cusp (hh.of_le (by norm_cast))
    (hz.mono fun s hs => hs.trans h0.symm)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = (-((ε : ℤ) : ℝ) * v 0 / 2) • ![-2 * ((ε : ℤ) : ℝ), 0] + (-v 1 / 3) • ![0, -3] := by
    ext i
    fin_cases i
    · simp
      linear_combination (-v 0) * hε
    · simp
  rw [hv, map_add, map_smul, map_smul, e0, e1]
  simp

/-- The two arcs do not continue each other: they only meet at the cusp. -/
theorem eq_of_isContinuationAt {ε ε' : ℤˣ} {p : Fin 2 → ℝ}
    (h : ComplementaryLemmas.IsContinuationAt (arc ε) (arc ε') p) : ε = ε' := by
  obtain ⟨hp, hp', h, hh, hd, hg⟩ := h
  by_contra hne
  have hcl (ε : ℤˣ) : closure (arc ε) ⊆ parabola ∩ {y | 0 ≤ -((ε : ℤ) : ℝ) * y 0} :=
    closure_minimal (fun y hy => ⟨hy.1, hy.2.le⟩)
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
  have h0 : 0 ≤ -((ε : ℤ) : ℝ) * p 0 := (hcl ε hp).2
  have h0' : 0 ≤ -((ε' : ℤ) : ℝ) * p 0 := (hcl ε' hp').2
  obtain rfl : p = 0 := eq_zero_of_mem_parabola (hcl ε hp).1 <| by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp at hne h0 h0' ⊢ <;> linarith
  exact hd (fderiv_eq_zero hh (hg.mono fun q hq h => hq (Or.inl h)))

/-! ### The sheets -/

/-- The sheet datum of the plane as one chart of cusp type. -/
def sheetData {S S'' : Type} (c : CuspSheetData S S'') :
    SheetData graphic.locus graphic.kindIn (fun _ : Unit => (univ : Set (Fin 2 → ℝ))) where
  loc := fun _ => .cusp c (n := 0) Fin.elim0 fun k => k.elim0
  kind_loc := fun _ => kindIn_univ.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- The arcs of the chart: the left arc carries the first map of the cusp sheet data, the right arc
the second. -/
def arcData {S S'' : Type} (c : CuspSheetData S S'') :
    (sheetData c).ArcData graphic.smoothFold graphic.foldIndex where
  wall := fun _ (ε : ℤˣ) _ => .inl (if ε = 1 then 0 else 1, Fin.elim0)
  lower_side := fun _ (ε : ℤˣ) p hp C hC =>
    (sideEquiv_of_isSideAt ((smoothFold_eq ε).subset hp.2) hC).trans
      (Prod.ext (decide_eq_false (units_ne_neg_self ε).symm) rfl)
  upper_side := fun _ (ε : ℤˣ) p hp C hC =>
    (sideEquiv_of_isSideAt ((smoothFold_eq ε).subset hp.2) hC).trans
      (Prod.ext (decide_eq_true rfl) rfl)
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s => congrFun (FoldLine.isInclAt_unique he he') s
  wall_injOn := fun _ ⟨(ε : ℤˣ), C⟩ _ ⟨(ε' : ℤˣ), C'⟩ h => .inl <| by
    have h : (if ε = 1 then (0 : Fin 2) else 1) = if ε' = 1 then 0 else 1 :=
      congrArg Prod.fst (Sum.inl_injective h)
    have hε : ε = ε' := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp at h ⊢
    subst hε
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C'
    have hA : arc ε ⊆ univ ∩ graphic.smoothFold ε :=
      (smoothFold_eq ε).symm.subset.trans (univ_inter _).symm.subset
    exact Sigma.ext rfl (heq_of_eq (FoldLine.mk_eq_mk_of_mem (isPreconnected_arc ε) hA
      ((smoothFold_eq ε).subset p.2.2) ((smoothFold_eq ε).subset q.2.2)))
  wall_branch := fun _ ⟨(ε : ℤˣ), C⟩ ⟨(ε' : ℤˣ), C'⟩ p _ h => by
    rw [componentSet_eq, componentSet_eq] at h
    exact congrArg (fun ε : ℤˣ => if ε = 1 then (0 : Fin 2) else 1) (eq_of_isContinuationAt h)

/-! ### The chart -/

/-- The prism over the plane is a normal-coordinate neighbourhood of a cusp. -/
theorem isModelNbhd :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism univ univ) [SingularityType.cusp.normalForm 1] := by
  refine ⟨0, ⟨mem_univ _, mem_univ _⟩, id, SwapCharts.isFlagChartAt_id 0, rfl, contDiffOn_id,
    injOn_id _, ?_, fun ε => ?_⟩
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left, image_id]
    rw [locus_eq, prism_parabola]
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left, image_id]
    rw [foldLocus_eq, prism_arc]

/-- The sheet data of the cusp graphic given by cusp sheet data, for the cover of the plane by
itself. -/
def sheetData2D {S S'' : Type} (c : CuspSheetData S S'') :
    SheetData2D graphic (fun _ : Unit => (univ : Set (Fin 2 → ℝ))) :=
  { toSheetData := sheetData c
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => convex_univ.contractibleSpace univ_nonempty
    model := fun _ => ⟨[SingularityType.cusp.normalForm 1], by
      rw [kindIn_univ]
      exact ⟨1, rfl⟩, isModelNbhd⟩
    arcs := arcData c }

end GenericMap.PlanarCusp

end
