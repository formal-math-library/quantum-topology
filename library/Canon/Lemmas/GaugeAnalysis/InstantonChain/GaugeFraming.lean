/-
Framings of the operators of the singular Floer complex carried along gauge transformations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.InstantonFloer.SobolevSections.Conjugation
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed

/-!
# Gauge transformations and framings

Conjugation by a gauge transformation over an open part `V` of the sphere is an isometry of the
weighted spaces of sections over `ℝ × V` that intertwines the operators of a connection and of its
transform.  So it carries framings to framings and keeps their relative signs.

## Main results

* `GaugeAnalysis.InstantonChain.isFraming_transport`: framings go to framings.
* `GaugeAnalysis.InstantonChain.signGerm_transport`: relative signs are kept.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric SingularInstanton FloerAnalysis.Orientation MeasureTheory Filter

noncomputable section

namespace GaugeAnalysis.InstantonChain

variable {U V : Set ℍ[ℝ]} {G : Gram} {g : ℍ[ℝ] → ℍ[ℝ]}

/-- Conjugation by a product is the composite of the conjugations. -/
theorem gaugeConj_mul (g h : ℍ[ℝ] → ℍ[ℝ]) :
    gaugeConj (fun y => g y * h y) = gaugeConj h ∘ gaugeConj g ∧
      gaugeConj (fun y => g y * h y)⁻¹ = gaugeConj g⁻¹ ∘ gaugeConj h⁻¹ := by
  constructor <;> funext u t <;> refine Prod.ext ?_ ?_ <;> funext <;>
    simp [gaugeConj, mul_assoc]

/-- The inverse of a gauge transformation is a gauge transformation. -/
theorem inv_mem_gaugeGroup (hg : g ∈ gaugeGroup V) : g⁻¹ ∈ gaugeGroup V := by
  refine ⟨(star_mem_gaugeGroup hg).1.congr fun y hy => ?_, fun x hx => ?_⟩
  · exact inv_eq_star (hg.2 _ hy)
  · rw [Pi.inv_apply, norm_inv, hg.2 x hx, inv_one]

/-- Conjugation keeps the imaginary quaternions. -/
theorem re_conj_eq_zero (q : ℍ[ℝ]) {x : ℍ[ℝ]} (hx : x.re = 0) : (q⁻¹ * x * q).re = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    have e : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
      simp only [Quaternion.re_mul]; ring
    rw [e, ← mul_assoc, h, one_mul, hx]

/-- A path of pairs that vanishes outside `V`. -/
def IsSupportedOn (V : Set ℍ[ℝ]) (u : PairPath) : Prop :=
  ∀ t x, x ∉ V → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0

theorem isSupportedOn_of_mem_testPairs {φ : PairPath} (hφ : φ ∈ testPairs V) :
    IsSupportedOn V φ := by
  rw [← testSections_cylinderData V 0] at hφ
  obtain ⟨-, -, -, K, -, hK, h0⟩ := hφ
  exact fun t x hx => h0 t x fun h => hx (hK _ h)

/-- The values of a path operator vanish outside `V`. -/
theorem isSupportedOn_transitionOperator (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ)
    (v : Fin 3 → ℍ[ℝ] → ℝ) (B : ℝ → Form) (s : ℝ → ℝ) (u : PairPath) :
    IsSupportedOn V (transitionOperator V G f v B s u) :=
  fun _ _ hx => ⟨Set.indicator_of_notMem hx _, fun _ => Set.indicator_of_notMem hx _⟩

/-- Conjugation by a gauge transformation and by its inverse undo each other on paths supported
on `V`. -/
theorem IsSupportedOn.gaugeConj_inv {u : PairPath} (hu : IsSupportedOn V u)
    (hg : g ∈ gaugeGroup V) :
    gaugeConj g⁻¹ (gaugeConj g u) = u ∧ gaugeConj g (gaugeConj g⁻¹ u) = u := by
  constructor <;> funext t <;>
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ V
  all_goals first
    | have h0 : g x ≠ 0 := fun e => by simpa [e] using hg.2 x hx
      simp [gaugeConj, mul_assoc, h0]
    | simp [gaugeConj, (hu t x hx).1, (hu t x hx).2]

/-- Conjugation of a path supported on `V` depends only on the values over `V`. -/
theorem IsSupportedOn.gaugeConj_congr {u : PairPath} (hu : IsSupportedOn V u) {h : ℍ[ℝ] → ℍ[ℝ]}
    (he : ∀ x ∈ V, ∀ y, (g x)⁻¹ * y * g x = (h x)⁻¹ * y * h x) : gaugeConj g u = gaugeConj h u := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;> simp only [gaugeConj]
  · exact he x hx _
  · simp [(hu t x hx).1]
  · exact he x hx _
  · simp [(hu t x hx).2 a]

/-- The integral against a path supported on `V` of a conjugate depends only on the values over
`V`. -/
theorem IsSupportedOn.integralAgainst_congr {η : PairPath} (hη : IsSupportedOn V η)
    {h : ℍ[ℝ] → ℍ[ℝ]} (he : ∀ x ∈ V, ∀ y, (g x)⁻¹ * y * g x = (h x)⁻¹ * y * h x) (u : PairPath) :
    integralAgainst η (gaugeConj g u) = integralAgainst η (gaugeConj h u) := by
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hx : toQuaternion p.2 ∈ V
  · simp only [valueAt, gaugeConj, he _ hx]
  · simp only [valueAt, (hη p.1 _ hx).1, (hη p.1 _ hx).2, inner_zero_left]

open Classical in
/-- The function `g` on `V`, extended by one. -/
def extendOne (V : Set ℍ[ℝ]) (g : ℍ[ℝ] → ℍ[ℝ]) (x : ℍ[ℝ]) : ℍ[ℝ] := if x ∈ V then g x else 1

theorem extendOne_of_mem {x : ℍ[ℝ]} (hx : x ∈ V) : extendOne V g x = g x := if_pos hx

theorem extendOne_inv : extendOne V g⁻¹ = (extendOne V g)⁻¹ := by
  funext x
  by_cases hx : x ∈ V <;> simp [extendOne, hx]

/-- Conjugation by a gauge transformation and by its extension by one agree over `V`. -/
theorem conj_extendOne {x : ℍ[ℝ]} (hx : x ∈ V) (y : ℍ[ℝ]) :
    (g x)⁻¹ * y * g x = (extendOne V g x)⁻¹ * y * extendOne V g x ∧
      (g⁻¹ x)⁻¹ * y * g⁻¹ x = ((extendOne V g)⁻¹ x)⁻¹ * y * (extendOne V g)⁻¹ x := by
  simp only [Pi.inv_apply, extendOne_of_mem hx, and_self]

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)

include hU hV in
/-- A gauge transformation over `V`, extended by one, is a measurable field of unit quaternions. -/
theorem isUnitField_extendOne (hg : g ∈ gaugeGroup V) : IsUnitField (extendOne V g) where
  norm_eq_one x := by
    unfold extendOne
    split_ifs with hx
    · exact hg.2 x hx
    · exact norm_one
  measurable := by
    classical
    have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => toQuaternion p.2 :=
      continuous_toQuaternion.comp continuous_snd
    have hm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V} := by
      rw [hV]
      exact (hU.preimage hq).measurableSet.inter (isClosed_sphere.preimage hq).measurableSet
    have hc : ContinuousOn g V :=
      SmoothOn.continuousOn hg.1 (hV ▸ Set.inter_subset_right)
    refine (AEStronglyMeasurable.piecewise hm ((hc.comp hq.continuousOn
      fun p hp => hp).aestronglyMeasurable hm) (aestronglyMeasurable_const (b := (1 : ℍ[ℝ])))).congr
        (Eventually.of_forall fun p => ?_)
    simp only [Set.piecewise, extendOne, Function.comp_apply, Set.mem_ofPred_eq]

variable (hg : g ∈ gaugeGroup V)
include hU hV hg

/-- Conjugation by a gauge transformation keeps the smooth sections with compact support. -/
theorem gaugeConj_mem_testPairs {φ : PairPath} (hφ : φ ∈ testPairs V) :
    gaugeConj g φ ∈ testPairs V := by
  have hs : ∀ {h : ℍ[ℝ] → ℍ[ℝ]}, h ∈ gaugeGroup V → ∀ {p : ℝ × ℍ[ℝ]}, ‖p.2‖⁻¹ • p.2 ∈ V →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => h (‖q.2‖⁻¹ • q.2)) p := fun hh p hp =>
    SmoothOn.contDiffAt_cylinder hU hV hh.1 p hp
  have key : ∀ {ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]}, ψ ∈ testFunctions V →
      (fun t x => (g x)⁻¹ * ψ t x * g x) ∈ testFunctions V := fun hψ =>
    map_mem_testFunctions (F := fun _ x y => (g x)⁻¹ * y * g x)
      (fun hp h => ((hs (inv_mem_gaugeGroup hg) hp).mul h).mul (hs hg hp)) (fun _ _ => by simp)
      (fun _ x _ hy => re_conj_eq_zero (g x) hy) hψ
  exact ⟨key hφ.1, fun a => key (hφ.2 a)⟩

/-- A border of smooth sections with compact support is carried to one. -/
theorem isTestBorder_transport {b : Border PairPath PairPath}
    (hb : (cylinderData V G).IsTestBorder b) :
    (cylinderData V G).IsTestBorder (b.transport (gaugeConj g) (gaugeConj g⁻¹)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h1, h2⟩ := hb
  have ht := testSections_cylinderData V G
  refine ⟨fun j => ht ▸ gaugeConj_mem_testPairs hU hV hg (ht ▸ h1 j), fun i => ?_⟩
  obtain ⟨η, hη, e⟩ := h2 i
  rw [ht] at hη
  refine ⟨gaugeConj g η, ht ▸ gaugeConj_mem_testPairs hU hV hg hη, funext fun u => ?_⟩
  have hu := isUnitField_extendOne hU hV hg
  have e1 := (isSupportedOn_of_mem_testPairs hη).integralAgainst_congr (g := g⁻¹)
    (h := (extendOne V g)⁻¹) (fun x hx y => (conj_extendOne hx y).2) u
  rw [hu.inv.integralAgainst_gaugeConj, inv_inv, ← (isSupportedOn_of_mem_testPairs hη).gaugeConj_congr
    fun x hx y => (conj_extendOne hx y).1] at e1
  exact e1.symm.trans (congrFun e (gaugeConj g⁻¹ u))

/-- The border of classes of a border carried along a gauge transformation. -/
theorem classBorder_transport {b : Border PairPath PairPath}
    (hb : (cylinderData V G).IsTestBorder b) :
    classBorder (b.transport (gaugeConj g) (gaugeConj g⁻¹)) =
      (classBorder b).transport (isUnitField_extendOne hU hV hg).conj
        (isUnitField_extendOne hU hV hg).inv.conj := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h1, h2⟩ := hb
  have hu := isUnitField_extendOne hU hV hg
  have ht := testSections_cylinderData V G
  have eψ : (fun j => toClass (gaugeConj g (ψ j))) = fun j => hu.conj (toClass (ψ j)) := by
    funext j
    rw [hu.conj_toClass, (isSupportedOn_of_mem_testPairs (ht ▸ h1 j)).gaugeConj_congr
      fun x hx y => (conj_extendOne hx y).1]
  have eQ : (fun u => Q (gaugeConj g⁻¹ (ofClass u))) = fun u => Q (ofClass (hu.inv.conj u)) := by
    funext u i
    obtain ⟨η, hη, e⟩ := h2 i
    rw [ht] at hη
    have e1 := congrFun e (gaugeConj g⁻¹ (ofClass u))
    have e2 := congrFun e (ofClass (hu.inv.conj u))
    refine e1.symm.trans (Eq.trans ?_ e2)
    rw [SingularInstanton.integralAgainst_congr η (hu.inv.valueAt_conj u)]
    exact (isSupportedOn_of_mem_testPairs hη).integralAgainst_congr (g := g⁻¹)
      (h := (extendOne V g)⁻¹) (fun x hx y => (conj_extendOne hx y).2) _
  exact congrArg (Sigma.mk m) (congrArg (Sigma.mk n) (Prod.ext eψ (Prod.ext eQ rfl)))

omit hU hV hg in
/-- Conjugation by unit quaternions keeps the weighted norm. -/
theorem normSq_conj (hu : IsUnitField g) (ε : ℝ) (u : SectionClass) :
    (cylinderData V G).normSq (cylinderData V G).norm ε (hu.conj u) =
      (cylinderData V G).normSq (cylinderData V G).norm ε u := by
  refine lintegral_congr_ae ((hu.valueAt_conj u).mono fun p hp => ?_)
  have h1 : (ofClass (hu.conj u) p.1).1 (toQuaternion p.2) =
      (gaugeConj g (ofClass u) p.1).1 (toQuaternion p.2) := congrArg Prod.fst hp
  have h2 : ∀ a, (ofClass (hu.conj u) p.1).2 a (toQuaternion p.2) =
      (gaugeConj g (ofClass u) p.1).2 a (toQuaternion p.2) := fun a =>
    congrFun (congrArg Prod.snd hp) a
  have e : pairNorm G (ofClass (hu.conj u) p.1) (toQuaternion p.2) =
      pairNorm G (ofClass u p.1) (toQuaternion p.2) := by
    have hn := hu.norm_eq_one (toQuaternion p.2)
    simp only [pairNorm, h1, h2, gaugeConj, inner_conj hn, norm_mul, norm_inv, hn, inv_one, one_mul,
      mul_one]
  show ENNReal.ofReal (_ * _ * pairNorm G (ofClass (hu.conj u) p.1) (toQuaternion p.2) ^ 2) = _
  rw [e]
  rfl

omit hU hV hg in
/-- Conjugation by unit quaternions keeps the square integrable sections. -/
theorem conj_mem_values (hu : IsUnitField g) {ε : ℝ} {u : SectionClass}
    (h : u ∈ (cylinderData V G).values ε) : hu.conj u ∈ (cylinderData V G).values ε := by
  refine ⟨?_, (normSq_conj hu ε u).trans_lt h.2⟩
  filter_upwards [h.1, hu.valueAt_conj u] with p hp he
  rw [valueAt_ofClass] at he
  have e : u p = valueAt (ofClass u) p := (valueAt_ofClass u p).symm
  rw [e] at hp
  rw [he]
  refine ⟨re_conj_eq_zero _ hp.1, fun a => re_conj_eq_zero _ (hp.2.1 a), fun hx => ?_⟩
  have h0 := hp.2.2 hx
  have h1 : (ofClass u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst h0
  have h2 : ∀ a, (ofClass u p.1).2 a (toQuaternion p.2) = 0 := fun a =>
    congrFun (congrArg Prod.snd h0) a
  refine Prod.ext ?_ (funext fun a => ?_) <;> simp [valueAt, gaugeConj, h1, h2]

section Image

variable {D D' : PairPath → PairPath} (hD : ∀ φ, IsSupportedOn V (D φ))
  (hcomm : ∀ φ ∈ testPairs V, D' (gaugeConj g φ) = gaugeConj g (D φ)) {ε : ℝ} {u w : SectionClass}
include hD hcomm

/-- Conjugation by a gauge transformation carries images to images. -/
theorem isImage_conj (h : (cylinderData V G).IsImage D ε u w) :
    (cylinderData V G).IsImage D' ε ((isUnitField_extendOne hU hV hg).conj u)
      ((isUnitField_extendOne hU hV hg).conj w) := by
  have hu := isUnitField_extendOne hU hV hg
  have ht := testSections_cylinderData V G
  obtain ⟨h1, h2, φ, hφ, h3, h4⟩ := h
  have hc : ∀ {ψ : PairPath}, IsSupportedOn V ψ →
      toClass (gaugeConj g ψ) = hu.conj (toClass ψ) := fun hψ => by
    rw [hu.conj_toClass, hψ.gaugeConj_congr fun x hx y => (conj_extendOne hx y).1]
  refine ⟨conj_mem_values hu h1, conj_mem_values hu h2, fun n => gaugeConj g (φ n),
    fun n => ht ▸ gaugeConj_mem_testPairs hU hV hg (ht ▸ hφ n), h3.congr fun n => ?_,
    h4.congr fun n => ?_⟩
  · rw [hc (isSupportedOn_of_mem_testPairs (ht ▸ hφ n)), ← map_sub]
    exact (normSq_conj hu ε _).symm
  · rw [hcomm _ (ht ▸ hφ n), hc (hD _), ← map_sub]
    exact (normSq_conj hu ε _).symm

end Image

section Transport

variable {D D' : PairPath → PairPath} (hD : ∀ φ, IsSupportedOn V (D φ))
  (hD' : ∀ φ, IsSupportedOn V (D' φ))
  (hcomm : ∀ φ ∈ testPairs V, D' (gaugeConj g φ) = gaugeConj g (D φ)) {ε : ℝ} {u w : SectionClass}
include hD hcomm

/-- The operators correspond under the inverse gauge transformation, too. -/
theorem comm_inv : ∀ φ ∈ testPairs V, D (gaugeConj g⁻¹ φ) = gaugeConj g⁻¹ (D' φ) := by
  intro φ hφ
  have h := hcomm _ (gaugeConj_mem_testPairs hU hV (inv_mem_gaugeGroup hg) hφ)
  rw [((isSupportedOn_of_mem_testPairs hφ).gaugeConj_inv hg).2] at h
  rw [h, ((hD _).gaugeConj_inv hg).1]

include hD' in
theorem isImage_conj_iff : (cylinderData V G).IsImage D' ε ((isUnitField_extendOne hU hV hg).conj u)
    ((isUnitField_extendOne hU hV hg).conj w) ↔ (cylinderData V G).IsImage D ε u w := by
  refine ⟨fun h => ?_, isImage_conj hU hV hg hD hcomm⟩
  have h' := isImage_conj hU hV (inv_mem_gaugeGroup hg) hD' (comm_inv hU hV hg hD hcomm) h
  have e : (isUnitField_extendOne hU hV (inv_mem_gaugeGroup hg)).conj =
      (isUnitField_extendOne hU hV hg).inv.conj :=
    IsUnitField.conj_congr _ _ extendOne_inv
  rwa [e, ((isUnitField_extendOne hU hV hg).conj_inv_conj _).1,
    ((isUnitField_extendOne hU hV hg).conj_inv_conj _).1] at h'

include hD'

/-- The closure of the transformed operator on a conjugate. -/
theorem domain_conj : (isUnitField_extendOne hU hV hg).conj u ∈ (cylinderData V G).domain D' ε ↔
    u ∈ (cylinderData V G).domain D ε := by
  have hu := isUnitField_extendOne hU hV hg
  constructor
  · rintro ⟨w, hw⟩
    rw [← (hu.conj_inv_conj w).2] at hw
    exact ⟨_, (isImage_conj_iff hU hV hg hD hD' hcomm).1 hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (isImage_conj_iff hU hV hg hD hD' hcomm).2 hw⟩

variable (hDc : (cylinderData V G).IsClosable D)
include hDc

/-- The transformed operator is closable. -/
theorem isClosable_conj : (cylinderData V G).IsClosable D' := by
  have hu := isUnitField_extendOne hU hV hg
  have ht := testSections_cylinderData V G
  have e : ∀ φ ∈ testPairs V, D' φ = gaugeConj g (D (gaugeConj g⁻¹ φ)) := fun φ hφ => by
    rw [comm_inv hU hV hg hD hcomm φ hφ, ((hD' φ).gaugeConj_inv hg).2]
  have hi : ∀ φ ∈ testPairs V, gaugeConj g⁻¹ φ ∈ testPairs V := fun φ hφ =>
    gaugeConj_mem_testPairs hU hV (inv_mem_gaugeGroup hg) hφ
  have hl : ∀ (h : ℍ[ℝ] → ℍ[ℝ]) (φ ψ : PairPath) (c : ℝ),
      gaugeConj h (φ + c • ψ) = gaugeConj h φ + c • gaugeConj h ψ := by
    intro h φ ψ c
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [gaugeConj, mul_add, add_mul]
  refine { map_add_smul := fun φ hφ ψ hψ c => ?_, measurable := fun φ hφ => ?_,
           supported := fun φ _ p hp => ?_, eq_zero_of_isImage := fun ε w hw => ?_ }
  · have hs := SobolevData.add_smul_mem_testSections hφ hψ c
    rw [ht] at hφ hψ hs
    rw [e _ hs, e _ hφ, e _ hψ, hl, hDc.map_add_smul _ (ht ▸ hi _ hφ) _ (ht ▸ hi _ hψ), hl]
  · rw [ht] at hφ
    rw [e _ hφ, (hD _).gaugeConj_congr fun x hx y => (conj_extendOne hx y).1]
    exact hu.measurable_gaugeConj (hDc.measurable _ (ht ▸ hi _ hφ))
  · obtain ⟨h1, h2⟩ := hD' φ p.1 (toQuaternion p.2) hp
    exact Prod.ext h1 (funext h2)
  · have h0 : (cylinderData V G).IsImage D' ε (hu.conj 0) (hu.conj (hu.inv.conj w)) := by
      rwa [map_zero, (hu.conj_inv_conj w).2]
    have h := hDc.eq_zero_of_isImage ε _ ((isImage_conj_iff hU hV hg hD hD' hcomm).1 h0)
    rw [← (hu.conj_inv_conj w).2, h, map_zero]

variable (hN : (cylinderData V G).IsQuadratic (cylinderData V G).norm)
include hN

/-- The values of the closure of the transformed operator. -/
theorem extend_conj (hu : u ∈ (cylinderData V G).domain D ε) :
    (cylinderData V G).extend D' ε ((isUnitField_extendOne hU hV hg).conj u) =
      (isUnitField_extendOne hU hV hg).conj ((cylinderData V G).extend D ε u) := by
  have hDc' := isClosable_conj hU hV hg hD hD' hcomm hDc
  obtain ⟨w, hw⟩ := hu
  rw [SobolevData.extend_eq hN hN hDc.toIsTestOperator (hDc.eq_zero_of_isImage ε) hw]
  exact SobolevData.extend_eq hN hN hDc'.toIsTestOperator (hDc'.eq_zero_of_isImage ε)
    ((isImage_conj_iff hU hV hg hD hD' hcomm).2 hw)

omit hD hD' hcomm hDc hN in
/-- A form that integrates against a smooth section with compact support is one after a gauge
transformation. -/
theorem comp_conj_mem_forms {q : SectionClass → ℝ} (hq : q ∈ (cylinderData V G).forms) :
    (fun u => q ((isUnitField_extendOne hU hV hg).inv.conj u)) ∈ (cylinderData V G).forms ∧
      (fun u => q ((isUnitField_extendOne hU hV hg).conj u)) ∈ (cylinderData V G).forms := by
  have hu := isUnitField_extendOne hU hV hg
  have ht := testSections_cylinderData V G
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  rw [ht] at hη
  have hs := isSupportedOn_of_mem_testPairs hη
  constructor
  · refine ⟨_, ⟨gaugeConj g η, ht ▸ gaugeConj_mem_testPairs hU hV hg hη, rfl⟩, funext fun u => ?_⟩
    show integralAgainst η (ofClass (hu.inv.conj u)) = _
    rw [SingularInstanton.integralAgainst_congr η (hu.inv.valueAt_conj u),
      hu.inv.integralAgainst_gaugeConj, inv_inv, ← hs.gaugeConj_congr (g := g)
        (h := extendOne V g) fun x hx y => (conj_extendOne hx y).1]
  · refine ⟨_, ⟨gaugeConj g⁻¹ η, ht ▸ gaugeConj_mem_testPairs hU hV (inv_mem_gaugeGroup hg) hη,
      rfl⟩, funext fun u => ?_⟩
    show integralAgainst η (ofClass (hu.conj u)) = _
    rw [SingularInstanton.integralAgainst_congr η (hu.valueAt_conj u),
      hu.integralAgainst_gaugeConj, hs.gaugeConj_congr (g := g⁻¹) (h := (extendOne V g)⁻¹)
        fun x hx y => (conj_extendOne hx y).2]

/-- The change of sections of a gauge transformation. -/
def sectionChange (ε : ℝ) : SectionChange
    (SobolevData.domainSubmodule hN hN hDc.toIsTestOperator ε) (hN.squareSubmodule ε)
    (cylinderData V G).forms (SobolevData.domainSubmodule hN hN
      (isClosable_conj hU hV hg hD hD' hcomm hDc).toIsTestOperator ε) (hN.squareSubmodule ε)
    (cylinderData V G).forms where
  out := (isUnitField_extendOne hU hV hg).conj
  back := (isUnitField_extendOne hU hV hg).inv.conj
  bijOn_out := ⟨fun _ h => conj_mem_values _ h,
    (Function.LeftInverse.injective fun u =>
      ((isUnitField_extendOne hU hV hg).conj_inv_conj u).1).injOn,
    fun u h => ⟨_, conj_mem_values (isUnitField_extendOne hU hV hg).inv h,
      ((isUnitField_extendOne hU hV hg).conj_inv_conj u).2⟩⟩
  bijOn_back := ⟨fun u h => (domain_conj hU hV hg hD hD' hcomm).1 (by
      rwa [((isUnitField_extendOne hU hV hg).conj_inv_conj u).2]),
    (Function.LeftInverse.injective fun u =>
      ((isUnitField_extendOne hU hV hg).conj_inv_conj u).2).injOn,
    fun u h => ⟨_, (domain_conj hU hV hg hD hD' hcomm).2 h,
      ((isUnitField_extendOne hU hV hg).conj_inv_conj u).1⟩⟩
  form_mem _ hq := (comp_conj_mem_forms hU hV hg hq).1
  exists_form q' hq' := ⟨_, (comp_conj_mem_forms hU hV hg hq').2, fun u _ =>
    congrArg q' ((isUnitField_extendOne hU hV hg).conj_inv_conj u).2.symm⟩

theorem intertwines_sectionChange (ε : ℝ) :
    (sectionChange hU hV hg hD hD' hcomm hDc hN ε).Intertwines ((cylinderData V G).extend D ε)
      ((cylinderData V G).extend D' ε) where
  isLinearMap := SobolevData.isLinearMap_extend hN hN hDc.toIsTestOperator
    (hDc.eq_zero_of_isImage ε)
  mapsTo := fun u ⟨w, hw⟩ => by
    rw [SobolevData.extend_eq hN hN hDc.toIsTestOperator (hDc.eq_zero_of_isImage ε) hw]
    exact hw.2.1
  eq u hu := by
    have h := extend_conj hU hV hg hD hD' hcomm hDc hN (u := (isUnitField_extendOne hU hV hg).inv.conj u)
      ((domain_conj hU hV hg hD hD' hcomm).1 (by
        rwa [((isUnitField_extendOne hU hV hg).conj_inv_conj u).2]))
    rwa [((isUnitField_extendOne hU hV hg).conj_inv_conj u).2] at h

/-- A gauge transformation carries framings to framings. -/
theorem isFraming_transport {b : Border PairPath PairPath}
    (hb : (cylinderData V G).IsFraming D b) :
    (cylinderData V G).IsFraming D' (b.transport (gaugeConj g) (gaugeConj g⁻¹)) := by
  refine ⟨isTestBorder_transport hU hV hg hb.1, hb.2.mono fun ε h => ?_⟩
  rw [classBorder_transport hU hV hg hb.1]
  exact (sectionChange hU hV hg hD hD' hcomm hDc hN ε).isFraming
    (intertwines_sectionChange hU hV hg hD hD' hcomm hDc hN ε) h

/-- A gauge transformation keeps the relative signs of framings. -/
theorem signGerm_transport {b c : Border PairPath PairPath}
    (hb : (cylinderData V G).IsFraming D b) (hc : (cylinderData V G).IsFraming D c) :
    (cylinderData V G).signGerm D' (b.transport (gaugeConj g) (gaugeConj g⁻¹))
        (c.transport (gaugeConj g) (gaugeConj g⁻¹)) = (cylinderData V G).signGerm D b c := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [hb.2, hc.2] with ε h1 h2
  rw [classBorder_transport hU hV hg hb.1, classBorder_transport hU hV hg hc.1]
  exact (sectionChange hU hV hg hD hD' hcomm hDc hN ε).relSign_transport
    (intertwines_sectionChange hU hV hg hD hD' hcomm hDc hN ε) h1 h2

end Transport

end GaugeAnalysis.InstantonChain
