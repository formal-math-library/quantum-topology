/-
The marking of a bundle by the arc of a Hopf link.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Lift
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Jump
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameLift
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions

/-!
# Markings by the arc of a Hopf link

On a ball with a Hopf link a bifold bundle may have a frame which becomes continuous when it is
turned by the signs of the square roots of two functions, the zeros of which are the link.  Off the
arc that joins the two circles, this bundle has a lift to determinant one with monodromy `-1` round
the arc.

## Main definition

* `FurtherProofs.Orbifold.Official.IsHopfFrame P O h G`: the frames.

## Main result

* `FurtherProofs.Orbifold.Official.IsHopfFrame.exists_isMarking`: the marking.
-/

open scoped Topology Quaternion
open Set Metric InstantonWeb GaugeAnalysis
open GaugeAnalysis.EmptyWebFlat hiding rootSign
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (exists_continuousOn_lifts)
open FurtherProofs.WebHomology (hopfFunctions isHopfMap_hopfFunctions)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-! ### Signs of roots -/

private theorem xor_rootSign {u v : ℂ} (h : u ^ 2 = v ^ 2) (hv : v ≠ 0) :
    Bool.xor (rootSign u = -1) (rootSign v = -1) = opposite u v := by
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 h
  · rw [Bool.xor_self, opposite_self]
  · have h1 : rootSign (-v) = -rootSign v := by simpa using rootSign_mul (a := -1) (.inr hv)
    rw [opposite_neg_self hv, h1]
    obtain h2 | h2 := Int.units_eq_one_or (rootSign v) <;> simp [h2]

private theorem ne_zero_of_mem_branchDomain {b : Bool} {z : ℂ} (h : z ∈ branchDomain b) :
    z ≠ 0 := by
  rintro rfl
  cases b <;> simp [branchDomain] at h

/-- The signs of two branches of a root differ below the real line, if just one is the main one. -/
private theorem xor_branch {b c : Bool} {z : ℂ} (hb : z ∈ branchDomain b)
    (hc : z ∈ branchDomain c) :
    Bool.xor (rootSign (branch b z) = -1) (rootSign (branch c z) = -1) =
      Bool.xor (b && lowerHalf z) (c && lowerHalf z) := by
  have h0 : branch c z ≠ 0 := fun h => ne_zero_of_mem_branchDomain hb (by
    rw [← branch_sq c z, h, zero_pow two_ne_zero])
  rw [xor_rootSign ((branch_sq b z).trans (branch_sq c z).symm) h0]
  have h1 (h : z ∈ branchDomain true) (h' : z ∈ branchDomain false) : z.im ≠ 0 := fun h2 => by
    simp only [branchDomain, Complex.mem_slitPlane_iff, mem_ofPred_eq] at h h'
    simp [h2] at h h'
    linarith
  cases b <;> cases c
  · rw [opposite_self, Bool.xor_self]
  · rw [opposite_comm]
    simpa [branch, lowerHalf] using opposite_mainRoot_upperRoot (h1 hc hb)
  · simpa [branch, lowerHalf] using opposite_mainRoot_upperRoot (h1 hb hc)
  · rw [opposite_self, Bool.xor_self]

/-- The rotation of the signs of branches of two roots. -/
private def branchTurn (b c : Bool) (v : ℂ × ℂ) : End3 :=
  kleinTurn (rootSign (branch b v.1) = -1) (rootSign (branch c v.2) = -1)

/-- The sign of a continuous root differs from that of a branch by a constant near a point. -/
private theorem eventually_rootSign_branch {X : Type*} [TopologicalSpace X] {x : X} {r f : X → ℂ}
    (hr : ContinuousAt r x) (hf : ContinuousAt f x) (h : ∀ᶠ y in 𝓝 x, r y ^ 2 = f y) {b : Bool}
    (hb : f x ∈ branchDomain b) : ∃ d : Bool, ∀ᶠ y in 𝓝 x,
      decide (rootSign (branch b (f y)) = -1) = Bool.xor (rootSign (r y) = -1) d := by
  have h0 : branch b (f x) ≠ 0 := fun h1 => ne_zero_of_mem_branchDomain hb (by
    rw [← branch_sq b (f x), h1, zero_pow two_ne_zero])
  have h1 : r x ^ 2 = branch b (f x) ^ 2 := h.self_of_nhds.trans (branch_sq b (f x)).symm
  have h2 : ContinuousAt (fun y => branch b (f y)) x :=
    ContinuousAt.comp (g := branch b) (continuousAt_branch hb) hf
  have h3 : r x ≠ 0 := fun h4 => pow_ne_zero 2 h0 (by rw [← h1, h4, zero_pow two_ne_zero])
  refine ⟨opposite (r x) (branch b (f x)), ?_⟩
  filter_upwards [h, h2.eventually_ne h0, eventually_opposite_eq hr h2
    ⟨h3, h0, 1, one_pos, by rw [h1, Complex.ofReal_one, one_mul]⟩] with y h5 h6 h7
  rw [← h7, ← xor_rootSign (h5.trans (branch_sq b (f y)).symm) h6, ← Bool.xor_assoc, Bool.xor_self,
    Bool.false_xor]

/-! ### Frames over the regions -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The rotations `G` are a frame of the bundle `P` over the regular points in `O`, which is not
continuous: near each point it becomes so when it is turned by the signs of continuous square roots
of the functions `h`. -/
structure IsHopfFrame (P : BifoldBundle A) (O : Set M) (h : M → ℂ × ℂ) (G : FrameZeroForm A) :
    Prop where
  isRotation {i x} : A.IsRegularPoint i x → A.chart i x ∈ O → IsRotation (G i x)
  mul_eq {i j x y} : A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
    A.chart i x ∈ O → P.transition i j x y * G i x = G j y
  exists_root {i x} : A.IsRegularPoint i x → A.chart i x ∈ O → ∃ r : Coord n → ℂ × ℂ,
    ContinuousAt r x ∧ (∀ᶠ y in 𝓝 x, ((r y).1 ^ 2, (r y).2 ^ 2) = h (A.chart i y)) ∧
      ContinuousAt (fun y => G i y * kleinTurn (rootSign (r y).1 = -1) (rootSign (r y).2 = -1)) x

/-- The frame is continuous when it is turned by the signs of continuous branches of the roots. -/
private theorem IsHopfFrame.isFrameOver {O V : Set M} {h : M → ℂ × ℂ} {G : FrameZeroForm A}
    (hG : IsHopfFrame P O h G) (hV : V ⊆ O) (hh : ∀ m ∈ V, ContinuousAt h m) {b c : Bool}
    (hb : ∀ m ∈ V, (h m).1 ∈ branchDomain b ∧ (h m).2 ∈ branchDomain c) :
    IsFrameOver P V fun i x => G i x * branchTurn b c (h (A.chart i x)) where
  isRotation hx hm := isRotation_mul (hG.isRotation hx (hV hm)) (isRotation_kleinTurn _ _)
  mul_eq hx hy e hm := by rw [← mul_assoc, hG.mul_eq hx hy e (hV hm), e]
  continuousOn i x hx := by
    obtain ⟨r, hr, hr', hc⟩ := hG.exists_root hx.1 (hV hx.2)
    have h1 : ContinuousAt (fun y => h (A.chart i y)) x := (hh _ hx.2).comp
      ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx.1.1))
    obtain ⟨d, hd⟩ := eventually_rootSign_branch hr.fst h1.fst
      (hr'.mono fun y hy => congrArg Prod.fst hy) (hb _ hx.2).1
    obtain ⟨d', hd'⟩ := eventually_rootSign_branch hr.snd h1.snd
      (hr'.mono fun y hy => congrArg Prod.snd hy) (hb _ hx.2).2
    refine ((hc.mul_const (kleinTurn d d')).congr ?_).continuousWithinAt
    filter_upwards [hd, hd'] with y h2 h3
    rw [branchTurn, h2, h3, ← kleinTurn_mul, mul_assoc]

/-! ### The standard link -/

variable {φ : OpenPartialHomeomorph M Space}

private theorem continuous_hopfFunctions : Continuous hopfFunctions :=
  isHopfMap_hopfFunctions.contMDiff.continuous

/-- Both numbers are real and positive. -/
private def IsPositivePair (v : ℂ × ℂ) : Prop :=
  (v.1.im = 0 ∧ 0 < v.1.re) ∧ v.2.im = 0 ∧ 0 < v.2.re

/-- Off the link the segment is where both functions are real and positive. -/
private theorem mem_hopfSegment_iff {x : Space} (hx : x ∉ hopfLink 1) :
    x ∈ hopfSegment 1 ↔ IsPositivePair (hopfFunctions x) := by
  rw [WebHomology.mem_hopfLink_iff, not_or] at hx
  have h1 : (hopfFunctions x).1.re = 1 / 16 - ((x 0 + 1 / 8) ^ 2 + x 1 ^ 2 + x 2 ^ 2) := rfl
  have h2 : (hopfFunctions x).2.re = (x 0 - 1 / 8) ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 / 16 := rfl
  have h3 {z : ℂ} (hz : z ≠ 0) (hz' : z.im = 0) : z.re ≠ 0 := fun h => hz (Complex.ext h hz')
  constructor
  · rintro ⟨h4, h5, h6, h7⟩
    refine ⟨⟨h5, lt_of_le_of_ne ?_ (h3 hx.1 h5).symm⟩, h4, lt_of_le_of_ne ?_ (h3 hx.2 h4).symm⟩
    · rw [h1, h4, h5]
      nlinarith
    · rw [h2, h4, h5]
      nlinarith
  · rintro ⟨⟨h5 : x 2 = 0, h6⟩, h4 : x 1 = 0, h7⟩
    rw [h1, h4, h5] at h6
    rw [h2, h4, h5] at h7
    exact ⟨h4, h5, by nlinarith, by nlinarith⟩

/-- The part of the unit ball over a region. -/
private def regionPart (φ : OpenPartialHomeomorph M Space) (a : Fin 5) : Set M :=
  φ.source ∩ φ ⁻¹' (ball 0 1 ∩ hopfFunctions ⁻¹' regionSet a)

private theorem isOpen_regionPart (a : Fin 5) : IsOpen (regionPart φ a) :=
  φ.isOpen_inter_preimage
    (isOpen_ball.inter ((isOpen_regionSet a).preimage continuous_hopfFunctions))

private theorem exists_mem_regionSet_iff {v : ℂ × ℂ} :
    (∃ a, v ∈ regionSet a) ↔ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ ¬ IsPositivePair v := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨ne_zero_of_mem_branchDomain h.1, ne_zero_of_mem_branchDomain h.2.1, ?_⟩
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [regionSet, branchDomain, Complex.mem_slitPlane_iff, mem_ofPred_eq] at h
    fin_cases a <;> simp [usesMain, h1, h3] at h <;> linarith
  · rintro ⟨h1, h2, h⟩
    have h3 {z : ℂ} (hz : z ≠ 0) (h : ¬ (z.im = 0 ∧ 0 < z.re)) : -z ∈ Complex.slitPlane := by
      by_cases h4 : z.im = 0
      · have h5 : z.re ≠ 0 := fun e => hz (Complex.ext e h4)
        exact .inl (by simpa using lt_of_le_of_ne (not_lt.1 fun e => h ⟨h4, e⟩) h5)
      · exact .inr (by simpa using h4)
    by_cases ha : v.1.im = 0 ∧ 0 < v.1.re
    · exact ⟨2, .inl ha.2, h3 h2 fun hb => h ⟨ha, hb⟩, by simp, by simp⟩
    · by_cases hb : v.2.im = 0 ∧ 0 < v.2.re
      · exact ⟨1, h3 h1 ha, .inl hb.2, by simp, by simp⟩
      · exact ⟨0, h3 h1 ha, h3 h2 hb, by simp, by simp⟩

section

variable (hφ : ball 0 1 ⊆ φ.target)
include hφ

private theorem mem_image_hopfSegment_iff {m : M} (hm : m ∈ φ.source) :
    m ∈ φ.symm '' hopfSegment 1 ↔ φ m ∈ hopfSegment 1 := by
  refine ⟨?_, fun h => ⟨φ m, h, φ.left_inv hm⟩⟩
  rintro ⟨z, hz, rfl⟩
  have h1 : ‖z‖ ^ 2 < 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    obtain ⟨h2, h3, h4, h5⟩ := hz
    simp only [Real.norm_eq_abs, sq_abs, h2, h3]
    nlinarith
  rwa [φ.right_inv (hφ (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one h1)))]

variable (hS : ∀ m ∈ φ.source ∩ φ ⁻¹' ball 0 1, m ∈ S ↔ φ m ∈ hopfLink 1)
include hS

private theorem iUnion_regionPart : ⋃ a, regionPart φ a =
    (φ.source ∩ φ ⁻¹' ball 0 1) \ (S ∪ φ.symm '' hopfSegment 1) := by
  ext m
  have h1 : m ∈ ⋃ a, regionPart φ a ↔ m ∈ φ.source ∩ φ ⁻¹' ball 0 1 ∧
      ∃ a, hopfFunctions (φ m) ∈ regionSet a := by
    simp only [mem_iUnion, regionPart, mem_inter_iff, mem_preimage, and_assoc, exists_and_left]
  rw [h1, Set.mem_sdiff, and_congr_right_iff]
  intro hm
  rw [mem_union, hS m hm, mem_image_hopfSegment_iff hφ hm.1, exists_mem_regionSet_iff, not_or]
  have h2 := WebHomology.mem_hopfLink_iff (x := φ m)
  constructor
  · rintro ⟨h3, h4, h5⟩
    have h6 : φ m ∉ hopfLink 1 := fun h => (h2.1 h).elim h3 h4
    exact ⟨h6, (mem_hopfSegment_iff h6).not.2 h5⟩
  · rintro ⟨h3, h4⟩
    exact ⟨fun h => h3 (h2.2 (.inl h)), fun h => h3 (h2.2 (.inr h)),
      (mem_hopfSegment_iff h3).not.1 h4⟩

end

/-- The frame over a region. -/
private def partFrame (φ : OpenPartialHomeomorph M Space) (G : FrameZeroForm A) (a : Fin 5) :
    FrameZeroForm A := fun i x =>
  G i x * branchTurn (usesMain a false) (usesMain a true) (hopfFunctions (φ (A.chart i x)))

/-- The quaternion of the change of frames between two regions. -/
private def regionChange (φ : OpenPartialHomeomorph M Space) (a b : Fin 5) (m : M) : ℍ[ℝ] :=
  frameChange b a (lowerHalf (hopfFunctions (φ m)).1) (lowerHalf (hopfFunctions (φ m)).2)

private theorem continuousAt_hopfFunctions {m : M} (hm : m ∈ φ.source) :
    ContinuousAt (hopfFunctions ∘ φ) m :=
  continuous_hopfFunctions.continuousAt.comp (φ.continuousAt hm)

/-- The changes are locally constant. -/
private theorem continuousOn_regionChange (a b : Fin 5) :
    ContinuousOn (regionChange φ a b) (regionPart φ a ∩ regionPart φ b) := fun m hm => by
  have h1 := continuousAt_hopfFunctions hm.1.1
  have h2 {f : M → ℂ} (hf : ContinuousAt f m) :
      ∀ᶠ m' in 𝓝 m, (f m).im ≠ 0 → lowerHalf (f m') = lowerHalf (f m) := by
    by_cases h : (f m).im = 0
    · exact .of_forall fun _ h' => absurd h h'
    · exact (eventually_lowerHalf hf h).mono fun _ e _ => e
  have h3 : regionChange φ a b =ᶠ[𝓝 m] fun _ => regionChange φ a b m := by
    filter_upwards [h2 h1.fst, h2 h1.snd] with m' h3 h4
    exact frameChange_eq hm.2.2.2 hm.1.2.2 h3 h4
  exact (continuousAt_const.congr_of_eventuallyEq h3).continuousWithinAt

variable {G : FrameZeroForm A}
  (hG : IsHopfFrame P (φ.source ∩ φ ⁻¹' ball 0 1) (hopfFunctions ∘ φ) G)
include hG

private theorem isFrameOver_partFrame (a : Fin 5) :
    IsFrameOver P (regionPart φ a) (partFrame φ G a) :=
  hG.isFrameOver (fun _ hm => ⟨hm.1, hm.2.1⟩) (fun _ hm => continuousAt_hopfFunctions hm.1)
    fun _ hm => ⟨hm.2.2.1, hm.2.2.2.1⟩

private theorem liftsRotation_regionChange {a b : Fin 5} {i : A.Index} {x : Coord n}
    (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ regionPart φ a ∩ regionPart φ b) :
    LiftsRotation (regionChange φ a b (A.chart i x))
      (star (partFrame φ G a i x) * partFrame φ G b i x) := by
  have h1 := lifts_mul (liftsRotation_frameSign a (lowerHalf (hopfFunctions (φ (A.chart i x))).1)
    (lowerHalf (hopfFunctions (φ (A.chart i x))).2)) (lifts_star (liftsRotation_frameSign b
      (lowerHalf (hopfFunctions (φ (A.chart i x))).1)
        (lowerHalf (hopfFunctions (φ (A.chart i x))).2))).1
  rw [star_kleinTurn, kleinTurn_mul, ← xor_branch hm.1.2.2.1 hm.2.2.2.1,
    ← xor_branch hm.1.2.2.2.1 hm.2.2.2.2.1, ← kleinTurn_mul] at h1
  rw [partFrame, partFrame, star_mul, mul_assoc, ← mul_assoc (star (G i x)),
    (hG.isRotation hx ⟨hm.1.1, hm.1.2.1⟩).1, one_mul, branchTurn, star_kleinTurn]
  exact h1

omit hG

/-! ### The jump across the segment -/

/-- Two lifts of one path of rotations differ by a constant sign. -/
private theorem mul_star_eq_of_lifts {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsPreconnected C) {u v : X → ℍ[ℝ]} {T : X → End3} (hu : ContinuousOn u C)
    (hv : ContinuousOn v C) (h : ∀ x ∈ C, LiftsRotation (u x) (T x))
    (h' : ∀ x ∈ C, LiftsRotation (v x) (T x)) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    u x * star (v x) = u y * star (v y) := by
  have h1 : ContinuousOn (fun x => u x * star (v x)) C := hu.mul hv.star
  refine hC.constant_of_mapsTo (toFinite {1, -1}).isDiscrete h1 (fun z hz => ?_) hx hy
  have h2 := (unit_mul_star (h' z hz).1).1
  obtain e | e := FarTopology.Excision.CircleModel.eq_or_neg_of_lifts (h z hz) (h' z hz)
  · exact .inl (by simp only [e, h2])
  · exact .inr (by simp only [e, neg_mul, h2, mem_singleton_iff])

/-- A ball round a point of the segment less one of two half planes that end on the segment. -/
private def slitBall (z : Space) (ε σ : ℝ) : Set Space := ball z ε ∩ {y | y 2 ≠ 0 ∨ 0 < σ * y 1}

private theorem isPreconnected_slitBall {z : Space} (hz : z 1 = 0 ∧ z 2 = 0) {ε σ : ℝ} (hε : 0 < ε)
    (hσ : |σ| = 1) : IsPreconnected (slitBall z ε σ) := by
  have h1 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  set c : Space := z + (σ * (ε / 2)) • EuclideanSpace.single 1 1 with hc
  have h2 : c 1 = σ * (ε / 2) ∧ c 2 = 0 := by simp [hc, hz]
  have h3 : c ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm, hc, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, norm_mul, Real.norm_eq_abs, hσ, one_mul, Real.norm_of_nonneg (by linarith)]
    linarith
  refine (StarConvex.isPathConnected (s := slitBall z ε σ) (fun y hy a b ha hb hab => ?_)
    ⟨h3, .inr (by rw [h2.1, ← mul_assoc, h1]; linarith)⟩).isConnected.isPreconnected
  refine ⟨convex_ball z ε h3 hy.1 ha hb hab, ?_⟩
  have h4 (k : Fin 3) : (a • c + b • y) k = a * c k + b * y k := rfl
  show (a • c + b • y) 2 ≠ 0 ∨ 0 < σ * (a • c + b • y) 1
  rw [h4, h4, h2.1, h2.2, mul_zero, zero_add]
  have h5 : σ * (a * (σ * (ε / 2)) + b * y 1) = a * (ε / 2) + b * (σ * y 1) := by
    linear_combination a * (ε / 2) * h1
  rw [h5]
  obtain rfl | hb := hb.eq_or_lt
  · exact .inr (by rw [add_zero] at hab; rw [hab]; linarith)
  · obtain h6 | h6 := hy.2
    · exact .inl (mul_ne_zero hb.ne' h6)
    · exact .inr (add_pos_of_nonneg_of_pos (mul_nonneg ha (by linarith)) (mul_pos hb h6))

/-- Near a regular point the coordinates of a chart are continuous functions of those of `φ`. -/
private theorem exists_inverse {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hxφ : A.chart i x ∈ φ.source) {D : Set (Coord n)} (hD : D ∈ 𝓝 x) :
    ∃ ε > 0, ∃ θ : Space → Coord n, ContinuousOn θ (ball (φ (A.chart i x)) ε) ∧
      ∀ y ∈ ball (φ (A.chart i x)) ε, θ y ∈ D ∧ A.chart i (θ y) ∈ φ.source ∧
        φ (A.chart i (θ y)) = y := by
  obtain ⟨k, rfl, hxk, hkD⟩ := BifoldPart.exists_piece (O := ⊤) hx trivial hD
  have h1 {U : Set (Coord n)} (hU : IsOpen U) (hUk : U ⊆ k.domain) :
      IsOpen (A.chart k.index '' U) :=
    A.isOpen_image _ _ hU fun y hy => (k.isRegularPoint (hUk hy)).1
  have h2 : ContinuousOn (Function.invFunOn (A.chart k.index) k.domain)
      (A.chart k.index '' k.domain) := by
    refine IsOpenMap.continuousOn_image_of_leftInvOn (fun U hU => ?_)
      k.injOn_chart.leftInvOn_invFunOn
    have h3 := h1 (k.isOpen_domain.isOpenMap_subtype_val U hU) (Subtype.coe_image_subset _ _)
    rwa [image_image] at h3
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm
    (h1 k.isOpen_domain Subset.rfl)) (φ (A.chart k.index x)) ⟨φ.map_source hxφ, by
      rw [mem_preimage, φ.left_inv hxφ]
      exact mem_image_of_mem _ hxk⟩
  refine ⟨ε, hε, Function.invFunOn (A.chart k.index) k.domain ∘ φ.symm,
    h2.comp (φ.continuousOn_symm.mono fun y hy => (hB hy).1) fun y hy => (hB hy).2, fun y hy => ?_⟩
  have h4 : A.chart k.index (Function.invFunOn (A.chart k.index) k.domain (φ.symm y)) = φ.symm y :=
    Function.invFunOn_eq (hB hy).2
  rw [Function.comp_apply, h4, φ.right_inv (hB hy).1]
  exact ⟨hkD (Function.invFunOn_mem (hB hy).2), φ.map_target (hB hy).1, rfl⟩

private theorem regionChange_three_four (m : M) : regionChange φ 3 4 m =
    if (hopfFunctions (φ m)).1.im < 0 then -1 else 1 := by
  have h (a b : Bool) : frameSign 4 a b = (if a then -1 else 1) * frameSign 3 a b := by
    simp [frameSign, usesMain]
  have h1 := (unit_mul_star (norm_frameSign 3 (lowerHalf (hopfFunctions (φ m)).1)
    (lowerHalf (hopfFunctions (φ m)).2))).1
  rw [regionChange, frameChange, h, star_mul, ← mul_assoc, h1, one_mul]
  by_cases h2 : (hopfFunctions (φ m)).1.im < 0 <;> simp [lowerHalf, h2]

/-- Off the link the arc is a curve in the ball. -/
private theorem isCodimTwoAt_arc {φ : OpenPartialHomeomorph M Space} (hφ : ball 0 1 ⊆ φ.target)
    (hS : ∀ m ∈ φ.source ∩ φ ⁻¹' ball 0 1, m ∈ S ↔ φ m ∈ hopfLink 1) {m : M}
    (hm : m ∈ (φ.symm '' hopfSegment 1 ∩ (φ.source ∩ φ ⁻¹' ball 0 1)) \ S) :
    IsCodimTwoAt 3 ((φ.source ∩ φ ⁻¹' ball 0 1) \ S) (φ.symm '' hopfSegment 1) m := by
  have hz := (mem_image_hopfSegment_iff hφ hm.1.2.1).1 hm.1.1
  have hp := (mem_hopfSegment_iff ((hS _ hm.1.2).not.1 hm.2)).1 hz
  have h2 : IsOpen {x : Space | x ∉ hopfLink 1} := by
    simp only [WebHomology.mem_hopfLink_iff, not_or]
    exact (isOpen_ne_fun continuous_hopfFunctions.fst continuous_const).inter
      (isOpen_ne_fun continuous_hopfFunctions.snd continuous_const)
  have hV : (φ.source ∩ φ ⁻¹' ball 0 1) \ S ∈ 𝓝 m := by
    filter_upwards [(φ.isOpen_inter_preimage (isOpen_ball.inter h2)).mem_nhds
      ⟨hm.1.2.1, hm.1.2.2, (hS _ hm.1.2).not.1 hm.2⟩] with z hz
    exact ⟨⟨hz.1, hz.2.1⟩, (hS _ ⟨hz.1, hz.2.1⟩).not.2 hz.2.2⟩
  refine Marking.isCodimTwoAt_of_coordinates φ hm.1.2.1 (i := 1) (j := 2) (by decide) ?_ hV
  have h3 := continuousAt_hopfFunctions hm.1.2.1
  filter_upwards [hV, h3.fst.eventually ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds hp.1.2), h3.snd.eventually ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds hp.2.2)] with z hzV h4 h5
  rw [mem_image_hopfSegment_iff hφ hzV.1.1, mem_hopfSegment_iff ((hS _ hzV.1).not.1 hzV.2), hz.1,
    hz.2.1]
  exact ⟨fun h => ⟨h.2.1, h.1.1⟩, fun h => ⟨⟨h.2, h4⟩, h.1, h5⟩⟩

/-- **The marking by the arc.**  The functions are those of the standard Hopf link. -/
theorem IsHopfFrame.exists_isMarking {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}
    {φ : OpenPartialHomeomorph M Space} {G : FrameZeroForm A} (hφ : ball 0 1 ⊆ φ.target)
    (hS : ∀ m ∈ φ.source ∩ φ ⁻¹' ball 0 1, m ∈ S ↔ φ m ∈ hopfLink 1)
    (hG : IsHopfFrame P (φ.source ∩ φ ⁻¹' ball 0 1) (hopfFunctions ∘ φ) G) :
    ∃ L : SpinLift P ((φ.source ∩ φ ⁻¹' ball 0 1) \ (S ∪ φ.symm '' hopfSegment 1)),
      L.IsMarking (φ.source ∩ φ ⁻¹' ball 0 1) (φ.symm '' hopfSegment 1) := by
  have key := exists_spinLift_of_frames (fun a => isOpen_regionPart a) (fun a m hm h =>
    ((iUnion_regionPart hφ hS).subset (mem_iUnion.2 ⟨a, hm⟩)).2 (.inl h))
      (isFrameOver_partFrame hG) continuousOn_regionChange
        (fun a b i x hx hm => liftsRotation_regionChange hG hx hm)
          fun a b c m _ => mul_star_comp (norm_frameSign b _ _)
  rw [iUnion_regionPart hφ hS] at key
  obtain ⟨L, s, h1, h2, h3⟩ := key
  refine ⟨L, MarkedExamples.isMarking_of_jump L (fun m hm => isCodimTwoAt_arc hφ hS hm)
    fun m hm => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A hm.2
  refine ⟨i, x, hx.1, rfl, fun D hD hxD => ?_⟩
  have hz := (mem_image_hopfSegment_iff hφ hm.1.2.1).1 hm.1.1
  have hp := (mem_hopfSegment_iff ((hS _ hm.1.2).not.1 hm.2)).1 hz
  -- the frame of the principal roots has a lift near the point
  let W : Set M := φ.source ∩ φ ⁻¹' (ball 0 1 ∩
    {y | 0 < (hopfFunctions y).1.re ∧ 0 < (hopfFunctions y).2.re})
  have hW : IsOpen W := φ.isOpen_inter_preimage (isOpen_ball.inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_hopfFunctions.fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_hopfFunctions.snd))))
  have hF : IsFrameOver P W (partFrame φ G 3) :=
    hG.isFrameOver (fun _ hm => ⟨hm.1, hm.2.1⟩) (fun _ hm => continuousAt_hopfFunctions hm.1)
      fun _ hm => ⟨.inl hm.2.2.1, .inl hm.2.2.2⟩
  obtain ⟨N, κ, hN, hxN, hNW, hκ, hκ'⟩ := exists_continuousOn_lifts
    (((A.continuousOn_chart i).mono fun _ h => h.1).isOpen_inter_preimage
      (isOpen_isRegularPoint A i) hW) (hF.continuousOn i) (fun y hy => hF.isRotation hy.1 hy.2)
        ⟨hx, hm.1.2.1, hm.1.2.2, hp.1.2, hp.2.2⟩
  obtain ⟨ε, hε, θ, hθ, hθ'⟩ := exists_inverse hx hm.1.2.1 ((hN.inter hD).mem_nhds ⟨hxN, hxD⟩)
  set z := φ (A.chart i x)
  let p (a : Fin 5) : A.Index × Set (Coord 3) := (i, N ∩ A.chart i ⁻¹' regionPart φ a)
  have hpL {a : Fin 5} (ha : partFrame φ G a = partFrame φ G 3) : p a ∈ L.pieces :=
    h3 a i _ κ (((A.continuousOn_chart i).mono fun y hy => (hNW hy).1.1).isOpen_inter_preimage hN
      (isOpen_regionPart a)) (fun y hy => ⟨(hNW hy.1).1, hy.2⟩) (hκ.mono inter_subset_left)
        fun y hy => ha ▸ hκ' y hy.1
  have hp3 : p 3 ∈ L.pieces := hpL rfl
  have hp4 : p 4 ∈ L.pieces := hpL rfl
  have hC (σ : ℝ) (hσ : |σ| = 1) : IsPreconnected (θ '' slitBall z ε σ) :=
    (isPreconnected_slitBall ⟨hz.1, hz.2.1⟩ hε hσ).image θ (hθ.mono inter_subset_left)
  have hCp {a : Fin 5} {σ : ℝ} (h : ∀ y ∈ slitBall z ε σ, 0 < (hopfFunctions y).1.re →
      0 < (hopfFunctions y).2.re → hopfFunctions y ∈ regionSet a) :
      θ '' slitBall z ε σ ⊆ D ∩ (p a).2 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h4, h5, h6⟩ := hθ' y hy.1
    obtain ⟨-, -, h7, h8, h9⟩ := hNW h4.1
    refine ⟨h4.2, h4.1, h5, h7, ?_⟩
    rw [mem_preimage]
    rw [h6] at h8 h9 ⊢
    exact h y hy h8 h9
  have hC3 : θ '' slitBall z ε 1 ⊆ D ∩ (p 3).2 := hCp fun y hy h4 h5 =>
    ⟨.inl h4, .inl h5, fun _ => hy.2.imp_right fun h => h.trans_eq (one_mul _), by simp⟩
  have hC4 : θ '' slitBall z ε (-1) ⊆ D ∩ (p 4).2 := hCp fun y hy h4 h5 =>
    ⟨.inl h4, .inl h5, by simp, fun _ => hy.2.imp_right fun h =>
      neg_pos.1 (h.trans_eq (neg_one_mul _))⟩
  -- the points over and under the segment
  let e (t : ℝ) : Space := z + EuclideanSpace.single 2 t
  have he (t : ℝ) : e t 2 = t := by simp [e, hz.2.1]
  have het {t : ℝ} (ht : |t| < ε ∧ t ≠ 0) (σ : ℝ) : e t ∈ slitBall z ε σ :=
    ⟨by simpa [e] using ht.1, .inl (by rw [he]; exact ht.2)⟩
  have hval {t : ℝ} (ht : |t| < ε ∧ t ≠ 0) : s 4 (p 4) (θ (e t)) =
      L.lift (p 3) (p 4) (θ (e t)) (θ (e t)) * s 3 (p 3) (θ (e t)) * if t < 0 then -1 else 1 := by
    have h4 := (hC3 (mem_image_of_mem θ (het ht 1))).2
    have h5 := (hC4 (mem_image_of_mem θ (het ht (-1)))).2
    rw [(h1 3).mul_eq hp3 hp4 h4 h5 rfl h4.2, h2 3 4 (p 4) hp4 _ h5 ⟨h4.2, h5.2⟩,
      regionChange_three_four, (hθ' _ (het ht 1).1).2.2,
      show (hopfFunctions (e t)).1.im = t from he t]
  have hδ : |ε / 2| < ε ∧ ε / 2 ≠ 0 := ⟨by rw [abs_of_pos (half_pos hε)]; linarith, by positivity⟩
  have hδ' : |-(ε / 2)| < ε ∧ -(ε / 2) ≠ 0 := ⟨by rw [abs_neg]; exact hδ.1, neg_ne_zero.2 hδ.2⟩
  have hm {t : ℝ} (ht : |t| < ε ∧ t ≠ 0) (σ : ℝ) : θ (e t) ∈ θ '' slitBall z ε σ :=
    mem_image_of_mem θ (het ht σ)
  refine ⟨p 3, hp3, p 4, hp4, rfl, rfl, _, _, hC 1 (by simp), hC (-1) (by simp), hC3, hC4,
    θ (e (ε / 2)), ⟨hm hδ 1, hm hδ (-1)⟩, θ (e (-(ε / 2))), ⟨hm hδ' 1, hm hδ' (-1)⟩, fun h4 => ?_⟩
  have h5 := mul_star_eq_of_lifts (hC 1 (by simp)) (((h1 3).continuousOn hp3).mono fun y hy =>
    ⟨(hC3 hy).2, (hC3 hy).2.2⟩) (hκ.mono fun y hy => (hC3 hy).2.1) (fun y hy =>
      (h1 3).liftsRotation hp3 (hC3 hy).2 (hC3 hy).2.2) (fun y hy => hκ' y (hC3 hy).2.1)
        (hm hδ 1) (hm hδ' 1)
  have h6 := mul_star_eq_of_lifts (hC (-1) (by simp)) (((h1 4).continuousOn hp4).mono fun y hy =>
    ⟨(hC4 hy).2, (hC4 hy).2.2⟩) (hκ.mono fun y hy => (hC4 hy).2.1) (fun y hy =>
      (h1 4).liftsRotation hp4 (hC4 hy).2 (hC4 hy).2.2) (fun y hy => hκ' y (hC4 hy).2.1)
        (hm hδ (-1)) (hm hδ' (-1))
  rw [hval hδ, hval hδ', if_neg (by linarith), if_pos (by linarith), h4, mul_one, mul_neg_one,
    neg_mul, mul_assoc, mul_assoc, h5] at h6
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
  have h7 := congrArg norm (self_eq_neg.1 h6)
  have h8 := (hC3 (hm hδ' 1)).2
  rw [norm_mul, norm_mul, norm_star, ((h1 3).liftsRotation hp3 h8 h8.2).1, (hκ' _ h8.1).1,
    (L.liftsRotation _ hp3 _ hp4 _ h8 _ (hC4 (hm hδ' (-1))).2 rfl).1, norm_zero] at h7
  norm_num at h7

end FurtherProofs.Orbifold.Official
