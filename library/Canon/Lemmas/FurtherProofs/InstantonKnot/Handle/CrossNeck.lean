/-
Closed three-manifolds which separate the ends of a cylinder.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ZeroCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.BordismMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.CloseLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CylinderValue

/-!
# Closed three-manifolds in a cylinder

A closed three-manifold `K` in the cylinder over a slice `N` which separates the two ends cuts the
cylinder into a bordism from `N` to `K` and one from `K` to `N`.  So the instanton homology of `K`
contains that of `N`, if the bundle on `K` is the restriction of that on the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.IsCrossNeck oK oY c t b`: the neck `c` of `K` separates the ends.

## Main result

* `FurtherProofs.InstantonKnot.exists_injective_of_isCrossNeck`: the map of the first bordism is
  injective and commutes with the operators of surfaces and points.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Module InstantonFloer.Admissible
open Manifold3 (realLine)
open FurtherProofs.PropertyP (IsCircleMap)
open FurtherProofs.InstantonKnot.Join (lateEnd lateEnd_apply)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A component of the negative times comes close to time zero. -/
private theorem exists_lt_of_connectedComponentIn {X : Type} [TopologicalSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {t : X → ℝ} (ht : Continuous t) {x y : X}
    (hx : t x < 0) (hy : 0 ≤ t y) {ε : ℝ} (hε : ε < 0) :
    ∃ z ∈ connectedComponentIn {z | t z < 0} x, ε < t z := by
  by_contra! h
  have h1 : IsClosed (connectedComponentIn {z | t z < 0} x) := by
    have h1 := isPreconnected_connectedComponentIn (F := {z | t z < 0}) (x := x)
    exact isClosed_of_closure_subset <| h1.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) fun z hz =>
        lt_of_le_of_lt (closure_minimal h (isClosed_le ht continuous_const) hz) hε
  have h2 := IsClopen.eq_univ ⟨h1, (isOpen_lt ht continuous_const).connectedComponentIn⟩
    ⟨x, mem_connectedComponentIn hx⟩
  exact ((h y (h2.ge (mem_univ y))).trans_lt hε).not_ge hy

section Neck

variable {K Y : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oK : Manifold.Orientation (𝓡 3) K} {oY : Manifold.Orientation (𝓡 3) Y}
  {c : OpenPartialHomeomorph (ℝ × K) (ℝ × Y)} {t : ℝ × Y → ℝ} {b : ℝ}

variable (oK oY c t b) in
/-- The neck `c` of the closed three-manifold `K` in the cylinder over `Y` separates its ends: it is
the part with times `t` between `-1` and `1`, and the ends have the times up to `-1` and from `1`
on. -/
structure IsCrossNeck : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  target_eq : c.target = {z | |t z| < 1}
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target
  preservesAt : ∀ q ∈ c.source, (realLine.prod oK).PreservesAt (realLine.prod oY) c q
  continuous_time : Continuous t
  time_apply : ∀ q ∈ c.source, t (c q) = q.1
  le_neg_one : ∀ z, z.1 ≤ -b → t z ≤ -1
  one_le : ∀ z, b ≤ z.1 → 1 ≤ t z

namespace IsCrossNeck

theorem mem_source (h : IsCrossNeck oK oY c t b) {r : ℝ} (hr : |r| < 1) (y : K) :
    (r, y) ∈ c.source := h.source_eq.ge ⟨abs_lt.1 hr, mem_univ y⟩

theorem time_eq (h : IsCrossNeck oK oY c t b) {z : ℝ × Y} (hz : z ∈ c.target) :
    t z = (c.symm z).1 := by
  rw [← h.time_apply _ (c.map_target hz), c.right_inv hz]

theorem apply_time (h : IsCrossNeck oK oY c t b) {z : ℝ × Y} (hz : |t z| < 1) :
    c (t z, (c.symm z).2) = z := by
  have h1 : z ∈ c.target := h.target_eq.ge hz
  rw [h.time_eq h1, Prod.mk.eta, c.right_inv h1]

/-- A neck contains thinner ones. -/
theorem exists_thin (h : IsCrossNeck oK oY c t b) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ c' : OpenPartialHomeomorph (ℝ × K) (ℝ × Y),
      IsCrossNeck oK oY c' (fun z => t z / δ) b ∧ ∀ p, c' p = c (δ * p.1, p.2) := by
  have hlt {r : ℝ} : |r| < 1 ↔ |δ * r| < δ := by
    rw [abs_mul, abs_of_pos h0, mul_lt_iff_lt_one_right h0]
  let s : OpenPartialHomeomorph (ℝ × K) (ℝ × K) := (((Homeomorph.mulLeft₀ δ
    h0.ne').toOpenPartialHomeomorph.restrOpen (Ioo (-1) 1) isOpen_Ioo).prod (.refl K))
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ s :=
    (contDiff_const.mul contDiff_id).contMDiff.prodMap contMDiff_id
  have hs' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ s.symm :=
    (contDiff_const.mul contDiff_id).contMDiff.prodMap contMDiff_id
  have hss : s.source = Ioo (-1) 1 ×ˢ univ := by
    show (univ ∩ Ioo (-1) 1) ×ˢ univ = _
    rw [univ_inter]
  have hsc {p : ℝ × K} (hp : p.1 ∈ Ioo (-1) 1) : s p ∈ c.source :=
    h.mem_source ((hlt.1 (abs_lt.2 hp)).trans_le h1) _
  have hsrc : (s.trans c).source = Ioo (-1) 1 ×ˢ univ := by
    ext p
    exact ⟨fun hp => hss.le hp.1, fun hp => ⟨hss.ge hp, hsc hp.1⟩⟩
  have ht {p : ℝ × K} (hp : p ∈ (s.trans c).source) : t (s.trans c p) / δ = p.1 := by
    rw [OpenPartialHomeomorph.trans_apply, h.time_apply (s p) (hsc (hsrc.le hp).1)]
    exact mul_div_cancel_left₀ _ h0.ne'
  refine ⟨s.trans c, ⟨hsrc, ?_, h.contMDiffOn.comp hs.contMDiffOn fun p hp => hp.2,
    hs'.comp_contMDiffOn (h.contMDiffOn_symm.mono fun z hz => hz.1),
    fun q hq => ?_, h.continuous_time.div_const δ, fun q hq => ht hq, fun z hz => ?_,
    fun z hz => ?_⟩, fun p => rfl⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨p, hp, rfl⟩ := (s.trans c).image_source_eq_target.ge hz
      rw [mem_ofPred_eq, ht hp]
      exact abs_lt.2 (hsrc.le hp).1
    · intro (hz : |t z / δ| < 1)
      have h2 : |t z| < δ := by
        rwa [hlt, mul_div_cancel₀ _ h0.ne'] at hz
      have h3 : s (t z / δ, (c.symm z).2) = (t z, (c.symm z).2) :=
        Prod.ext (mul_div_cancel₀ _ h0.ne') rfl
      have h4 := (s.trans c).map_source (x := (t z / δ, (c.symm z).2))
        (hsrc.ge ⟨abs_lt.1 hz, mem_univ _⟩)
      rwa [OpenPartialHomeomorph.trans_apply, h3, h.apply_time (h2.trans_le h1)] at h4
  · have h2 := (hsrc.le hq).1
    refine Manifold.Orientation.PreservesAt.comp (f := Prod.map (fun r : ℝ => δ * r) id)
      (h.preservesAt _ (hsc h2)) (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
          ((hasDerivAt_id q.1).const_mul δ) (by simpa using h0) _)
        (Manifold.Orientation.preservesAt_id _ _) ?_ mdifferentiableAt_id) ?_ ?_
    · exact (differentiableAt_id.const_mul δ).mdifferentiableAt
    · exact (h.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hsc h2))).mdifferentiableAt
        (by simp)
    · exact hs.mdifferentiableAt (by simp)
  · rw [div_le_iff₀ h0]
    linarith [h.le_neg_one z hz]
  · rw [le_div_iff₀ h0]
    linarith [h.one_le z hz]

/-- The cylinder over `Y` may be mapped to `Y` in such a way that each line over a point of `K` in
the neck is mapped into itself, and a part of it to its middle. -/
theorem exists_retraction (h : IsCrossNeck oK oY c t b) : ∃ ρ : ℝ × Y → Y,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ ρ ∧ (∀ z, 1 ≤ |t z| → ρ z = z.2) ∧
      (∀ r y, |r| < 1 / 2 → ρ (c (r, y)) = (c (0, y)).2) ∧
        ∀ r y, |r| < 1 → ∃ s, |s| < 1 ∧ ρ (c (r, y)) = (c (s, y)).2 := by
  classical
  let ψ (r : ℝ) : ℝ := r * Real.smoothTransition (8 * r ^ 2 - 2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hψ0 {r : ℝ} (hr : |r| < 1 / 2) : ψ r = 0 := by
    have h1 : r ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 hr).1]) (abs_lt.1 hr).2
    show r * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hψ1 {r : ℝ} (hr : 3 / 4 < |r|) : ψ r = r := by
    have h1 : (3 / 4) ^ 2 < r ^ 2 := by rw [← sq_abs r]; gcongr
    show r * _ = r
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hψ' {r : ℝ} (hr : |r| < 1) : |ψ r| < 1 := by
    refine lt_of_le_of_lt ?_ hr
    show |r * _| ≤ |r|
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.smoothTransition.le_one _)
  let ρ (z : ℝ × Y) : Y := if |t z| < 1 then (c (ψ (t z), (c.symm z).2)).2 else z.2
  have hρ {r : ℝ} (hr : |r| < 1) (y : K) : ρ (c (r, y)) = (c (ψ r, y)).2 := by
    have h1 := h.mem_source hr y
    show ite _ _ _ = _
    rw [h.time_apply _ h1, if_pos hr, c.left_inv h1]
  have hρ' {z : ℝ × Y} (hz : 3 / 4 < |t z|) : ρ z = z.2 := by
    by_cases h1 : |t z| < 1
    · show ite _ _ _ = _
      rw [if_pos h1, hψ1 hz, h.apply_time h1]
    · exact if_neg h1
  refine ⟨ρ, fun z => ?_, fun z hz => hρ' (by linarith), fun r y hr => ?_, fun r y hr =>
    ⟨ψ r, hψ' hr, hρ hr y⟩⟩
  · by_cases hz : |t z| < 1
    · have h1 : z ∈ c.target := h.target_eq.ge hz
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm z :=
        h.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds h1)
      have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c
          (Prod.map ψ id (c.symm z)) :=
        h.contMDiffOn.contMDiffAt <| c.open_source.mem_nhds <|
          h.mem_source (hψ' (h.time_eq h1 ▸ hz)) _
      refine (contMDiffAt_snd.comp z (h3.comp z ((hψ.contMDiff.prodMap
        contMDiff_id).contMDiffAt.comp z h2))).congr_of_eventuallyEq <|
          Filter.eventually_of_mem (c.open_target.mem_nhds h1) fun w hw => ?_
      have h4 := hρ (r := (c.symm w).1) (h.time_eq hw ▸ h.target_eq.le hw) (c.symm w).2
      rwa [Prod.mk.eta, c.right_inv hw] at h4
    · exact contMDiffAt_snd.congr_of_eventuallyEq <| Filter.eventually_of_mem
        ((isOpen_lt continuous_const h.continuous_time.abs).mem_nhds
          (show 3 / 4 < |t z| by linarith)) fun w hw => hρ' hw
  · rw [hρ (by linarith) y, hψ0 hr]

/-- The lines over a thin part of the neck are close to each other. -/
theorem exists_mul_ne_zero [CompactSpace K] (h : IsCrossNeck oK oY c t b)
    {P : Y → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineField (𝓡 3) P) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ r s y, |r| < δ → |s| < δ → P (c (r, y)).2 * P (c (s, y)).2 ≠ 0 := by
  have hc : Continuous P := continuous_matrix fun a b => (hP.contMDiff a b).continuous
  have h1 (y : K) : ∀ᶠ z : (ℝ × ℝ) × K in 𝓝 ((0, 0), y),
      P (c (z.1.1, z.2)).2 * P (c (z.1.2, z.2)).2 ≠ 0 := by
    have h2 : ContinuousAt c (0, y) :=
      c.continuousAt (h.mem_source (by norm_num) y)
    have h3 : ContinuousAt (fun z : (ℝ × ℝ) × K => c (z.1.1, z.2)) ((0, 0), y) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ) × K => (z.1.1, z.2)) h2 (by fun_prop)
    have h4 : ContinuousAt (fun z : (ℝ × ℝ) × K => c (z.1.2, z.2)) ((0, 0), y) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ) × K => (z.1.2, z.2)) h2 (by fun_prop)
    refine ContinuousAt.eventually_ne ((hc.continuousAt.comp h3.snd).mul
      (hc.continuousAt.comp h4.snd)) ?_
    obtain ⟨s, hs⟩ := hP.exists_projectsOnto (c (0, y)).2
    simpa using hs.mul_one_mul_ne_zero
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := ((0, 0) : ℝ × ℝ))
      (P := fun z y => P (c (z.1, y)).2 * P (c (z.2, y)).2 ≠ 0) fun y _ => h1 y)
  refine ⟨min δ 1, by positivity, min_le_right _ _, fun r s y hr hs =>
    h2 (y := (r, s)) (max_lt ?_ ?_) y trivial⟩
  · simpa using hr.trans_le (min_le_left _ _)
  · simpa using hs.trans_le (min_le_left _ _)

/-- **The cylinder is mapped to `Y`** in such a way that a thin neck goes to the slice in its middle
and that the lines over no point are perpendicular to those over its image. -/
theorem exists_thin_retraction [CompactSpace K] (h : IsCrossNeck oK oY c t b)
    {P : Y → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineField (𝓡 3) P) :
    ∃ (c' : OpenPartialHomeomorph (ℝ × K) (ℝ × Y)) (t' : ℝ × Y → ℝ) (ρ : ℝ × Y → Y),
      IsCrossNeck oK oY c' t' b ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ ρ ∧
        (∀ z, z.1 ≤ -b ∨ b ≤ z.1 → ρ z = z.2) ∧
          (∀ r y, |r| < 1 → ρ (c' (r, y)) = (c (0, y)).2) ∧ ∀ z, P z.2 * P (ρ z) ≠ 0 := by
  obtain ⟨δ, h0, h1, hδ⟩ := h.exists_mul_ne_zero hP
  obtain ⟨c₁, hc₁, hcc₁⟩ := h.exists_thin h0 h1
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3⟩ := hc₁.exists_retraction
  obtain ⟨c₂, hc₂, hcc₂⟩ := hc₁.exists_thin (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨c₂, _, ρ, hc₂, hρ, fun z hz => hρ1 z ?_, fun r y hr => ?_, fun z => ?_⟩
  · obtain hz | hz := hz
    · exact (le_neg_of_le_neg (hc₁.le_neg_one z hz)).trans (neg_le_abs _)
    · exact (hc₁.one_le z hz).trans (le_abs_self _)
  · rw [hcc₂, hρ2 _ _ (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith), hcc₁, mul_zero]
  · by_cases hz : |t z / δ| < 1
    · obtain ⟨s, hs, h2⟩ := hρ3 _ (c₁.symm z).2 hz
      rw [hc₁.apply_time hz] at h2
      rw [h2]
      nth_rw 1 [← hc₁.apply_time hz]
      rw [hcc₁, hcc₁]
      refine hδ _ _ _ ?_ ?_ <;> rw [abs_mul, abs_of_pos h0] <;> exact mul_lt_of_lt_one_right h0 ‹_›
    · obtain ⟨s, hs⟩ := hP.exists_projectsOnto z.2
      rw [hρ1 z (not_lt.1 hz)]
      simpa using hs.mul_one_mul_ne_zero

end IsCrossNeck

end Neck

variable {N K : FloerSlice}

/-- The slice itself is the only part. -/
private theorem isDivision_id (N : FloerSlice) :
    IsDivision N.marked.orientation fun _ : Unit => (id : N.Space → N.Space) where
  isLocalDiffeomorph _ := (Diffeomorph.refl (𝓡 3) N.Space ∞).isLocalDiffeomorph
  preserves _ y := Manifold.Orientation.preservesAt_id _ y
  bijective := ⟨fun _ _ h => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h),
    fun y => ⟨⟨(), y⟩, rfl⟩⟩

/-- **The cylinder over a slice**, with a line which does not depend on the time far out. -/
private theorem exists_isLined {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Space) 4}
    (hT : T.IsOriented (realLine.prod N.marked.orientation))
    {P : N.Space → Matrix (Fin 2) (Fin 2) ℂ} (hN : N.bundle.IsOfLine P)
    {Q : ℝ × N.Space → Matrix (Fin 2) (Fin 2) ℂ} (hQ : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) Q) {b : ℝ}
    (hb : 0 ≤ b) (hQP : ∀ p, b < |p.1| → Q p = P p.2) :
    ∃ (X : Bordism (fun _ : Unit => N) fun _ : Unit => N) (a : _) (S : _),
      X.IsLined T Q univ (fun _ p => (p.1 - b, p.2)) (fun _ p => (p.1 + b, p.2)) a S := by
  obtain ⟨e, e', hE, he, he'⟩ := (isTimed_refl N.marked.orientation b).exists_isLineSpace hb
    (isDivision_id N) (isDivision_id N) hT hQ (L := P) hQP (fun _ => hN) fun _ => hN
  obtain ⟨X, a, S, hX⟩ := hE.exists_isLined
  have h1 : (fun i p => e i p) = fun _ p => (p.1 - b, p.2) := funext fun i => funext fun p => he i p
  have h2 : (fun i p => e' i p) = fun _ p => (p.1 + b, p.2) :=
    funext fun i => funext fun p => he' i p
  exact ⟨X, a, S, h1 ▸ h2 ▸ hX⟩

/-- **The value of the cylinder** is the pairing, for each line which is nowhere perpendicular to
that of the slice and agrees with it far out. -/
private theorem exists_value_eq (F : Values) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Space) 4}
    (hT : T.IsOriented (realLine.prod N.marked.orientation))
    {P : N.Space → Matrix (Fin 2) (Fin 2) ℂ} (hN : N.bundle.IsOfLine P)
    {Q : ℝ × N.Space → Matrix (Fin 2) (Fin 2) ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hQP : ∀ p, b < |p.1| → Q p = P p.2) (hQP' : ∀ p, P p.2 * Q p ≠ 0)
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} {a S}
    (hX : X.IsLined T Q univ (fun _ p => (p.1 - b, p.2)) (fun _ p => (p.1 + b, p.2)) a S) :
    ∃ σ : ℂ, σ ≠ 0 ∧ ∀ x ξ, F.value X x ξ = σ * ξ () (x ()) := by
  have hP := hN.isLineField
  obtain ⟨Z, a', S', hZ⟩ := exists_isLined hT hN (Q := fun p => P p.2)
    ⟨fun i j => (hP.contMDiff i j).comp contMDiff_snd, fun p => hP.exists_projectsOnto p.2⟩ hb
    fun _ _ => rfl
  obtain ⟨W, hW⟩ := hZ.exists_isIsomorphism_of_mul_ne_zero hX (fun z _ => hQP' z)
    (fun i p hp => hQP _ (lt_abs.2 (.inr (by linarith))))
    fun k p hp => hQP _ (lt_abs.2 (.inl (by linarith)))
  obtain ⟨r, hr, h1⟩ := F.value_isIsomorphism hW
  obtain ⟨r', hr', h2⟩ := F.exists_value_eq_of_slice hT (L := P) (N := N) (a := id)
    (Diffeomorph.refl (𝓡 3) N.Space ∞).isLocalDiffeomorph
    (fun y => Manifold.Orientation.preservesAt_id _ y) injective_id hN hb (X := Z) (c := a')
    (S := S') (by rw [range_id, univ_prod_univ]; exact hZ)
  exact ⟨r * r', mul_ne_zero hr hr', fun x ξ => by rw [h1, h2, mul_assoc]⟩

/-- **A closed three-manifold which separates the ends of a cylinder**: its instanton homology
contains that of the slice. -/
theorem exists_injective_of_isCrossNeck (F : Values)
    {c : OpenPartialHomeomorph (ℝ × K.Space) (ℝ × N.Space)} {t : ℝ × N.Space → ℝ} {b : ℝ}
    (h : IsCrossNeck K.marked.orientation N.marked.orientation c t b)
    {P : N.Space → Matrix (Fin 2) (Fin 2) ℂ} (hN : N.bundle.IsOfLine P)
    (hK : K.bundle.IsOfLine fun y => P (c (0, y)).2) :
    ∃ f : N.homology →ₗ[ℂ] K.homology, Injective f ∧
      (∀ θ : N.Space → ℂ, IsCircleMap θ → ∀ x, f (N.orientation.muOfMap θ x) =
        K.orientation.muOfMap (fun y => θ (c (0, y)).2) (f x)) ∧
      ∀ x, f (N.orientation.muPoint x) = K.orientation.muPoint (f x) := by
  have hP := hN.isLineField
  obtain ⟨c₁, t₁, ρ, hc, hρ, hρ1, hρn, hPQ⟩ := h.exists_thin_retraction hP
  let Q : ℝ × N.Space → Matrix (Fin 2) (Fin 2) ℂ := fun z => P (ρ z)
  have hQ : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) Q :=
    ⟨fun i j => (hP.contMDiff i j).comp hρ, fun z => hP.exists_projectsOnto _⟩
  obtain ⟨r, hr, hbr⟩ : ∃ r, 0 ≤ r ∧ b ≤ r := ⟨max b 0, le_max_right b 0, le_max_left b 0⟩
  have hfar {p : ℝ × N.Space} (hp : r < |p.1|) : ρ p = p.2 :=
    hρ1 p ((lt_abs.1 hp).symm.imp (fun _ => by linarith) fun _ => by linarith)
  -- the cut
  have hT := MetricFrame.IsOriented.cylinder N.isOriented
  obtain ⟨e, e', hE, he, he'⟩ := (isTimed_refl N.marked.orientation r).exists_isLineSpace hr
    (isDivision_id N).elim_noSlice (isDivision_id N).noSlice_elim hT hQ
    (fun p hp => congrArg P (hfar hp)) (Sum.rec (fun _ => hN) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => hN)
  obtain ⟨n, hcut, hn, hnp, hnt, hnd⟩ := exists_isCut_zero hc.continuous_time hc.source_eq
    hc.target_eq hc.contMDiffOn hc.contMDiffOn_symm
    (fun q hq => ⟨hc.preservesAt q hq, hc.time_apply q hq⟩) (fun _ => K.isOriented)
    (isDivision_id K).isLocalDiffeomorph (isDivision_id K).preserves (isDivision_id K).bijective hT
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) (ℝ × N.Space))
  have ht (i) {z : ℝ × N.Space} (hz : z ∈ (e i).target) : t₁ z ≤ -1 := by
    obtain ⟨p, hp, rfl⟩ := (e i).image_source_eq_target.ge hz
    have hp : p.1 < 0 := (hE.source_incoming i).le hp
    rw [he]
    exact hc.le_neg_one _ (show p.1 - r ≤ -b by linarith)
  have ht' (k) {z : ℝ × N.Space} (hz : z ∈ (e' k).target) : 1 ≤ t₁ z := by
    obtain ⟨p, hp, rfl⟩ := (e' k).image_source_eq_target.ge hz
    have hp : 0 < p.1 := (hE.source_outgoing k).le hp
    rw [he']
    exact hc.one_le _ (show b ≤ p.1 + r by linarith)
  have hd (k j) : Disjoint (n k).target
      (Sum.elim (fun i => (e i).target) (fun k => (e' k).target) j) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := abs_lt.1 (hnt k z hz)
    rcases j with j | j
    · linarith [ht j hz']
    · linarith [ht' j hz']
  obtain ⟨y₀⟩ : Nonempty N.Space := inferInstance
  have hl : t₁ (-r - 2, y₀) < 0 :=
    (hc.le_neg_one _ (show -r - 2 ≤ -b by linarith)).trans_lt neg_one_lt_zero
  have hr' : 0 < t₁ (r, y₀) := one_pos.trans_le (hc.one_le _ hbr)
  have hC : IsLineCut N.frame.cylinder Q e e' n {z | t₁ z < 0} {z | 0 < t₁ z} := by
    refine ⟨hE, hcut, ⟨_, hl⟩, ⟨_, hr'⟩, fun k => ⟨hnp k, _, hK, fun p hp => ?_⟩, ?_,
      fun i z hz => (ht _ hz).trans_lt neg_one_lt_zero, fun i => i.elim, fun i => i.elim,
      fun k z hz => one_pos.trans_le (ht' _ hz)⟩
    · rw [hn]
      exact congrArg P (hρn _ _ (abs_lt.2 ((hcut.source_eq k).le hp).1))
    · rintro (k | k) (j | j) hne
      · exact hnd (ne_of_apply_ne _ hne)
      · exact hd k j
      · exact (hd j k).symm
      · exact hE.disjoint (ne_of_apply_ne _ hne)
  -- the values
  obtain ⟨⟨L, a, S, hL⟩, ⟨R, _, _, hR⟩, hX⟩ := hC.exists_value_comp F
  have h1 : (fun i p => e (.inl i) p) = fun (_ : Unit) (p : ℝ × N.Space) => (p.1 - r, p.2) :=
    funext fun i => funext fun p => he (.inl i) p
  have h2 : (fun i p => e' (.inr i) p) = fun (_ : Unit) (p : ℝ × N.Space) => (p.1 + r, p.2) :=
    funext fun i => funext fun p => he' (.inr i) p
  obtain ⟨X, _, _, hX'⟩ := exists_isLined hT hN hQ hr fun p hp => congrArg P (hfar hp)
  obtain ⟨σ, hσ, hσ'⟩ := exists_value_eq F hT hN hr (fun p hp => congrArg P (hfar hp)) hPQ hX'
  obtain ⟨τ, -, hτ⟩ := hX (h1 ▸ h2 ▸ hX') hL hR
  rw [h1] at hL
  have hL : L.IsLined N.frame.cylinder Q {z | t₁ z < 0} (fun _ p => (p.1 - r, p.2))
    (fun _ => lateEnd (n ())) a S := hL
  obtain ⟨f, hf⟩ := F.exists_linearMap L
  refine ⟨f, F.injective_of_value_eq_sum hf hσ fun b d hb hb' x ξ p q hx hξ =>
    (hσ' x ξ).symm.trans (hτ b d hb hb' x ξ p q hx hξ), fun θ hθ x => ?_, fun x => ?_⟩
  · refine hL.map_mu hf (θ := fun z => θ (ρ z)) (hθ.contMDiff.comp hρ).contMDiffOn
      (fun z _ => hθ.norm_eq_one _) (fun p hp => ?_) (fun p hp => ?_) x
    · exact congrArg θ (hfar (lt_abs.2 (.inr (by linarith))))
    · have h3 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
      have h4 : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [lateEnd_apply, hn]
      exact congrArg θ (hρn _ p.2 (by rwa [abs_neg, abs_of_pos h3]))
  · refine hL.map_muPoint hf isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ (-r - 2, y₀)) ?_ ?_ x
    · exact ⟨_, mem_connectedComponentIn hl, (-2, y₀), by norm_num, Prod.ext (by ring) rfl⟩
    · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.Space
      have h3 : -1 < -(1 + 1 : ℝ)⁻¹ := by norm_num
      obtain ⟨z, hz, hz'⟩ := exists_lt_of_connectedComponentIn hc.continuous_time hl hr'.le
        (ε := -(1 + 1)⁻¹) (by norm_num)
      have h4 : z ∈ {z | t₁ z < 0} := connectedComponentIn_subset _ _ hz
      exact ⟨z, hz, (Join.mem_image_lateEnd zero_le_one).2 ⟨t₁ z, (c₁.symm z).2, hz', h4,
        (hn _ _).trans (hc.apply_time (abs_lt.2 ⟨h3.trans hz', h4.trans one_pos⟩))⟩⟩

end FurtherProofs.InstantonKnot
