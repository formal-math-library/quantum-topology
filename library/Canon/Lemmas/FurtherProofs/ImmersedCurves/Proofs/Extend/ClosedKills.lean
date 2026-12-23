/-
The closed diagram has no hat homology.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Descent
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.HoleRetract
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.PuncturedPotential
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.PuncturedSystems

/-!
# The closed diagram has no hat homology

In the surface of the closed diagram without its basepoint the collar and the small circle on
the side of the diagram are killed, each by the β-circles and the other one: the region between
them is the surface of the bordered diagram without one point, retracted off a disc.  So the upper
system slides to the β-circles and the small circle.  The latter misses the lower circles and
leaves with them the basepoint in every component, so the hat homology modulo two vanishes.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedKills`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.killed_image_of_retraction`: one circle kills the other.
* `FloerTheory.BorderedUniqueness.Extend.hasHatRank_closedDiagram`: the closed diagram has no hat
  homology.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function Manifold3 HeegaardFloer BorderedFloer BorderedFloer.Gluing
  FloerAnalysis FarFloer.Based FloerTheory.BorderedUniqueness.CodeSquare
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle)
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Extend

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {ε : ℝ}

/-- The surface off the two open discs. -/
def coreSet (H : AnalyticBorderedDiagram torusCircle) (ε : ℝ) : Set H.Surface :=
  (H.endChart.symm '' ball 0 (1 / 2) ∪ H.endChart.symm '' ball (3 / 4) ε)ᶜ

/-- The small circle about the point at the radius `3/4`. -/
def smallCircle (H : AnalyticBorderedDiagram torusCircle) (ε : ℝ) (u : Circle) : H.Surface :=
  H.endChart.symm (3 / 4 + (ε : ℂ) * (0 + u))

/-- A point of the chart is in the image of a set of coordinates when its coordinate is in it. -/
theorem symm_mem_image_iff {z : ℂ} (hz : ‖z‖ < 1) {A : Set ℂ} (hA : A ⊆ ball 0 1) :
    H.endChart.symm z ∈ H.endChart.symm '' A ↔ z ∈ A :=
  H.endChart.symm.injOn.mem_image_iff
    (fun _ ha => mem_endChart_target H (mem_ball_zero_iff.1 (hA ha))) (mem_endChart_target H hz)

/-- The closed small disc lies between the radii `5/8` and `7/8`. -/
theorem norm_mem_of_dist_le (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {z : ℂ} (hz : ‖z - 3 / 4‖ ≤ ε) :
    ‖z‖ ∈ Ioo (5 / 8 : ℝ) (7 / 8) :=
  norm_mem_of_mem_closedBall hε (by rw [mem_closedBall, dist_eq_norm]; linarith [hε.1])

/-- The closed small disc lies in the unit disc. -/
theorem ball_subset_unit (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    closedBall (3 / 4 : ℂ) ε ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2
  ((norm_mem_of_dist_le hε (by rwa [← dist_eq_norm])).2.trans (by norm_num))

/-- The coordinates of the core. -/
theorem symm_mem_coreSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {z : ℂ} (hz : ‖z‖ < 1)
    (h0 : 1 / 2 ≤ ‖z‖) (h1 : ε ≤ ‖z - 3 / 4‖) : H.endChart.symm z ∈ coreSet H ε := by
  rintro (h | h)
  · exact ((mem_ball_zero_iff.1 ((symm_mem_image_iff hz
      (ball_subset_ball (by norm_num))).1 h)).trans_le h0).false
  · have := (symm_mem_image_iff hz (ball_subset_closedBall.trans (ball_subset_unit hε))).1 h
    rw [mem_ball, dist_eq_norm] at this
    linarith

/-- Outside the chart everything is in the core. -/
theorem mem_coreSet_of_notMem_source (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {x : H.Surface}
    (hx : x ∉ H.endChart.source) : x ∈ coreSet H ε := fun h =>
  h.elim (notMem_disc H hx (ball_subset_ball (by norm_num)))
    (notMem_disc H hx (ball_subset_closedBall.trans (ball_subset_unit hε)))

/-- The core is closed. -/
theorem isClosed_coreSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) : IsClosed (coreSet H ε) :=
  ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun _ hz => mem_endChart_target H
      (mem_ball_zero_iff.1 (ball_subset_ball (by norm_num) hz))).union
    (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun _ hz => mem_endChart_target H
      (mem_ball_zero_iff.1 (ball_subset_unit hε (ball_subset_closedBall hz))))).isClosed_compl

/-- In the capped surface the small circle is that of the disc about the side point. -/
theorem range_smallCircle (ε : ℝ) :
    right cap H '' range (smallCircle H ε) = sideDisc H ε '' sphere 0 1 := by
  rw [← range_comp, ← BP.range_discCircle]
  rfl

/-- The coordinates of the small circle are at distance `ε` from its centre. -/
theorem norm_smallCircle_coord (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) (u : Circle) :
    ‖3 / 4 + (ε : ℂ) * (0 + u) - 3 / 4‖ = ε := by
  rw [add_sub_cancel_left, zero_add, norm_mul, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg hε.1.le, mul_one]

/-- The small circle is continuous. -/
theorem continuous_smallCircle (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    Continuous (smallCircle H ε) :=
  H.endChart.continuousOn_symm.comp_continuous (by fun_prop) fun u => mem_endChart_target H
    ((norm_mem_of_dist_le hε (norm_smallCircle_coord hε u).le).2.trans (by norm_num))

/-- The small circle is in the chart and the core, outside the radius `5/8`. -/
theorem smallCircle_spec (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) (u : Circle) :
    smallCircle H ε u ∈ H.endChart.source ∧ smallCircle H ε u ∈ coreSet H ε ∧
      5 / 8 < ‖H.endChart (smallCircle H ε u)‖ := by
  set z : ℂ := 3 / 4 + (ε : ℂ) * (0 + u) with hz
  have hd : ‖z - 3 / 4‖ = ε := norm_smallCircle_coord hε u
  obtain ⟨h1, h2⟩ := norm_mem_of_dist_le hε hd.le
  have ht := mem_endChart_target H (show ‖z‖ < 1 by linarith)
  refine ⟨H.endChart.map_target ht, symm_mem_coreSet hε (by linarith) (by linarith) hd.ge, ?_⟩
  rw [smallCircle, ← hz, H.endChart.right_inv ht]
  exact h1

/-- The circle of radius `1/2` is in the core. -/
theorem halfCircle_mem_coreSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) (u : Circle) :
    halfCircle H u ∈ coreSet H ε := by
  have hn := Nice.norm_half u
  refine symm_mem_coreSet hε (by rw [hn]; norm_num) hn.ge (le_of_not_ge fun h => ?_)
  linarith [(norm_mem_of_dist_le hε h).1]

/-- The β-circles are in the core. -/
theorem betaSet_subset_coreSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) : H.betaSet ⊆ coreSet H ε :=
  fun _ hy => mem_coreSet_of_notMem_source hε (notMem_source_of_mem_betaSet H hy)

/-- **One circle kills the other.**  Off a point `a` a retraction `ρ` sends what is outside an
open part `O` of a closed set `B` to the core and the rest of `B` to `K`.  A cocycle of the image
of the core with potentials on the images of `K` and of the β-circles has one on the image of
every set of the core that `ρ` fixes and that misses `B`, the β-circles and the point. -/
theorem killed_image_of_retraction {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] {f : H.Surface → X} {S : Set H.Surface} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hfi : InjOn f S) {a : H.Surface} {ρ : H.Surface → H.Surface}
    (hρ : ContinuousOn ρ {a}ᶜ) {B O K T : Set H.Surface} (hB : IsClosed B) (hO : IsOpen O)
    (hOB : O ⊆ B) (hρS : ∀ x, x ≠ a → x ∉ O → ρ x ∈ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hBK : ∀ x ∈ B, x ≠ a → x ∉ O → ρ x ∈ K) (hfix : ∀ x ∈ H.betaSet ∪ T, ρ x = x)
    (hoff : ∀ x ∈ H.betaSet ∪ T, x ≠ a ∧ x ∉ B) (hTb : Disjoint T H.betaSet)
    {φ : X → X → G} (hφ : IsLocalCocycle φ) (hφK : Killed φ (f '' K))
    (hφb : ∀ j, Killed φ (f '' range (upperCircles H j))) : Killed φ (f '' T) := by
  classical
  have := RiemannSurface.toT2Space (X := H.Surface)
  set Z : Set H.Surface := {a}ᶜ
  set B' : Set Z := Subtype.val ⁻¹' B
  let m : Z → X := fun z => f (ρ z)
  have hm : ContinuousOn m (Subtype.val ⁻¹' Oᶜ) :=
    hf.comp (hρ.comp continuous_subtype_val.continuousOn fun z _ => z.2) fun z hz => hρS z z.2 hz
  have hS' : ∀ x ∈ H.betaSet ∪ T, x ∈ S := fun x hx =>
    hfix x hx ▸ hρS x (hoff x hx).1 fun h => (hoff x hx).2 (hOB h)
  obtain ⟨ψ, hψ, hpull, hback⟩ := exists_cocycle_extended hφ
    (hK.image_of_continuousOn (hf.mono hKS)) hφK (hB.preimage continuous_subtype_val)
    (m := m) (B := B') (hm.mono fun z hz h => hz (hOB h)) fun N hN hKN z hz => by
      by_cases hzO : (z : H.Surface) ∈ O
      · exact ((hO.preimage continuous_subtype_val).mem_nhds hzO |> Filter.mem_of_superset)
          (fun y hy => Or.inl (hOB hy))
      · filter_upwards [eventually_nhdsWithin_iff.1 ((hm z hzO).eventually
          (hN.mem_nhds (hKN ⟨_, hBK z hz z.2 hzO, rfl⟩)))] with y hy
        by_cases hyO : (y : H.Surface) ∈ O
        exacts [.inl (hOB hyO), .inr (hy hyO)]
  have hbeta : ∀ j, Killed ψ (Subtype.val ⁻¹' range (upperCircles H j)) := fun j =>
    hpull (f '' range (upperCircles H j)) _ (fun z hz =>
      (hoff z (.inl (range_upperCircles_subset H j hz))).2)
      (fun z hz => ⟨z, hz, by simp [m, hfix z (.inl (range_upperCircles_subset H j hz))]⟩) (hφb j)
  have hab : a ∉ ⋃ j, range (upperCircles H j) := by
    rw [iUnion_range_upperCircles]
    exact fun h => (hoff a (.inl h)).1 rfl
  have hk := killed_compl_of_isSystem_punctured (Nat.succ_pos _) (isOfType_surface H)
    (isSystem_upperCircles H) hab hψ hbeta
  rw [iUnion_range_upperCircles] at hk
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨fun _ => 1, by simp⟩
  have : Nonempty H.Surface := ⟨t⟩
  let r : X → Z := fun x => if hx : invFunOn f S x ∈ Z then ⟨_, hx⟩ else ⟨t, (hoff t (.inr ht)).1⟩
  have hinv : ∀ y ∈ S, invFunOn f S (f y) = y := fun y hy => hfi.leftInvOn_invFunOn hy
  have hrval : ∀ y ∈ T, (r (f y) : H.Surface) = y := fun y hy => by
    have hy' : invFunOn f S (f y) ∈ Z := by
      rw [hinv y (hS' y (.inr hy))]; exact (hoff y (.inr hy)).1
    simp only [r, dif_pos hy', hinv y (hS' y (.inr hy))]
  have hinvc : ContinuousOn (invFunOn f S) (f '' S) := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨f '' (S ∩ C), ((hS.inter hC).isCompact.image_of_continuousOn
        (hf.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨⟨y, ⟨hy, by rwa [mem_preimage, hinv y hy] at hx⟩, rfl⟩, ⟨y, hy, rfl⟩⟩
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨by rw [mem_preimage, hinv y hy.1]; exact hy.2, h⟩
  refine hback _ (Subtype.val ⁻¹' T) r (fun z hz => (hoff z (.inr hz)).2) ?_ ?_ ?_
    (hk.mono fun z hz => disjoint_left.1 hTb hz)
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((hinvc.mono
      (image_mono fun y hy => hS' y (.inr hy))).congr ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact (hrval y hy).trans (hinv y (hS' y (.inr hy))).symm
  · rintro _ ⟨y, hy, rfl⟩
    exact show (r (f y) : H.Surface) ∈ T by rw [hrval y hy]; exact hy
  · rintro _ ⟨y, hy, rfl⟩
    simp [m, hrval y hy, hfix y (.inr hy)]

/-- Where the retraction along the radii maps to. -/
theorem radialPush_spec {x : H.Surface} (hne : x ≠ H.puncture) :
    radialPush H x = x ∧ x ∉ H.endChart.symm '' ball 0 (1 / 2) ∨
      ∃ z : ℂ, ‖z‖ = 1 / 2 ∧ radialPush H x = H.endChart.symm z := by
  by_cases hx : x ∈ H.endChart.symm '' ball 0 (1 / 2)
  · obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hv
    have ht := mem_endChart_target H (hv.trans (by norm_num))
    have hz := chart_ne_zero H (H.endChart.map_target ht) hne
    rw [H.endChart.right_inv ht] at hz
    refine .inr ⟨_, (norm_push hz).trans (max_eq_right hv.le), ?_⟩
    rw [radialPush, if_pos (H.endChart.map_target ht), H.endChart.right_inv ht]
  · exact .inl ⟨radialPush_of_notMem H hx, hx⟩

/-- The small circle is killed by the β-circles and the collar. -/
theorem killed_smallCircle {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {f : H.Surface → X}
    (hf : ContinuousOn f (coreSet H ε)) (hfi : InjOn f (coreSet H ε)) {φ : X → X → G}
    (hφ : IsLocalCocycle φ) (hφK : Killed φ (f '' range (halfCircle H)))
    (hφb : ∀ j, Killed φ (f '' range (upperCircles H j))) :
    Killed φ (f '' range (smallCircle H ε)) := by
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hT : H.betaSet ∪ range (smallCircle H ε) ⊆ coreSet H ε :=
    union_subset (betaSet_subset_coreSet hε)
      (range_subset_iff.2 fun u => (smallCircle_spec hε u).2.1)
  refine killed_image_of_retraction (isClosed_coreSet hε) hf hfi
    (a := H.endChart.symm (3 / 4)) (continuousOn_holeRetract hε)
    (Nice.isClosed_disc H (r := 1 / 2) (by norm_num))
    (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun _ hz =>
      mem_endChart_target H (mem_ball_zero_iff.1 (hsub hz)))
    (image_mono ball_subset_closedBall) (fun x hne hx => ?_)
    (isCompact_range (continuous_iff_continuousAt.2 fun u =>
      (Nice.halfCircle_regular H u).1.continuousAt))
    (range_subset_iff.2 (halfCircle_mem_coreSet hε)) (fun x hxB _ hx => ?_)
    (fun x hx => holeRetract_of_notMem hε fun h => hT hx (.inr h)) (fun x hx => ⟨?_, ?_⟩)
    (disjoint_left.2 fun _ ⟨u, hu⟩ h => notMem_source_of_mem_betaSet H h
      (hu ▸ (smallCircle_spec hε u).1)) hφ hφK hφb
  · obtain ⟨h1, h2⟩ := holeRetract_spec hε hne
    rintro (h | h)
    · by_cases he : holeRetract H ε x = x
      · exact hx (he ▸ h)
      · obtain ⟨v, hv, hve⟩ := h2 he
        rw [mem_sphere, dist_eq_norm] at hv
        obtain ⟨h5, h7⟩ := norm_mem_of_dist_le hε hv.le
        rw [← hve, symm_mem_image_iff (by linarith) hsub, mem_ball_zero_iff] at h
        linarith
    · exact h1 h
  · obtain ⟨v, hv, rfl⟩ := hxB
    rw [mem_closedBall_zero_iff] at hv
    have hv' : ‖v‖ = 1 / 2 := hv.antisymm (not_lt.1 fun h =>
      hx ⟨v, mem_ball_zero_iff.2 h, rfl⟩)
    refine ⟨⟨2 * v, by simp [Submonoid.unitSphere, hv']⟩, ?_⟩
    rw [holeRetract_of_notMem hε fun h => ?_]
    · simp [halfCircle, mul_div_cancel_left₀]
    · have := (symm_mem_image_iff (by linarith)
        (ball_subset_closedBall.trans (ball_subset_unit hε))).1 h
      rw [mem_ball, dist_eq_norm] at this
      linarith [(norm_mem_of_dist_le hε this.le).1]
  · rintro rfl
    exact hT hx (.inr ⟨_, mem_ball_self hε.1, rfl⟩)
  · rcases hx with hx | ⟨u, rfl⟩
    · exact notMem_disc H (notMem_source_of_mem_betaSet H hx)
        (closedBall_subset_ball (by norm_num))
    · rw [Nice.mem_disc_iff H (smallCircle_spec hε u).1 (by norm_num)]
      linarith [(smallCircle_spec (H := H) hε u).2.2]

/-- The collar is killed by the β-circles and the small circle. -/
theorem killed_halfCircle {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {f : H.Surface → X}
    (hf : ContinuousOn f (coreSet H ε)) (hfi : InjOn f (coreSet H ε)) {φ : X → X → G}
    (hφ : IsLocalCocycle φ) (hφK : Killed φ (f '' range (smallCircle H ε)))
    (hφb : ∀ j, Killed φ (f '' range (upperCircles H j))) :
    Killed φ (f '' range (halfCircle H)) := by
  have := RiemannSurface.toT2Space (X := H.Surface)
  have hsub := ball_subset_unit hε
  have hT : H.betaSet ∪ range (halfCircle H) ⊆ coreSet H ε :=
    union_subset (betaSet_subset_coreSet hε) (range_subset_iff.2 (halfCircle_mem_coreSet hε))
  refine killed_image_of_retraction (isClosed_coreSet hε) hf hfi (a := H.puncture)
    (continuousOn_radialPush H) (B := H.endChart.symm '' closedBall (3 / 4) ε)
    (((isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono
      fun _ hz => mem_endChart_target H (mem_ball_zero_iff.1 (hsub hz)))).isClosed)
    (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun _ hz =>
      mem_endChart_target H (mem_ball_zero_iff.1 (hsub (ball_subset_closedBall hz))))
    (image_mono ball_subset_closedBall) (fun x hne hx => ?_)
    (isCompact_range (continuous_smallCircle hε))
    (range_subset_iff.2 fun u => (smallCircle_spec hε u).2.1) (fun x hxB _ hx => ?_)
    (fun x hx => radialPush_of_notMem H fun h => hT hx (.inl h)) (fun x hx => ⟨?_, ?_⟩)
    (disjoint_left.2 fun _ ⟨u, hu⟩ h => notMem_source_of_mem_betaSet H h
      (hu ▸ (Nice.halfCircle_spec H u).1)) hφ hφK hφb
  · rcases radialPush_spec hne with ⟨he, h⟩ | ⟨z, hz, he⟩
    · rw [he]
      exact fun hh => hh.elim h hx
    · rw [he]
      refine symm_mem_coreSet hε (by rw [hz]; norm_num) hz.ge (le_of_not_ge fun h => ?_)
      linarith [(norm_mem_of_dist_le hε h).1]
  · obtain ⟨v, hv, rfl⟩ := hxB
    rw [mem_closedBall, dist_eq_norm] at hv
    obtain ⟨h5, h7⟩ := norm_mem_of_dist_le hε hv
    have hv' : ‖v - 3 / 4‖ = ε := hv.antisymm (not_lt.1 fun h =>
      hx ⟨v, by rwa [mem_ball, dist_eq_norm], rfl⟩)
    refine ⟨⟨(v - 3 / 4) / ε, ?_⟩, ?_⟩
    · simp [Submonoid.unitSphere, hv', Real.norm_of_nonneg hε.1.le, hε.1.ne']
    · rw [radialPush_of_notMem H fun h => ?_]
      · simp [smallCircle, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.1.ne')]
      · have := mem_ball_zero_iff.1
          ((symm_mem_image_iff (by linarith) (ball_subset_ball (by norm_num))).1 h)
        linarith
  · rintro rfl
    exact hT hx (.inl (puncture_mem H (by norm_num)))
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hv
    obtain ⟨h5, h7⟩ := norm_mem_of_dist_le hε hv
    have ht := mem_endChart_target H (show ‖v‖ < 1 by linarith)
    rcases hx with hx | ⟨u, hu⟩
    · exact notMem_source_of_mem_betaSet H hx (H.endChart.map_target ht)
    · have := congrArg H.endChart hu
      rw [(Nice.halfCircle_spec H u).2.1, H.endChart.right_inv ht] at this
      rw [← this, Nice.norm_half] at h5
      norm_num at h5

/-- The core is kept when capping off. -/
theorem right_image_coreSet_subset_keptSet (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    right cap H '' coreSet H ε ⊆ keptSet H ε := by
  rintro _ ⟨y, hy, rfl⟩ (h | ⟨x, ⟨z, hz, rfl⟩, hxy⟩)
  · exact h.1 (Nice.right_mem_outer_or_collar H fun h => hy (.inl h))
  · refine hy (.inr ⟨z, hz, (right cap H).injOn (Nice.outside_subset_source H
      (disc_notMem hε (ball_subset_closedBall_two hε hz)))
      (mem_piece' cap H fun h => hy (.inl h)) hxy⟩)

/-- **The closed diagram has no hat homology.** -/
theorem hasHatRank_closedDiagram {Y : Type} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y]
    {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {w : Y} (h : IsClosing H ε ι w)
    (hD : (closedDiagram h).IsAdmissible) : HasHatRank (closedDiagram h) 0 := by
  classical
  have hε := h.radius_mem
  have hd := h.disjoint_curves
  have : CompactSpace (closedDiagram h).Surface := (closedDiagram h).isOfType.compactSpace
  have : SecondCountableTopology (closedDiagram h).Surface :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  have := HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface cap H)
  -- the two families in the surface of the diagram
  set c₁ : Fin (H.alphaCount + 2) → Circle → H.Surface := fun j =>
    Sum.elim (upperCircles H) (fun _ => halfCircle H) (closeUpper.symm j) with hc₁
  set c₂ : Fin (H.alphaCount + 2) → Circle → H.Surface := fun j =>
    Sum.elim (upperCircles H) (fun _ => smallCircle H ε) (closeUpper.symm j) with hc₂
  have hup : ∀ j, closedUpper H j = right cap H ∘ c₁ j := fun j => by
    simp only [hc₁, closedUpper]
    rcases closeUpper.symm j with j | j <;> rfl
  have hc₁S : ∀ j, range (c₁ j) ⊆ coreSet H ε := fun j => by
    simp only [hc₁]
    rcases closeUpper.symm j with j | j
    exacts [(range_upperCircles_subset H j).trans (betaSet_subset_coreSet hε),
      range_subset_iff.2 (halfCircle_mem_coreSet hε)]
  have hc₂S : ∀ j, range (c₂ j) ⊆ coreSet H ε := fun j => by
    simp only [hc₂]
    rcases closeUpper.symm j with j | j
    exacts [(range_upperCircles_subset H j).trans (betaSet_subset_coreSet hε),
      range_subset_iff.2 fun u => (smallCircle_spec hε u).2.1]
  have hkeep := right_image_coreSet_subset_keptSet (H := H) hε
  have hsrc : ∀ y ∈ coreSet H ε, y ∈ (right cap H).source ∧ right cap H y ∈ ι.source := fun y hy =>
    ⟨mem_piece' cap H fun h => hy (.inl h), h.isCapOff.subset_source (hkeep ⟨y, hy, rfl⟩)⟩
  have hc₂e : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (right cap H ∘ c₂ j) := fun j => by
    simp only [hc₂]
    rcases e : closeUpper.symm j with i | i
    · have := (closedUpper_spec H).1 j
      rwa [show closedUpper H j = right cap H ∘ upperCircles H i by simp [closedUpper, e]] at this
    · exact (isDisc_sideDisc hε).isSmoothEmbedding_discCircle (c := 0)
        (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two))
  have hc₂d : Pairwise fun i j => Disjoint (range (c₂ i)) (range (c₂ j)) := fun i j hij => by
    have hne := closeUpper.symm.injective.ne hij
    have hbs : ∀ l, Disjoint (range (upperCircles H l)) (range (smallCircle H ε)) := fun l =>
      disjoint_left.2 fun x hx ⟨u, hu⟩ => notMem_source_of_mem_betaSet H
        (range_upperCircles_subset H l hx) (hu ▸ (smallCircle_spec hε u).1)
    simp only [hc₂]
    revert hne
    generalize closeUpper.symm i = x
    generalize closeUpper.symm j = y
    rcases x with x | x <;> rcases y with y | y <;> intro hne
    · exact (isSystem_upperCircles H).disjoint fun e => hne (congrArg _ e)
    · exact hbs x
    · exact (hbs y).symm
    · exact absurd (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) x y)) hne
  have hU₂ : (⋃ j, range (right cap H ∘ c₂ j)) =
      right cap H '' H.betaSet ∪ sideDisc H ε '' sphere 0 1 := by
    simp only [range_comp, ← image_iUnion, hc₂, closeUpper.symm.surjective.iUnion_comp
      (fun x => range (Sum.elim (upperCircles H) (fun _ => smallCircle H ε) x)), iUnion_sum,
      Sum.elim_inl, Sum.elim_inr, iUnion_range_upperCircles, iUnion_const, image_union,
      range_smallCircle]
  have hK₂ : (⋃ j, range (right cap H ∘ c₂ j)) ⊆ keptSet H ε := iUnion_subset fun j => by
    rw [range_comp]; exact (image_mono (hc₂S j)).trans hkeep
  -- the two systems off the basepoint
  obtain ⟨γ, hγv, hγ⟩ := exists_isCompleteSystem (D := closedDiagram h) rfl
    (n := H.alphaCount + 2) (closedDiagram h).upper_isSmoothEmbedding
    (closedDiagram h).upper_disjoint (fun l hl => (closedDiagram h).w_notMem l (.inr hl))
    fun p hp l => by
      obtain ⟨m, hm, -⟩ := (closedDiagram h).upper_component p hp
      rwa [Subsingleton.elim (α := Fin 1) l m]
  obtain ⟨δ, hδv, hδ⟩ := exists_isCompleteSystem (D := closedDiagram h) rfl
    (c := fun j => ι ∘ (right cap H ∘ c₂ j))
    (fun j => isSmoothEmbedding_capping h.isCapOff (hc₂e j) (by
      rw [range_comp]; exact (image_mono (hc₂S j)).trans hkeep))
    (fun i j hij => by
      show Disjoint (range (ι ∘ (right cap H ∘ c₂ i))) (range (ι ∘ (right cap H ∘ c₂ j)))
      rw [range_comp, range_comp, range_comp, range_comp]
      exact ((hc₂d hij).image (right cap H).injOn (fun y hy => (hsrc y (hc₂S i hy)).1)
        fun y hy => (hsrc y (hc₂S j hy)).1).image ι.injOn
          (image_subset_iff.2 fun y hy => (hsrc y (hc₂S i hy)).2)
          (image_subset_iff.2 fun y hy => (hsrc y (hc₂S j hy)).2))
    (fun l => show w ∉ ⋃ j, range (ι ∘ (right cap H ∘ c₂ j)) by
      rw [iUnion_range_comp]; exact h.notMem_image hK₂)
    fun (p : Y) hp l => by
      change p ∉ ⋃ j, range (ι ∘ (right cap H ∘ c₂ j)) at hp
      show w ∈ connectedComponentIn (⋃ j, range (ι ∘ (right cap H ∘ c₂ j)))ᶜ p
      rw [iUnion_range_comp] at hp ⊢
      exact h.mem_component (isClosed_iUnion_of_finite fun j => (isCompact_range
        (hc₂e j).isEmbedding.continuous).isClosed) hK₂
        (fun x hx => by rw [hU₂] at hx ⊢; exact reach_sideCircle hε hd hx) hp
  -- the map of the core
  let f : H.Surface → punctured (closedDiagram h) := fun y =>
    if hy : ι (right cap H y) ∈ (punctured (closedDiagram h) : Set (closedDiagram h).Surface) then
      ⟨_, hy⟩ else γ 0 1
  have hfv : ∀ y ∈ coreSet H ε, (f y : (closedDiagram h).Surface) = ι (right cap H y) :=
      fun y hy => by
    have hy' : ι (right cap H y) ∈ (punctured (closedDiagram h) : Set (closedDiagram h).Surface) :=
      fun hw => h.notMem_target
      ((range_w_closedDiagram h).subset hw ▸ ι.map_source (hsrc y hy).2)
    simp only [f, dif_pos hy']
    rfl
  have hfc : ContinuousOn f (coreSet H ε) := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((ι.continuousOn.comp ((right cap H).continuousOn.mono fun y hy => (hsrc y hy).1)
      fun y hy => (hsrc y hy).2).congr hfv)
  have hfi : InjOn f (coreSet H ε) := fun y hy y' hy' e => by
    have := congrArg Subtype.val e
    rw [hfv y hy, hfv y' hy'] at this
    exact (right cap H).injOn (hsrc y hy).1 (hsrc y' hy').1
      (ι.injOn (hsrc y hy).2 (hsrc y' hy').2 this)
  have hγr : ∀ j, range (γ j) = f '' range (c₁ j) := fun j => by
    rw [← range_comp]
    refine congrArg range (funext fun u => Subtype.ext ((congrFun (hγv j) u).trans ?_))
    rw [comp_apply, hfv _ (hc₁S j (mem_range_self u))]
    exact congrArg ι (congrFun (hup j) u)
  have hδr : ∀ j, range (δ j) = f '' range (c₂ j) := fun j => by
    rw [← range_comp]
    refine congrArg range (funext fun u => Subtype.ext ((congrFun (hδv j) u).trans ?_))
    rw [comp_apply, hfv _ (hc₂S j (mem_range_self u))]
    rfl
  have hinl : ∀ i, c₁ (closeUpper (.inl i)) = upperCircles H i ∧
      c₂ (closeUpper (.inl i)) = upperCircles H i := fun i => by simp [hc₁, hc₂]
  have hinr : c₁ (closeUpper (.inr 0)) = halfCircle H ∧
      c₂ (closeUpper (.inr 0)) = smallCircle H ε := by simp [hc₁, hc₂]
  have hjoin : Sutured.Slides.SystemsJoined γ δ := by
    refine Sutured.Slides.systemsJoined_of_killed hγ hδ (fun j => ?_) fun j => ?_
    all_goals
      intro G _ φ hφ hk
      obtain ⟨x, rfl⟩ := closeUpper.surjective j
      rcases x with x | x
    · have : Killed φ (range (γ (closeUpper (.inl x)))) := hk _
      rw [hδr, (hinl x).2]
      rwa [hγr, (hinl x).1] at this
    · obtain rfl : x = 0 := Fin.fin_one_eq_zero x
      rw [hδr, hinr.2]
      exact killed_smallCircle hε hfc hfi hφ
        ((congrArg (Killed φ) (by dsimp only; rw [hγr, hinr.1])).mp (hk (closeUpper (.inr 0))))
        fun i => (congrArg (Killed φ) (by dsimp only; rw [hγr, (hinl i).1])).mp
          (hk (closeUpper (.inl i)))
    · have : Killed φ (range (δ (closeUpper (.inl x)))) := hk _
      rw [hγr, (hinl x).1]
      rwa [hδr, (hinl x).2] at this
    · obtain rfl : x = 0 := Fin.fin_one_eq_zero x
      rw [hγr, hinr.1]
      exact killed_halfCircle hε hfc hfi hφ
        ((congrArg (Killed φ) (by dsimp only; rw [hδr, hinr.2])).mp (hk (closeUpper (.inr 0))))
        fun i => (congrArg (Killed φ) (by dsimp only; rw [hδr, (hinl i).2])).mp
          (hk (closeUpper (.inl i)))
  -- the small circle misses the lower circles
  have hside : range (Subtype.val ∘ δ (closeUpper (.inr 0))) =
      ι '' (sideDisc H ε '' sphere 0 1) := by
    rw [hδv]
    show range (ι ∘ (right cap H ∘ c₂ (closeUpper (.inr 0)))) = _
    rw [hinr.2, range_comp, range_comp, range_smallCircle]
  have hlow : circleSet (closedDiagram h).lower = ι '' ⋃ i, range (closedLower H i) :=
    iUnion_range_comp ι (closedLower H)
  have hlK : (⋃ i, range (closedLower H i)) ⊆ keptSet H ε :=
    iUnion_subset h.range_closedLower_subset
  have hsK : sideDisc H ε '' sphere 0 1 ⊆ keptSet H ε :=
    range_smallCircle (H := H) ε ▸ (image_mono (range_subset_iff.2
      fun u => (smallCircle_spec hε u).2.1)).trans hkeep
  refine hasHatRank_zero rfl hD hγv hγ hjoin ?_ (fun (p : Y) hp => ?_) (i := closeUpper (.inr 0))
  · rw [hside, hlow]
    refine Disjoint.image ?_ ι.injOn (hsK.trans h.isCapOff.subset_source)
      (hlK.trans h.isCapOff.subset_source)
    rw [iUnion_closedLower]
    exact disjoint_left.2 fun x hx hl => image_sideDisc_subset_compl hε hd
      (image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two)) hx)
      (.inl hl)
  · rw [hside, hlow] at hp ⊢
    change p ∉ (ι '' (⋃ i, range (closedLower H i)) : Set Y) ∪ ι '' (sideDisc H ε '' sphere 0 1)
      at hp
    refine ⟨w, (range_w_closedDiagram h).symm.subset rfl, ?_⟩
    show w ∈ connectedComponentIn ((ι '' (⋃ i, range (closedLower H i)) : Set Y) ∪
      ι '' (sideDisc H ε '' sphere 0 1))ᶜ p
    rw [← image_union] at hp ⊢
    refine h.mem_component ?_
      (union_subset hlK hsK) (fun x hx => reach_closedLower_sideCircle hε hd hx) hp
    refine (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((closedLower_spec H).1 i).isEmbedding.continuous).isClosed).union ?_
    exact ((isCompact_sphere 0 1).image_of_continuousOn ((isDisc_sideDisc hε).contMDiffOn
      |>.continuousOn.mono (sphere_subset_closedBall.trans
        (closedBall_subset_ball one_lt_two)))).isClosed

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
