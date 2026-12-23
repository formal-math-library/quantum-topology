/-
The parts between the last links of a cube consist of cylinders and of the last changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageCylinders
import Canon.Lemmas.FurtherProofs.SingularCube.ChangeTimes
import Canon.Lemmas.FurtherProofs.SingularCube.LastLinks

/-!
# The parts between the last links

Between two of the last links of a cube there are the last changes in some of the balls.  For given
times of these changes the part between the links has a metric and the time `passageTime`.  With
them it is the official one: each change happens at its time and is the given one, and where nothing
changes the part is a cylinder over the link in between.

## Main results

* `FurtherProofs.SingularCube.exists_change_or_exists_cylinder`: the changes and the cylinders.
* `FurtherProofs.SingularCube.eventually_passageTime_eq`: the time near a change.
* `FurtherProofs.SingularCube.bijective_passageTime`: the time and the point of the 3-sphere are
  coordinates.
* `FurtherProofs.SingularCube.strictMonoOn_passageTime`,
  `FurtherProofs.SingularCube.passageTime_le_of_mem_ball`: the time grows along the lines, and
  over each ball.
* `FurtherProofs.SingularCube.exists_isIdentification_of_isOpen`: between the changes the part is
  the cylinder over the link in between.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Identifications with a given inverse, which is one near each point. -/
private theorem exists_isIdentification_of_bijective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {F' : MetricBundle T' V} [Nonempty X] {θ : X → X'} (hθ : Function.Bijective θ)
    (hc : Continuous θ) {U : Set X'} (hU : IsOpen U) (h : ∀ x, θ x ∈ U →
      ∃ e : OpenPartialHomeomorph X' X, x ∈ e.target ∧ (∀ y ∈ e.target, e.symm y = θ y) ∧
        F'.IsIdentification F e) :
    ∃ e : OpenPartialHomeomorph X' X, F'.IsIdentification F e ∧ e.source = U ∧
      ∀ z ∈ U, θ (e z) = z := by
  obtain ⟨j, hj, hjθ⟩ := MetricBundle.exists_openPartialHomeomorph (hU.preimage hc)
    hθ.injective.injOn fun x hx => by
      obtain ⟨e, hxe, he, -⟩ := h x hx
      exact ⟨e.symm, hxe, Filter.eventually_of_mem (e.open_target.mem_nhds hxe) he⟩
  have h1 : j.target = U := by
    rw [← j.image_source_eq_target, hj, funext hjθ, image_preimage_eq U hθ.surjective]
  refine ⟨j.symm, MetricBundle.IsIdentification.symm (.of_forall_exists fun x hx => ?_), h1,
    fun z hz => (hjθ _).symm.trans (j.right_inv (h1 ▸ hz))⟩
  obtain ⟨e, hxe, he, hei⟩ := h x (hj.subset hx)
  exact ⟨e.symm, hei.symm, hxe, Filter.eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy =>
    (hjθ y).trans (he y hy).symm⟩

/-- A shortcut for the instances of the orbifolds. -/
local instance : IsManifold (𝓡 3) ∞ S3 := inferInstance

variable {N : ℕ} {X : SaddleCube N}

/-- Late enough the clock is constant on each ball. -/
private theorem SaddleCube.IsBaseClock.eq_of_mem_ball {β : ℝ × S3 → ℝ} (hβ : X.IsBaseClock β)
    {i : Fin N} {x y : S3} (hx : x ∈ X.ball i '' closedBall 0 1)
    (hy : y ∈ X.ball i '' closedBall 0 1) {t : ℝ} (ht : innerLevel (1 : Fin N → Fin 6) i - 2 ≤ t) :
    β (t, x) = β (t, y) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  have hc : Continuous (X.ball i) := (X.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous
  have h1 : IsLocallyConstant fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      β (t, X.ball i z) := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    have h2 : Continuous fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (t, X.ball i z) := by fun_prop
    exact h2.continuousAt.eventually (hβ.eventually_eq_left i (p := (t, X.ball i z))
      (mem_image_of_mem _ (closedBall_subset_closedBall (by norm_num) z.2)) ht)
  exact h1.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Between two of the last links there are only the last changes. -/
private theorem SaddleCube.Realization.exists_change_or_mem_stillRegion (R : X.Realization 5)
    {v u : Fin N → Fin 6} (hv : v ∈ lastLinks N 5) (huv : u ≤ v) {p : ℝ × S3}
    (h1 : R.graph v p.2 < p.1 + 1) (h2 : p.1 < R.graph u p.2 + 1) :
    (∃ i, p.2 ∈ X.ball i '' closedBall 0 1 ∧
      p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ∧
        (v i : ℕ) = 1 ∧ (u i : ℕ) = 0) ∨
      p ∈ stillRegion X.ball v ∨ p ∈ stillRegion X.ball u := by
  by_cases h : ∃ i, p.2 ∈ X.ball i '' closedBall 0 1
  swap
  · exact .inr (.inl fun i hi => (h ⟨i, hi⟩).elim)
  obtain ⟨i, hi⟩ := h
  have h3 {w : Fin N → Fin 6} (hw : p.1 ∈ restTimes i (w i)) : p ∈ stillRegion X.ball w := by
    intro l hl
    obtain rfl | hli := eq_or_ne l i
    · exact hw
    · exact (disjoint_left.1 (X.disjoint hli)
        (image_mono (closedBall_subset_closedBall one_le_two) hl)
          (image_mono (closedBall_subset_closedBall one_le_two) hi)).elim
  rw [(R.eventually_graph_eq_innerLevel v i).self_of_nhdsSet p.2 hi] at h1
  rw [(R.eventually_graph_eq_innerLevel u i).self_of_nhdsSet p.2 hi] at h2
  have hvi := hv i
  have hui : (u i : ℕ) ≤ v i := huv i
  rcases lt_or_ge p.1 (eventTime i (0 : Fin 5)) with h4 | h4
  · refine .inr (.inl (h3 fun j => ⟨fun hj => ?_, fun hj => ?_⟩))
    · linarith [eventTime_add_ten_le hj]
    · obtain rfl : j = 0 := Fin.ext (by have := Fin.le_def.1 hj; simp at this ⊢; omega)
      exact h4
  rcases le_or_gt p.1 (eventTime i (0 : Fin 5) + 1) with h5 | h5
  · refine .inl ⟨i, hi, ⟨h4, h5⟩, ?_, ?_⟩
    · by_contra h6
      linarith [eventTime_add_ten_le (v := v) (i := i) (j := (0 : Fin 5))
        (Fin.le_def.2 (by simp; omega))]
    · by_contra h6
      linarith [innerLevel_add_nine_le (v := u) (i := i) (j := (0 : Fin 5))
        (Fin.le_def.2 (by simp; omega))]
  · refine .inr (.inr (h3 fun j => ⟨fun hj => ?_, fun hj => ?_⟩))
    · obtain rfl | hj0 := eq_or_ne j 0
      · exact h5
      · have : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
        linarith [eventTime_add_ten_le (v := v) (i := i) (j := j) (Fin.le_def.2 (by simp; omega))]
    · linarith [innerLevel_add_nine_le hj]

/-- At the time of a change the links lie before or after it. -/
private theorem SaddleCube.Realization.place_lt_and_lt (R : X.Realization 5) {r : ℝ}
    (hr : 0 < r) {x : ℝ × S3} {i : Fin N} (hi : x.2 ∈ X.ball i '' closedBall 0 1)
    (hx : x.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) (w : Fin N → Fin 6) :
    (w i = 0 → R.place r w x < -(r + 4 + 1 / 20)) ∧
      (w i ≠ 0 → r + 4 + 1 / 20 < R.place r w x) := by
  rw [SaddleCube.Realization.place, (R.eventually_graph_eq_innerLevel w i).self_of_nhdsSet _ hi]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h2 := eventTime_add_ten_le (v := w) (i := i) (j := (0 : Fin 5)) (by rw [hw]; exact le_rfl)
    nlinarith [hx.2]
  · have h2 := innerLevel_add_nine_le (v := w) (i := i) (j := (0 : Fin 5))
      (Fin.le_def.2 (by have := Fin.val_ne_iff.2 hw; simp at this ⊢; omega))
    nlinarith [hx.1]

/-- The orbifold of all changes. -/
private abbrev Whole
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    (R : X.Realization 5) : Type :=
  Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {R : X.Realization 5} {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : X.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : X.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
include hβ hG

/-- Late enough, where nothing changes, the orbifold is a cylinder with the time `β`. -/
private theorem exists_cylinder (c₀) {w : Fin N → Fin 6} {x : ℝ × S3}
    (hw : x ∈ stillRegion X.ball w) (hx : (R.withSteps hs).graph 1 x.2 < x.1 + 2) :
    ∃ c : OpenPartialHomeomorph (ℝ × (R.slice (pictures w)).Space) (Whole c₀ R), x ∈ c.target ∧
      (∀ y ∈ c.target, c.symm y = (β y, (R.homeo _).symm (y : ℝ × S3).2)) ∧
        (∀ z ∈ c.source, β (c z) = z.1) ∧
          (R.slice (pictures w)).bundle.cylinder.toMetricBundle.IsIdentification
            ((R.bundle.stretch G).remodel c₀).toMetricBundle c := by
  have h1 : Continuous ((R.withSteps hs).graph 1) := ((R.withSteps hs).graph 1).contMDiff.continuous
  have hU : IsOpen {p : ℝ × S3 | p ∈ stillRegion X.ball w ∧
      (R.withSteps hs).graph 1 p.2 < p.1 + 2} :=
    (isOpen_stillRegion X.isSaddleCube w).inter
      (isOpen_lt (h1.comp continuous_snd) (continuous_fst.add continuous_const))
  have h2 := ((R.withSteps hs).isClock hβ hG fun p hp => ⟨hp.1, hp.2.le⟩)
    |>.exists_isIdentification_of_mem (hβ.contMDiff.comp ConeManifold.contMDiff_proj) (R.isStill w)
      (fun z _ => rfl) hU ⟨hw, hx⟩ ⟨hw, mem_univ _⟩
  obtain ⟨c, hxc, -, hc, hci⟩ := h2
  refine ⟨_, ?_, ?_, ?_, hci.trans ((R.bundle.stretch G).isIdentification_remodel c₀)⟩
  · exact ⟨trivial, hxc⟩
  · exact fun y hy => hc y hy.2
  · intro z hz
    have h4 := hc _ (c.map_source hz.1)
    rw [c.left_inv hz.1] at h4
    exact (congrArg Prod.fst h4).symm

variable [MeasurableSpace (Whole c₀ R)] [BorelSpace (Whole c₀ R)]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks N 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : lastLinks N 5} (hr : 0 < r) (hf : L.IsNeckClock g f) (hK : IsClockCube (M := Whole c₀ R)
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (huv : u < v) {p : Passage (K v) (K u)} {l : Times (changes v.1 u.1)} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Whole c₀ R) β (cubeClock β f ((R.withSteps hs).place r) v u l) Q)
include hr hf hK huv hQ

omit hβ hG hf huv hQ [MeasurableSpace (Whole c₀ R)] [BorelSpace (Whole c₀ R)] in
/-- During a change a point lies in no wall. -/
private theorem notMem_core {x : ℝ × S3} {i : Fin N} (hi : x.2 ∈ X.ball i '' closedBall 0 1)
    (hx : x.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) (w : lastLinks N 5) :
    x ∉ (K w).core := fun h2 => by
  have h1 := (R.withSteps hs).place_lt_and_lt hr hi hx
  rw [hK.core_eq] at h2
  have h3 : |(R.withSteps hs).place r w.1 x| ≤ r + 4 + 1 / 20 := h2
  rw [abs_le] at h3
  by_cases hw : w.1 i = 0
  · exact ((h1 w).1 hw).not_ge h3.1
  · exact ((h1 w).2 hw).not_ge h3.2

omit hG hQ in
/-- **Near a change** the time is that of the change, up to a constant. -/
theorem eventually_passageTime_eq {x : ℝ × S3} (hxp : x ∈ p.part) {i : Fin N}
    (hi : x.2 ∈ X.ball i '' closedBall 0 1)
    (hx : x.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1))
    (hv : (v.1 i : ℕ) = 1) (hu : (u.1 i : ℕ) = 0) :
    ∀ᶠ y : ℝ × S3 in 𝓝 x, ∀ l : Times (changes v.1 u.1),
      passageTime β g f ((R.withSteps hs).place r) r v u l y =
        y.1 - eventTime i (0 : Fin 5) + l.1 (i, 0) + softMax (changes v.1 u.1) (-l.1) := by
  have hr4 : 0 < r + 4 + 1 / 20 := by positivity
  have h1 := (R.withSteps hs).place_lt_and_lt hr hi hx
  filter_upwards [hK.eventually_passageTime_eq hr.le huv hf hxp
      fun w _ _ => notMem_core hr hK hi hx w,
    hβ.eventually_eq i (image_mono (closedBall_subset_closedBall (by norm_num)) hi) hx]
    with y hy hy' l
  refine (hy l).trans ?_
  rw [hy', add_assoc, ← sum_cutLength_changes v.2 huv.le (x := (i, 0))
    (mem_changes.2 ⟨hu.le, by rw [hv]; exact one_pos⟩)]
  refine congrArg _ (Finset.sum_congr (Finset.filter_congr fun w hw => ?_) fun _ _ => rfl)
  rw [Fin.pos_iff_ne_zero]
  exact ⟨fun h hw0 => ((h1 w).1 hw0).not_gt ((neg_neg_of_pos hr4).trans h), fun h =>
    hr4.trans ((h1 w).2 h)⟩

/-- At a change the time is that of the change, and the metric is the given one. -/
private theorem exists_isIdentification_change {x : p.part} {i : Fin N}
    (hi : (x.1 : ℝ × S3).2 ∈ X.ball i '' closedBall 0 1)
    (hx : (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1))
    (hv : (v.1 i : ℕ) = 1) (hu : (u.1 i : ℕ) = 0) :
    (∀ᶠ y : ℝ × S3 in 𝓝 x.1, passageTime β g f ((R.withSteps hs).place r) r v u l y =
      y.1 - eventTime i (0 : Fin 5) + l.1 (i, 0) + softMax (changes v.1 u.1) (-l.1)) ∧
    ∃ e : OpenPartialHomeomorph (ConeManifold (R.equations.surface X.isSaddleCube 5)) p.part,
      x ∈ e.target ∧ (∀ y ∈ e.source, (e y).1 = y) ∧
        R.bundle.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e := by
  have h2 := hK.exists_isIdentification_of_notMem hr.le huv hf hQ (x := x)
    fun w _ _ => notMem_core hr hK hi hx w
  have h3 := hβ.eventually_eq i (image_mono (closedBall_subset_closedBall (by norm_num)) hi) hx
  refine ⟨(eventually_passageTime_eq hβ hr hf hK huv x.2 hi hx hv hu).mono fun y hy => hy l, ?_⟩
  · have h4 : Continuous ((R.withSteps hs).graph 1) :=
      ((R.withSteps hs).graph 1).contMDiff.continuous
    have h5 : (R.withSteps hs).graph 1 (x.1 : ℝ × S3).2 < (x.1 : ℝ × S3).1 + 3 := by
      rw [((R.withSteps hs).eventually_graph_eq_innerLevel 1 i).self_of_nhdsSet _ hi]
      linarith [innerLevel_add_nine_le (v := 1) (i := i) (j := (0 : Fin 5)) le_rfl, hx.1]
    have h6 : ∀ᶠ p : ℝ × S3 in 𝓝 x.1, G.toFun p = 1 := by
      filter_upwards [h3.eventually_nhds, (isOpen_lt (h4.comp continuous_snd)
        (continuous_fst.add continuous_const)).mem_nhds h5] with p hp hp'
      have h1 : (fun t => β (t, p.2)) =ᶠ[𝓝 p.1] fun t => t - eventTime i (0 : Fin 5) :=
        (show ContinuousAt (fun t => (t, p.2)) p.1 by fun_prop).eventually hp
      rw [hG p (le_of_lt hp'), h1.deriv_eq, deriv_sub_const, deriv_id'', inv_one, sub_self,
        zero_smul, add_zero]
    have h7 := _root_.mem_nhds_iff.1 h6
    obtain ⟨O, hO, hOo, hxO⟩ := h7
    obtain ⟨e, hxe, he, hei⟩ := h2
    refine ⟨_, ?_, ?_, ((R.bundle.isIdentification_stretch hOo hO).trans
      ((R.bundle.stretch G).isIdentification_remodel c₀)).trans hei⟩
    · exact ⟨hxe, trivial, (he _ (e.map_target hxe)).symm.trans
        (congrArg Subtype.val (e.right_inv hxe)) ▸ hxO⟩
    · exact fun y hy => he _ hy.2

omit hβ hG hf huv hQ in
/-- The times of the points between two links. -/
private theorem lt_of_mem_part (x : p.part) :
    (R.withSteps hs).graph v.1 (x.1 : ℝ × S3).2 < (x.1 : ℝ × S3).1 + 1 ∧
      (x.1 : ℝ × S3).1 < (R.withSteps hs).graph u.1 (x.1 : ℝ × S3).2 + 1 := by
  obtain ⟨h1, h2⟩ := (hK.mem_part_iff p).1 x.2
  have h1 : -(4 * (r + 4) * ((x.1 : ℝ × S3).1 - (R.withSteps hs).graph v.1 (x.1 : ℝ × S3).2)) <
    r + 3 := h1
  have h2 : 4 * (r + 4) * ((x.1 : ℝ × S3).1 - (R.withSteps hs).graph u.1 (x.1 : ℝ × S3).2) <
    r + 3 := h2
  constructor <;> nlinarith

omit hβ hG hf hQ in
/-- The points between two links lie in the changes between them or where nothing changes. -/
theorem exists_mem_changes_or_mem_stillRegion (x : p.part) :
    (∃ i, (x.1 : ℝ × S3).2 ∈ X.ball i '' closedBall 0 1 ∧
      (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ∧
        (i, 0) ∈ changes v.1 u.1) ∨
      (x.1 : ℝ × S3) ∈ stillRegion X.ball v.1 ∨ (x.1 : ℝ × S3) ∈ stillRegion X.ball u.1 := by
  have h1 := lt_of_mem_part hr hK x
  refine ((R.withSteps hs).exists_change_or_mem_stillRegion v.2 huv.le h1.1 h1.2).imp_left ?_
  exact fun ⟨i, hi, hx, hv, hu⟩ => ⟨i, hi, hx, mem_changes.2 ⟨hu.le, by simp [hv]⟩⟩

section ends

variable (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
omit hβ hG hr hf hK huv hQ
include hKm

/-- The points of the first end, -/
private theorem map_inl_snd {z : ℝ × (R.slice (pictures v.1)).Space} (hz : z.1 < 0) :
    (((p.ends.endAt (.inl ())).map z).1 : ℝ × S3).2 = R.homeo _ z.2 :=
  congrArg Prod.snd ((p.isPiece.coe_map (.inl ()) z (show 0 < -1 * z.1 by linarith)).trans
    (hKm v _))

/-- and of the last one. -/
private theorem map_inr_snd {z : ℝ × (R.slice (pictures u.1)).Space} (hz : 0 < z.1) :
    (((p.ends.endAt (.inr ())).map z).1 : ℝ × S3).2 = R.homeo _ z.2 :=
  congrArg Prod.snd ((p.isPiece.coe_map (.inr ()) z (show 0 < 1 * z.1 by linarith)).trans
    (hKm u _))

private theorem symm_inl_snd {y : p.part} (hy : y ∈ (p.ends.endAt (.inl ())).map.target) :
    ((p.ends.endAt (.inl ())).map.symm y).2 = (R.homeo _).symm (y.1 : ℝ × S3).2 := by
  have h1 : 0 < -1 * ((p.ends.endAt (.inl ())).map.symm y).1 :=
    ((p.ends.endAt (.inl ())).mem_source_map _).1 ((p.ends.endAt (.inl ())).map.map_target hy)
  refine ((R.homeo _).symm_apply_eq.2 ((congrArg (fun z : p.part => (z.1 : ℝ × S3).2)
    ((p.ends.endAt (.inl ())).map.right_inv hy)).symm.trans (map_inl_snd hKm ?_))).symm
  linarith

private theorem symm_inr_snd {y : p.part} (hy : y ∈ (p.ends.endAt (.inr ())).map.target) :
    ((p.ends.endAt (.inr ())).map.symm y).2 = (R.homeo _).symm (y.1 : ℝ × S3).2 := by
  have h1 : 0 < 1 * ((p.ends.endAt (.inr ())).map.symm y).1 :=
    ((p.ends.endAt (.inr ())).mem_source_map _).1 ((p.ends.endAt (.inr ())).map.map_target hy)
  refine ((R.homeo _).symm_apply_eq.2 ((congrArg (fun z : p.part => (z.1 : ℝ × S3).2)
    ((p.ends.endAt (.inr ())).map.right_inv hy)).symm.trans (map_inr_snd hKm ?_))).symm
  linarith

end ends

section still

variable (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  {x : p.part}
include hKm

/-- Where nothing changes the part between two links is a cylinder for this time: off the ends over
each link which shows the pictures, -/
private theorem exists_isIdentification_of_mem {w : lastLinks N 5}
    (hw : (x.1 : ℝ × S3) ∈ stillRegion X.ball w.1)
    (hv : (R.withSteps hs).place r v.1 x.1 ≤ -(r + 1) → v = w)
    (hu : r + 1 ≤ (R.withSteps hs).place r u.1 x.1 → u = w) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w.1)).Space) p.part, x ∈ e.target ∧
      (∀ y ∈ e.target, e.symm y = (passageTime β g f ((R.withSteps hs).place r) r v u l
        (y.1 : ℝ × S3), (R.homeo _).symm (y.1 : ℝ × S3).2)) ∧
        (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle.IsIdentification
          (p.bundle.stretch Q).toMetricBundle e := by
  have h1 := le_or_gt ((R.withSteps hs).place r v.1 x.1) (-(r + 1))
  rcases h1 with h1 | h1
  · have hv := hv h1
    subst hv
    have h2 := hK.exists_isIdentification_inl hr.le huv hf hQ
    obtain ⟨e, he, hes, hei⟩ := h2
    refine ⟨e, he.symm ▸ (p.isPiece.mem_target_iff (.inl ()) hr.le).2 ?_, fun y hy =>
      (hes y hy).trans (Prod.ext rfl (symm_inl_snd hKm (he ▸ hy))), hei⟩
    show -(r + 3) < -1 * (K v).place x.1
    rw [hK.place_eq]
    linarith
  have h2 := le_or_gt (r + 1) ((R.withSteps hs).place r u.1 x.1)
  rcases h2 with h2 | h2
  · have hu := hu h2
    subst hu
    have h2 := hK.exists_isIdentification_inr hr.le huv hf hQ
    obtain ⟨e, he, hes, hei⟩ := h2
    refine ⟨e, he.symm ▸ (p.isPiece.mem_target_iff (.inr ()) hr.le).2 ?_, fun y hy =>
      (hes y hy).trans (Prod.ext rfl (symm_inr_snd hKm (he ▸ hy))), hei⟩
    show -(r + 3) < 1 * (K u).place x.1
    rw [hK.place_eq]
    linarith
  have h3 := (R.withSteps hs).graph_one_le v.2 (x.1 : ℝ × S3).2
  have hc := exists_cylinder hβ hG c₀ hw (by linarith [(lt_of_mem_part hr hK x).1])
  obtain ⟨c, hxc, hc, hβc, hci⟩ := hc
  have h4 := hK.exists_isIdentification hr.le huv hf hQ hci hβc hxc h1 h2
  refine h4.imp fun e he => ⟨he.1, fun y hy => ?_, he.2.2⟩
  have h5 := he.2.1 y hy
  exact h5.2.trans (Prod.ext rfl (Prod.ext_iff.1 (hc _ h5.1)).2)

/-- and on the ends over their links. -/
private theorem exists_isIdentification_still (hx : (x.1 : ℝ × S3) ∈ stillRegion X.ball v.1 ∨
      (x.1 : ℝ × S3) ∈ stillRegion X.ball u.1) :
    ∃ w : lastLinks N 5, u ≤ w ∧ w ≤ v ∧ (x.1 : ℝ × S3) ∈ stillRegion X.ball w.1 ∧
      ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w.1)).Space) p.part, x ∈ e.target ∧
        (∀ y ∈ e.target, e.symm y = (passageTime β g f ((R.withSteps hs).place r) r v u l
          (y.1 : ℝ × S3), (R.homeo _).symm (y.1 : ℝ × S3).2)) ∧
          (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle.IsIdentification
            (p.bundle.stretch Q).toMetricBundle e := by
  have h1 := lt_of_mem_part hr hK x
  have h2 := (R.withSteps hs).graph_add_two_le _ _ huv (x.1 : ℝ × S3).2
  have hv := le_or_gt ((R.withSteps hs).place r v.1 x.1) (-(r + 1))
  have hu := le_or_gt (r + 1) ((R.withSteps hs).place r u.1 x.1)
  rcases hv with hv | hv
  · have h3 : 4 * (r + 4) * ((x.1 : ℝ × S3).1 - (R.withSteps hs).graph v.1 (x.1 : ℝ × S3).2) ≤
      -(r + 1) := hv
    have h4 : (x.1 : ℝ × S3) ∈ stillRegion X.ball v.1 := (R.withSteps hs).mem_stillRegion v.1 _
      (abs_le.2 ⟨by linarith [h1.1], by nlinarith⟩)
    refine ⟨v, huv.le, le_rfl, h4, exists_isIdentification_of_mem hβ hG hr hf hK huv hQ hKm h4
      (fun _ => rfl) fun h5 => absurd h5 (not_le.2 ?_)⟩
    show 4 * (r + 4) * ((x.1 : ℝ × S3).1 - (R.withSteps hs).graph u.1 (x.1 : ℝ × S3).2) < r + 1
    nlinarith
  rcases hu with hu | hu
  · have h3 : r + 1 ≤
      4 * (r + 4) * ((x.1 : ℝ × S3).1 - (R.withSteps hs).graph u.1 (x.1 : ℝ × S3).2) := hu
    have h4 : (x.1 : ℝ × S3) ∈ stillRegion X.ball u.1 := (R.withSteps hs).mem_stillRegion u.1 _
      (abs_le.2 ⟨by nlinarith, by linarith [h1.2]⟩)
    exact ⟨u, le_rfl, huv.le, h4, exists_isIdentification_of_mem hβ hG hr hf hK huv hQ hKm h4
      (fun h5 => absurd h5 hv.not_ge) fun _ => rfl⟩
  have h3 {w : lastLinks N 5} (hw : (x.1 : ℝ × S3) ∈ stillRegion X.ball w.1) :=
    exists_isIdentification_of_mem hβ hG hr hf hK huv hQ hKm hw
      (fun h5 => absurd h5 hv.not_ge) fun h5 => absurd h5 hu.not_ge
  exact hx.elim (fun hx => ⟨v, huv.le, le_rfl, hx, h3 hx⟩) fun hx => ⟨u, le_rfl, huv.le, hx, h3 hx⟩

end still

/-- The time grows along the lines, off the ends. -/
private theorem deriv_passageTime_pos {x : ℝ × S3} (hx : x ∈ p.part)
    (hv : -(r + 1) < (R.withSteps hs).place r v.1 x)
    (hu : (R.withSteps hs).place r u.1 x < r + 1) :
    0 < deriv (fun t => passageTime β g f ((R.withSteps hs).place r) r v u l (t, x.2)) x.1 := by
  have h1 := lt_of_mem_part hr hK ⟨x, hx⟩
  have h2 := (R.withSteps hs).exists_change_or_mem_stillRegion v.2 huv.le h1.1 h1.2
  have hline : Filter.Tendsto (fun t : ℝ => (t, x.2)) (𝓝 x.1) (𝓝 x) :=
    Continuous.tendsto (by fun_prop) x.1
  rcases h2 with h2 | h2
  · obtain ⟨i, hi, hx', hvi, hui⟩ := h2
    have h3 := (exists_isIdentification_change hβ hG hr hf hK huv hQ (x := ⟨x, hx⟩) hi hx' hvi
      hui).1
    have h4 := hline.eventually h3
    rw [Filter.EventuallyEq.deriv_eq h4, deriv_add_const, deriv_add_const, deriv_sub_const,
      deriv_id'']
    exact one_pos
  · have hw : ∃ w : lastLinks N 5, x ∈ stillRegion X.ball w.1 :=
      h2.elim (fun h => ⟨v, h⟩) fun h => ⟨u, h⟩
    obtain ⟨w, hw⟩ := hw
    have hc := exists_cylinder hβ hG c₀ hw
      (by linarith [(R.withSteps hs).graph_one_le v.2 x.2])
    obtain ⟨c, hxc, hc, hβc, hci⟩ := hc
    have hcx := hc x hxc
    have h3 := hK.deriv_passageTime_pos hr.le huv hf hQ hci hβc (c.map_target hxc)
      (by rwa [c.right_inv hxc]) (by rwa [c.right_inv hxc])
    rw [hcx] at h3
    have h4 := differentiableAt_of_deriv_ne_zero h3.ne'
    have h5 := differentiableAt_of_deriv_ne_zero (hβ.deriv_pos x).ne'
    refine (mul_pos h3 (hβ.deriv_pos x)).trans_eq ((Filter.EventuallyEq.deriv_eq ?_).trans
      (deriv_comp x.1 h4 h5)).symm
    filter_upwards [hline.eventually (c.open_target.mem_nhds hxc)] with t ht
    exact congrArg (passageTime (M := Whole c₀ R) β g f ((R.withSteps hs).place r) r v u l)
      ((c.right_inv ht).symm.trans (congrArg c (hc _ ht)))

omit hβ hG hf huv hQ in
/-- The points of the part on a line. -/
private theorem mem_part_iff_mem_Ioo {t : ℝ} {y : S3} :
    (t, y) ∈ p.part ↔ t ∈ Ioo ((R.withSteps hs).graph v.1 y - (r + 3) / (4 * (r + 4)))
      ((R.withSteps hs).graph u.1 y + (r + 3) / (4 * (r + 4))) := by
  have hr4 : 0 < 4 * (r + 4) := by positivity
  refine (hK.mem_part_iff p).trans ?_
  show -(4 * (r + 4) * (t - (R.withSteps hs).graph v.1 y)) < r + 3 ∧
    4 * (r + 4) * (t - (R.withSteps hs).graph u.1 y) < r + 3 ↔ _
  refine and_congr ?_ ?_
  · rw [sub_lt_comm, lt_div_iff₀ hr4]
    constructor <;> intro <;> linarith
  · refine Iff.trans ?_ sub_lt_iff_lt_add'
    rw [lt_div_iff₀ hr4]
    constructor <;> intro <;> linarith

omit hβ hG huv hQ in
variable (l) in
/-- The time is continuous along the lines. -/
private theorem continuousOn_passageTime (y : S3) :
    ContinuousOn (fun t => passageTime β g f ((R.withSteps hs).place r) r v u l (t, y))
      {t | (t, y) ∈ p.part} := by
  have h1 : ContinuousOn (passageTime (M := Whole c₀ R) β g f ((R.withSteps hs).place r) r v u l)
      p.part := continuousOn_iff_continuous_domRestrict.2
        (hK.isSmoothFunction_passageTime l p hr.le hf).continuous
  exact h1.comp (f := fun t : ℝ => (t, y)) (by fun_prop) fun t ht => ht

/-- **The time grows** along the lines. -/
theorem strictMonoOn_passageTime (y : S3) :
    StrictMonoOn (fun t => passageTime β g f ((R.withSteps hs).place r) r v u l (t, y))
      {t | (t, y) ∈ p.part} := by
  have hvu := (R.withSteps hs).graph_add_two_le _ _ huv y
  have hr4 : 0 < 4 * (r + 4) := by positivity
  have hr3 : 0 < (r + 3) / (4 * (r + 4)) := by positivity
  have hp {t : ℝ} := mem_part_iff_mem_Ioo hr hK (p := p) (t := t) (y := y)
  have h1 : StrictMonoOn (fun t => passageTime β g f ((R.withSteps hs).place r) r v u l (t, y))
      ({t | (t, y) ∈ p.part} ∩ Iic ((R.withSteps hs).graph v.1 y)) := fun t ht t' ht' htt =>
    hK.passageTime_lt_left hr.le hf huv
      (neg_lt.1 ((hK.mem_part_iff p).1 ht.1).1)
      (show 4 * (r + 4) * (t - (R.withSteps hs).graph v.1 y) <
        4 * (r + 4) * (t' - (R.withSteps hs).graph v.1 y) by gcongr)
      (show 4 * (r + 4) * (t' - (R.withSteps hs).graph v.1 y) < r + 3 by
        nlinarith [show t' ≤ (R.withSteps hs).graph v.1 y from ht'.2])
  have h2 : StrictMonoOn (fun t => passageTime β g f ((R.withSteps hs).place r) r v u l (t, y))
      ({t | (t, y) ∈ p.part} ∩ Ici ((R.withSteps hs).graph u.1 y)) := fun t ht t' ht' htt =>
    hK.passageTime_lt_right hr.le hf huv
      (show -(r + 3) < 4 * (r + 4) * (t - (R.withSteps hs).graph u.1 y) by
        nlinarith [show (R.withSteps hs).graph u.1 y ≤ t from ht.2])
      (show 4 * (r + 4) * (t - (R.withSteps hs).graph u.1 y) <
        4 * (r + 4) * (t' - (R.withSteps hs).graph u.1 y) by gcongr)
      ((hK.mem_part_iff p).1 ht'.1).2
  have hv : (R.withSteps hs).graph v.1 y ∈ {t | (t, y) ∈ p.part} :=
    hp.2 ⟨by linarith, by linarith⟩
  have hu : (R.withSteps hs).graph u.1 y ∈ {t | (t, y) ∈ p.part} :=
    hp.2 ⟨by linarith, by linarith⟩
  have hpI : Icc ((R.withSteps hs).graph v.1 y) ((R.withSteps hs).graph u.1 y) ⊆
      {t | (t, y) ∈ p.part} := fun t ht => hp.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := strictMonoOn_of_deriv_pos (convex_Icc ((R.withSteps hs).graph v.1 y)
    ((R.withSteps hs).graph u.1 y)) ((continuousOn_passageTime hr hf hK l y).mono hpI)
    fun t ht => by
      have ht := interior_subset ht
      exact deriv_passageTime_pos hβ hG hr hf hK huv hQ (x := (t, y)) (hpI ht)
        (show -(r + 1) < 4 * (r + 4) * (t - (R.withSteps hs).graph v.1 y) by nlinarith [ht.1])
        (show 4 * (r + 4) * (t - (R.withSteps hs).graph u.1 y) < r + 1 by nlinarith [ht.2])
  refine ((h1.union h3 ⟨⟨hv, self_mem_Iic⟩, fun t ht => ht.2⟩ (isLeast_Icc (by linarith))).union h2
    ⟨.inr (right_mem_Icc.2 (by linarith)), ?_⟩ ⟨⟨hu, self_mem_Ici⟩, fun t ht => ht.2⟩).mono
      fun t ht => ?_
  · rintro t (ht | ht)
    · exact ht.2.trans (by linarith)
    · exact ht.2
  · rcases le_or_gt t ((R.withSteps hs).graph v.1 y) with h4 | h4
    · exact .inl (.inl ⟨ht, h4⟩)
    rcases le_or_gt t ((R.withSteps hs).graph u.1 y) with h5 | h5
    · exact .inl (.inr ⟨h4.le, h5⟩)
    · exact .inr ⟨ht, h5.le⟩

/-- **Over each ball** the time grows with the old one. -/
theorem passageTime_le_of_mem_ball {i : Fin N} {x y : ℝ × S3} (hxp : x ∈ p.part) (hyp : y ∈ p.part)
    (hx : x.2 ∈ X.ball i '' closedBall 0 1) (hy : y.2 ∈ X.ball i '' closedBall 0 1)
    (hxy : x.1 ≤ y.1) : passageTime β g f ((R.withSteps hs).place r) r v u l x ≤
      passageTime β g f ((R.withSteps hs).place r) r v u l y := by
  have h1 (w : Fin N → Fin 6) : (R.withSteps hs).graph w x.2 = (R.withSteps hs).graph w y.2 :=
    ((((R.withSteps hs).eventually_graph_eq_innerLevel w i).self_of_nhdsSet _ hx).trans
      (((R.withSteps hs).eventually_graph_eq_innerLevel w i).self_of_nhdsSet _ hy).symm)
  have h2 : (x.1, y.2) ∈ p.part := by
    rw [mem_part_iff_mem_Ioo hr hK, ← h1, ← h1, ← mem_part_iff_mem_Ioo hr hK]
    exact hxp
  have h3 := hβ.eq_of_mem_ball hx hy (t := x.1) (by
    have h3 := (lt_of_mem_part hr hK ⟨x, hxp⟩).1
    have h4 := (R.withSteps hs).graph_one_le v.2 x.2
    rw [((R.withSteps hs).eventually_graph_eq_innerLevel 1 i).self_of_nhdsSet _ hx] at h4
    linarith)
  refine (passageTime_congr (M := ℝ × S3) huv.le l (y := (x.1, y.2)) h3 fun w _ _ => ?_).trans_le
    ((strictMonoOn_passageTime hβ hG hr hf hK huv hQ y.2).monotoneOn h2 hyp hxy)
  exact congrArg (fun a => 4 * (r + 4) * (x.1 - a)) (h1 w)

/-- **The pictures at a time**: after the changes before the link `w` and before those after it the
balls show the pictures of `w`. -/
theorem mem_stillRegion_of_lt {w : Fin N → Fin 6} (huw : u.1 ≤ w) (hwv : w ≤ v.1) {x : p.part}
    (hb : ∀ i ∈ changes v.1 w, l.1 i + 1 < passageTime β g f ((R.withSteps hs).place r) r v u l
      (x.1 : ℝ × S3) - softMax (changes v.1 u.1) (-l.1))
    (ha : ∀ i ∈ changes w u.1, passageTime β g f ((R.withSteps hs).place r) r v u l
      (x.1 : ℝ × S3) - softMax (changes v.1 u.1) (-l.1) < l.1 i) :
    (x.1 : ℝ × S3) ∈ stillRegion X.ball w := by
  have h1 := lt_of_mem_part hr hK x
  have h2 := (R.withSteps hs).exists_change_or_mem_stillRegion v.2 huv.le h1.1 h1.2
  intro i hi
  have hvi : (v.1 i : ℕ) ≤ 1 := v.2 i
  have hwi : (w i : ℕ) ≤ v.1 i := hwv i
  have hui : (u.1 i : ℕ) ≤ w i := huw i
  -- the time during the change in this ball
  have h3 (hv : (v.1 i : ℕ) = 1) (hu : (u.1 i : ℕ) = 0) {a : ℝ}
      (ha : a ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
      (a, (x.1 : ℝ × S3).2) ∈ p.part ∧
        passageTime β g f ((R.withSteps hs).place r) r v u l (a, (x.1 : ℝ × S3).2) -
          softMax (changes v.1 u.1) (-l.1) = a - eventTime i (0 : Fin 5) + l.1 (i, 0) := by
    have h3 := (R.withSteps hs).place_lt_and_lt hr (x := (a, (x.1 : ℝ × S3).2)) hi ha
    have h4 : (a, (x.1 : ℝ × S3).2) ∈ p.part := (hK.mem_part_iff p).2
      ⟨by linarith [(h3 v.1).2 fun h => by simp [h] at hv],
        by linarith [(h3 u.1).1 (Fin.ext hu)]⟩
    have h5 := (exists_isIdentification_change hβ hG hr hf hK huv hQ (x := ⟨_, h4⟩) hi ha hv
      hu).1.self_of_nhds
    exact ⟨h4, sub_eq_iff_eq_add.2 h5⟩
  have h4 (hv : (v.1 i : ℕ) = 1) (hw : (w i : ℕ) = 0) :=
    hb (i, 0) (mem_changes.2 ⟨hw.le, by simp [hv]⟩)
  have h5 (hw : (w i : ℕ) = 1) (hu : (u.1 i : ℕ) = 0) :=
    ha (i, 0) (mem_changes.2 ⟨hu.le, by simp [hw]⟩)
  have h6 {y y' : ℝ × S3} :=
    passageTime_le_of_mem_ball hβ hG hr hf hK huv hQ (i := i) (x := y) (y := y')
  rcases h2 with ⟨k, hk, hx, hv, hu⟩ | h2 | h2
  · obtain rfl : k = i := by_contra fun hki => disjoint_left.1 (X.disjoint hki)
      (image_mono (closedBall_subset_closedBall one_le_two) hk)
        (image_mono (closedBall_subset_closedBall one_le_two) hi)
    have h7 : passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) -
      softMax (changes v.1 u.1) (-l.1) = _ := (h3 hv hu hx).2
    rcases (show (w k : ℕ) = 0 ∨ (w k : ℕ) = 1 by omega) with hw | hw
    · linarith [h4 hv hw, hx.2]
    · linarith [h5 hw hu, hx.1]
  · by_cases hw : w i = v.1 i
    · rw [hw]
      exact h2 i hi
    have hw : (w i : ℕ) ≠ v.1 i := Fin.val_ne_iff.2 hw
    obtain ⟨h7, h8⟩ := h3 (by omega) (by omega) (left_mem_Icc.2 (by linarith))
    have h9 := (h2 i hi 0).2 (Fin.le_def.2 (by simp; omega))
    linarith [h6 x.2 h7 hi hi h9.le, h4 (by omega) (by omega)]
  · by_cases hw : w i = u.1 i
    · rw [hw]
      exact h2 i hi
    have hw : (w i : ℕ) ≠ u.1 i := Fin.val_ne_iff.2 hw
    obtain ⟨h7, h8⟩ := h3 (by omega) (by omega) (right_mem_Icc.2 (by linarith))
    have h9 := (h2 i hi 0).1 (Fin.le_def.2 (by simp; omega))
    linarith [h6 h7 x.2 hi hi h9.le, h5 (by omega) (by omega)]


omit hβ hG hQ in
/-- The time on the first end, -/
private theorem passageTime_lt_of_place_le {x : p.part}
    (hx : (R.withSteps hs).place r v.1 x.1 ≤ -(r + 1)) :
    passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) < -(9 / 8) := by
  have h1 : x ∈ (p.ends.endAt (.inl ())).map.target := by
    refine (p.isPiece.mem_target_iff (.inl ()) hr.le).2 ?_
    show -(r + 3) < -1 * (K v).place x.1
    rw [hK.place_eq]
    linarith
  have h2 : 0 < -1 * ((p.ends.endAt (.inl ())).map.symm x).1 :=
    ((p.ends.endAt (.inl ())).mem_source_map _).1 ((p.ends.endAt (.inl ())).map.map_target h1)
  have h3 := hK.passageTime_inl p hr.le hf huv (l := l) (z := (p.ends.endAt (.inl ())).map.symm x)
    (by linarith)
  rw [(p.ends.endAt (.inl ())).map.right_inv h1] at h3
  exact h3.trans_lt (by linarith)

omit hβ hG hQ in
/-- and on the last one. -/
private theorem lt_passageTime_of_le_place {x : p.part}
    (hx : r + 1 ≤ (R.withSteps hs).place r u.1 x.1) :
    17 / 8 + (softMax (changes v.1 u.1) l.1 + softMax (changes v.1 u.1) (-l.1)) <
      passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) := by
  have h1 : x ∈ (p.ends.endAt (.inr ())).map.target := by
    refine (p.isPiece.mem_target_iff (.inr ()) hr.le).2 ?_
    show -(r + 3) < 1 * (K u).place x.1
    rw [hK.place_eq]
    linarith
  have h2 : 0 < 1 * ((p.ends.endAt (.inr ())).map.symm x).1 :=
    ((p.ends.endAt (.inr ())).mem_source_map _).1 ((p.ends.endAt (.inr ())).map.map_target h1)
  have h3 := hK.passageTime_inr p hr.le hf huv (l := l) (z := (p.ends.endAt (.inr ())).map.symm x)
    (by linarith)
  rw [(p.ends.endAt (.inr ())).map.right_inv h1, sum_cutLength_Ioo v.2 huv] at h3
  exact lt_of_lt_of_eq (by linarith) h3.symm

variable (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
  ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
include hKm

omit hβ hG hQ in
variable (l) in
/-- Along a line the time takes all values. -/
private theorem exists_passageTime_eq (y : S3) (a : ℝ) : ∃ t, (t, y) ∈ p.part ∧
    passageTime β g f ((R.withSteps hs).place r) r v u l (t, y) = a := by
  let b := ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1
  have h1 : -(|a| + 1) < 0 := by linarith [abs_nonneg a]
  have h2 : 0 < |a - b| + 1 := by linarith [abs_nonneg (a - b)]
  have h3 := hK.passageTime_inl p hr.le hf huv (l := l) (z := (-(|a| + 1), (R.homeo _).symm y)) h1
  have h4 := hK.passageTime_inr p hr.le hf huv (l := l) (z := (|a - b| + 1, (R.homeo _).symm y)) h2
  have h5 := (map_inl_snd hKm (p := p) (z := (-(|a| + 1), (R.homeo _).symm y)) h1).trans
    ((R.homeo _).apply_symm_apply y)
  have h6 := (map_inr_snd hKm (p := p) (z := (|a - b| + 1, (R.homeo _).symm y)) h2).trans
    ((R.homeo _).apply_symm_apply y)
  have h7 : IsPreconnected {t | (t, y) ∈ p.part} := by
    rw [show {t | (t, y) ∈ p.part} = _ from Set.ext fun t => mem_part_iff_mem_Ioo hr hK]
    exact isPreconnected_Ioo
  have key {x : p.part} (hx : (x.1 : ℝ × S3).2 = y) : (x.1 : ℝ × S3).1 ∈ {t | (t, y) ∈ p.part} ∧
      passageTime β g f ((R.withSteps hs).place r) r v u l ((x.1 : ℝ × S3).1, y) =
        passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) := by
    subst hx
    exact ⟨x.2, rfl⟩
  have h8 := h7.intermediate_value (key h5).1 (key h6).1 (continuousOn_passageTime hr hf hK l y)
  refine @h8 a ⟨?_, ?_⟩
  · refine ((key h5).2.trans h3).trans_le ?_
    linarith [neg_abs_le a]
  · refine le_of_le_of_eq (b := |a - b| + 1 + 17 / 8 + b) ?_ ((key h6).2.trans h4).symm
    linarith [le_abs_self (a - b)]

/-- **The time and the point of the 3-sphere** are coordinates of the part between two links. -/
theorem bijective_passageTime : Function.Bijective fun x : p.part =>
    (passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3), (x.1 : ℝ × S3).2) := by
  constructor
  · rintro ⟨⟨t, y⟩, hx⟩ ⟨⟨t', y'⟩, hx'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    exact Subtype.ext (Prod.ext
      ((strictMonoOn_passageTime hβ hG hr hf hK huv hQ y).injOn hx hx' h1) rfl)
  · rintro ⟨a, y⟩
    have h1 := exists_passageTime_eq (p := p) hr hf hK huv l hKm y a
    obtain ⟨t, ht, h1⟩ := h1
    exact ⟨⟨(t, y), ht⟩, Prod.ext h1 rfl⟩

/-- The local cylinders. -/
private theorem exists_isIdentification_of_lt {w : lastLinks N 5} (huw : u ≤ w) (hwv : w ≤ v)
    {x : p.part} (hb : ∀ i ∈ changes v.1 w.1, l.1 i + 1 < passageTime β g f
      ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) - softMax (changes v.1 u.1) (-l.1))
    (ha : ∀ i ∈ changes w.1 u.1, passageTime β g f ((R.withSteps hs).place r) r v u l
      (x.1 : ℝ × S3) - softMax (changes v.1 u.1) (-l.1) < l.1 i) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w.1)).Space) p.part, x ∈ e.target ∧
      (∀ y ∈ e.target, e.symm y = (passageTime β g f ((R.withSteps hs).place r) r v u l
        (y.1 : ℝ × S3), (R.homeo _).symm (y.1 : ℝ × S3).2)) ∧
        (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle.IsIdentification
          (p.bundle.stretch Q).toMetricBundle e := by
  refine exists_isIdentification_of_mem hβ hG hr hf hK huv hQ hKm
    (mem_stillRegion_of_lt hβ hG hr hf hK huv hQ huw hwv hb ha)
    (fun h2 => by_contra fun h3 => ?_) fun h2 => by_contra fun h3 => ?_
  · obtain ⟨i, hi⟩ := changes_nonempty (hwv.lt_of_ne' h3)
    have h4 := passageTime_lt_of_place_le hr hf hK huv (l := l) h2
    have h5 := le_softMax (mem_changes.2 ⟨(Fin.le_def.1 (huw i.1)).trans (mem_changes.1 hi).1,
      (mem_changes.1 hi).2⟩ : i ∈ changes v.1 u.1) (-l.1)
    rw [Pi.neg_apply] at h5
    linarith [hb i hi]
  · obtain ⟨i, hi⟩ := changes_nonempty (huw.lt_of_ne h3)
    have h4 := lt_passageTime_of_le_place hr hf hK huv (l := l) h2
    have h5 := le_softMax (mem_changes.2 ⟨(mem_changes.1 hi).1,
      (mem_changes.1 hi).2.trans_le (Fin.le_def.1 (hwv i.1))⟩ : i ∈ changes v.1 u.1) l.1
    linarith [ha i hi]

/-- **Between the changes** before a link and those after it the part is the cylinder over this
link. -/
theorem exists_isIdentification_of_isOpen {w : lastLinks N 5} (huw : u ≤ w) (hwv : w ≤ v)
    {O : Set ℝ} (hO : IsOpen O) (hb : ∀ t ∈ O, ∀ i ∈ changes v.1 w.1, l.1 i + 1 < t)
    (ha : ∀ t ∈ O, ∀ i ∈ changes w.1 u.1, t < l.1 i) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w.1)).Space) p.part,
      (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e ∧ e.source = {z | z.1 ∈ O} ∧ ∀ z, z.1 ∈ O →
          passageTime β g f ((R.withSteps hs).place r) r v u l ((e z).1 : ℝ × S3) -
            softMax (changes v.1 u.1) (-l.1) = z.1 ∧ ((e z).1 : ℝ × S3).2 = R.homeo _ z.2 := by
  let θ (x : p.part) : ℝ × (R.slice (pictures w.1)).Space :=
    (passageTime β g f ((R.withSteps hs).place r) r v u l (x.1 : ℝ × S3) -
      softMax (changes v.1 u.1) (-l.1), (R.homeo _).symm (x.1 : ℝ × S3).2)
  have hθ : Continuous θ :=
    ((hK.isSmoothFunction_passageTime l p hr.le hf).continuous.sub continuous_const).prodMk
      ((R.homeo _).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))
  have h1 : Function.Bijective θ :=
    ((Equiv.subRight (softMax (changes v.1 u.1) (-l.1))).prodCongr
      (R.homeo (pictures w.1)).symm.toEquiv).bijective.comp
        (bijective_passageTime hβ hG hr hf hK huv hQ hKm)
  have h3 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have : Nonempty p.part := (h1.2 (0, (R.homeo _).symm ⟨_, h3.some_mem⟩)).nonempty
  have h4 := exists_isIdentification_of_bijective (F := (p.bundle.stretch Q).toMetricBundle)
    (F' := (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle) h1 hθ
    (hO.preimage continuous_fst) fun x hx => by
      have h2 := exists_isIdentification_of_lt hβ hG hr hf hK huv hQ hKm huw hwv (hb _ hx) (ha _ hx)
      obtain ⟨e, hxe, he, hei⟩ := h2
      exact ⟨(InstantonKnot.translate _ (softMax (changes v.1 u.1) (-l.1))).trans e,
        ⟨hxe, trivial⟩, fun y hy => Prod.ext ((congrArg (fun a => a + -_)
          (Prod.ext_iff.1 (he y hy.1)).1).trans (sub_eq_add_neg _ _).symm)
            (Prod.ext_iff.1 (he y hy.1)).2,
        ((R.slice (pictures w.1)).bundle.toMetricBundle.isIdentification_translate _).trans hei⟩
  refine h4.imp fun e he => ⟨he.1, he.2.1, fun z hz => ?_⟩
  have h5 := Prod.ext_iff.1 (he.2.2 z hz)
  exact ⟨h5.1, (R.homeo _).symm_apply_eq.1 h5.2⟩

/-- **The part between two of the last links** consists of the last changes and of cylinders. -/
theorem exists_change_or_exists_cylinder (x : p.part) :
    (∃ i, (x.1 : ℝ × S3).2 ∈ X.ball i '' closedBall 0 1 ∧
      (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ∧
      (∀ᶠ y : ℝ × S3 in 𝓝 x.1, passageTime β g f ((R.withSteps hs).place r) r v u l y =
        y.1 - eventTime i (0 : Fin 5) + l.1 (i, 0) + softMax (changes v.1 u.1) (-l.1)) ∧
      ∃ e : OpenPartialHomeomorph (ConeManifold (R.equations.surface X.isSaddleCube 5)) p.part,
        x ∈ e.target ∧ (∀ y ∈ e.source, (e y).1 = y) ∧
          R.bundle.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e) ∨
    ∃ w : lastLinks N 5, u ≤ w ∧ w ≤ v ∧ (x.1 : ℝ × S3) ∈ stillRegion X.ball w.1 ∧
      ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w.1)).Space) p.part, x ∈ e.target ∧
        (∀ y ∈ e.target, e.symm y = (passageTime β g f ((R.withSteps hs).place r) r v u l
          (y.1 : ℝ × S3), (R.homeo _).symm (y.1 : ℝ × S3).2)) ∧
        (R.slice (pictures w.1)).bundle.cylinder.toMetricBundle.IsIdentification
          (p.bundle.stretch Q).toMetricBundle e := by
  have h1 := lt_of_mem_part hr hK x
  refine ((R.withSteps hs).exists_change_or_mem_stillRegion v.2 huv.le h1.1 h1.2).imp
    (fun h2 => ?_) (exists_isIdentification_still hβ hG hr hf hK huv hQ hKm)
  obtain ⟨i, hi, hx, hvi, hui⟩ := h2
  exact ⟨i, hi, hx, exists_isIdentification_change hβ hG hr hf hK huv hQ hi hx hvi hui⟩

end FurtherProofs.SingularCube
