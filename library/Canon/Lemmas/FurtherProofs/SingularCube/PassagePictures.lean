/-
The parts between the links of two vertices near a point.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.PassageTimes

/-!
# The parts between two links near a point

Near each point the part between the walls of two vertices is the orbifold of all changes, after a
translation of the time.  Each ball is there at the time of a change, or shows the picture of a link
in between.

## Main definition

* `FurtherProofs.SingularCube.IsNear`: an orbifold is near a point the orbifold of all changes.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isNear`: the parts between two
  links are.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_pictures`: the pictures in
  the balls at a point.
-/

open Set Manifold Metric SingularInstanton
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section General

variable {N m : ℕ} {Z : SaddleCube N} {R : Z.Realization m} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y]
  {T : MetricFrame I Y 4} {q : Y → ℝ × S3} {t : Y → ℝ} {c : ℝ} {x : Y} {Ψ : ℝ × S3 → ℝ × S3}

/-- The orbifold `Y` with the frame `T` is near `x` the orbifold of all changes, along a map which
agrees with `q` at `x` and which is `r` after `Ψ` and a translation of the time. -/
def IsNear (R : Z.Realization m) (T : MetricFrame I Y 4) (q : Y → ℝ × S3) (Ψ : ℝ × S3 → ℝ × S3)
    (r : Y → ℝ × S3) (x : Y) : Prop :=
  ∃ (k : OpenPartialHomeomorph Y (ConeManifold (R.equations.surface Z.isSaddleCube m))) (c : ℝ),
    x ∈ k.source ∧ k x = q x ∧ T.IsIdentification R.frame k ∧
      ∀ y ∈ k.source, ((Ψ (k y)).1 + c, (Ψ (k y)).2) = r y

variable (hq : Continuous q)
include hq

/-- **At the time of a change** the orbifold is that of all changes, along `q`, and the time is that
of `q` up to a constant. -/
theorem isNear_change
    {e : OpenPartialHomeomorph (ConeManifold (R.equations.surface Z.isSaddleCube m)) Y}
    (he : ∀ y ∈ e.source, q (e y) = y) (hei : R.frame.IsIdentification T e) (hx : x ∈ e.target)
    (ht : ∀ᶠ y in 𝓝 (q x), ∀ z, q z = y → t z = y.1 + c) :
    IsNear R T q Ψ (fun y => (t y + ((Ψ (q y)).1 - (q y).1), (Ψ (q y)).2)) x := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 ht
  have h2 {y : Y} (hy : y ∈ e.target) : e.symm y = q y := by
    rw [← he _ (e.map_target hy), e.right_inv hy]
  refine ⟨_, c, ?_, ?_, hei.symm.restrOpen (hUo.preimage hq), fun y hy => ?_⟩
  · exact ⟨hx, hxU⟩
  · exact h2 hx
  · have h3 : t y = (q y).1 + c := hU hy.2 y rfl
    refine (congrArg (fun z : ℝ × S3 => ((Ψ z).1 + c, (Ψ z).2)) (h2 hy.1)).trans (Prod.ext ?_ rfl)
    show (Ψ (q y)).1 + c = t y + ((Ψ (q y)).1 - (q y).1)
    rw [h3]
    ring

/-- **Where nothing changes** the orbifold is that of all changes, as a cylinder over the link whose
picture it shows. -/
theorem isNear_cylinder {w : Fin N → Fin (m + 1)}
    {e : OpenPartialHomeomorph (ℝ × (R.slice (pictures w)).Space) Y}
    (he : ∀ y ∈ e.target, e.symm y = (t y + c, (R.homeo _).symm (q y).2))
    (hei : (R.slice (pictures w)).frame.cylinder.IsIdentification T e) (hx : x ∈ e.target)
    (hw : q x ∈ stillRegion Z.ball w) {ψ : S3 → S3}
    (hψ : ∀ p ∈ stillRegion Z.ball w, Ψ p = (p.1, ψ p.2)) :
    IsNear R T q Ψ (fun y => (t y + ((Ψ (q y)).1 - (q y).1), (Ψ (q y)).2)) x := by
  have hwo := isOpen_stillRegion Z.isSaddleCube w
  have h1 := (R.isStill w).toIsIdentification
  have h2 := ((R.slice (pictures w)).bundle.toMetricBundle.isIdentification_translate
    ((q x).1 - (t x + c))).toIsIdentification
  have h3 := (hei.symm.trans (h2.trans h1)).restrOpen (hwo.preimage hq)
  have h4 {y : Y} (hy : y ∈ e.target) :
      ((e.symm y).1 + ((q x).1 - (t x + c)), R.homeo _ (e.symm y).2) =
        (t y + ((q x).1 - t x), (q y).2) := by
    rw [he y hy, Homeomorph.apply_symm_apply]
    exact Prod.ext (by ring) rfl
  have h5 := h4 hx
  rw [add_sub_cancel] at h5
  refine ⟨_, t x - (q x).1, ?_, ?_, h3, fun y hy => ?_⟩
  · refine ⟨⟨hx, trivial, trivial, ?_⟩, hw⟩
    exact (congrArg (· ∈ stillRegion Z.ball w) h5).mpr hw
  · exact h5
  · have h6 := h4 hy.1.1
    have h7 : ((e.symm y).1 + ((q x).1 - (t x + c)), R.homeo _ (e.symm y).2) ∈
      stillRegion Z.ball w := hy.1.2.2.2
    rw [h6] at h7
    refine (congrArg (fun z : ℝ × S3 => ((Ψ z).1 + (t x - (q x).1), (Ψ z).2)) h6).trans ?_
    rw [hψ _ h7]
    show _ = (t y + ((Ψ (q y)).1 - (q y).1), (Ψ (q y)).2)
    rw [hψ _ hy.2]
    exact Prod.ext (by ring) rfl

end General

variable {P : Diagram.PD} {o : P.Orientation}

/-- Where nothing changes the diffeomorphism keeps the time. -/
private theorem SaddleCube.Realization.HasMetrics.exists_forall_apply_eq
    {Z : SaddleCube P.numCrossings} {R : Z.Realization 5} {X : ResolutionCubeData P o}
    {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
    (w : lastLinks P.numCrossings 5) :
    ∃ ψ : S3 → S3, ∀ p ∈ stillRegion Z.ball w.1, Ψ p = (p.1, ψ p.2) := by
  obtain ⟨z, hz⟩ : ∃ z : P.Crossing → Fin 2, embed (raise _ z) = w.1 :=
    ⟨fun i => ⟨w.1 i, Nat.lt_succ_iff.2 (w.2 i)⟩, funext fun i => rfl⟩
  exact ⟨χ z, fun p hp => h.apply_of_mem_stillRegion z (hz ▸ hp)⟩

namespace SaddleCube.Realization.HasMetrics

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {l : Times (changes (embed (raise _ v)) (embed (raise _ u)))} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) Q)

include h hβ hG hr hf hK huv hQ in
/-- At each point of the part the balls are at the time of a change, or show the picture of a link
in between. -/
theorem exists_pictures (x : p.part) : (x.1 : ℝ × S3) ∈ lateRegion 5 Z.ball ∧
    ∃ w : P.Crossing → Fin 2, ∀ i, (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1 →
      v i ≠ u i ∧ officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1 - l.1 (i, 0) =
        (Ψ x.1).1 - eventTime i (0 : Fin 5) ∨
      ((w i = 1 → (Ψ x.1).1 ≤ eventTime i (0 : Fin 5)) ∧
        (w i = 0 → eventTime i (0 : Fin 5) + 1 ≤ (Ψ x.1).1)) ∧ (v i = u i → w i = v i) ∧
      (v i ≠ u i →
        (w i = 1 → officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1 ≤ l.1 (i, 0)) ∧
        (w i = 0 →
          l.1 (i, 0) + 1 ≤ officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1)) := by
  have h1 := exists_mem_changes_or_mem_stillRegion hr hK (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) huv x
  rcases h1 with ⟨i, hi, hx, hvu⟩ | h1
  · have h2 := (eventually_officialTime_eq (Ψ := Ψ) hβ hr hf hK huv hi hx).self_of_nhds l
    have h3 : v i ≠ u i := by
      have h3 := ((mem_changes_raise huv.le).1 hvu).2
      simpa [differing] using h3
    have h4 {j} (hj : (x.1 : ℝ × S3).2 ∈ Z.ball j '' closedBall 0 1) : j = i :=
      by_contra fun hji => disjoint_left.1 (Z.disjoint hji)
        (image_mono (closedBall_subset_closedBall one_le_two) hj)
          (image_mono (closedBall_subset_closedBall one_le_two) hi)
    refine ⟨fun j hj k hk => ?_, v, fun j hj => .inl ?_⟩
    · obtain rfl := h4 hj
      have h5 := innerLevel_add_nine_le (v := 1) (i := j) (j := (0 : Fin 5)) le_rfl
      have h6 := eventTime_add_ten_le (v := 1) (i := j) (j := k) (Fin.le_def.2 hk)
      linarith [hx.1]
    · obtain rfl := h4 hj
      exact ⟨h3, by rw [h2]; ring⟩
  · obtain ⟨w, hw, hx⟩ : ∃ w : P.Crossing → Fin 2, (w = v ∨ w = u) ∧
        (x.1 : ℝ × S3) ∈ stillRegion Z.ball (embed (raise _ w)) :=
      h1.elim (fun h1 => ⟨v, .inl rfl, h1⟩) fun h1 => ⟨u, .inr rfl, h1⟩
    have h2 : (Ψ x.1).1 = (x.1 : ℝ × S3).1 := (Prod.ext_iff.1 (h.apply_of_mem_stillRegion w hx)).1
    rw [h2]
    refine ⟨fun j hj k hk => (hx j hj k).1 ?_, w, fun i hi => .inr ?_⟩
    · exact Fin.le_def.2 ((Nat.lt_succ_iff.1 (w j).2).trans hk)
    · have h3 : w i = 1 → (x.1 : ℝ × S3).1 < eventTime i (0 : Fin 5) := fun hw' =>
        (hx i hi 0).2 (Fin.le_def.2 (show 1 ≤ ((w i : Fin 2) : ℕ) by rw [hw']; rfl))
      have h4 : w i = 0 → eventTime i (0 : Fin 5) + 1 < (x.1 : ℝ × S3).1 := fun hw' =>
        (hx i hi 0).1 (Fin.le_def.2 (show ((w i : Fin 2) : ℕ) ≤ 0 by rw [hw']; rfl))
      refine ⟨⟨fun h => (h3 h).le, fun h => (h4 h).le⟩, fun hvu => ?_, fun hvu => ?_⟩
      · obtain rfl | rfl := hw
        exacts [rfl, hvu.symm]
      · have h5 := h.officialTime_lt_and_lt hβ hG hr hf hK huv hQ hi hvu
        exact ⟨fun h => (h5.1 (h3 h)).le, fun h => (h5.2 (h4 h)).le⟩

include h hβ hG hr hf hK hKm huv hQ in
/-- Near each point the part is the orbifold of all changes, after a translation of the time. -/
theorem isNear (x : p.part) :
    IsNear R (p.frame.stretch Q) (fun y => (y.1 : ℝ × S3)) Ψ (fun y =>
      (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l y.1, (Ψ y.1).2)) x := by
  have h1 := exists_change_or_exists_cylinder hβ hG hr hf hK (u := ⟨_, hu⟩) (v := ⟨_, hv⟩) huv hQ
    hKm x
  rcases h1 with ⟨i, -, -, h1, e, hxe, he, hei⟩ | ⟨w, -, -, hw, e, hxe, he, hei⟩
  · refine isNear_change (c := l.1 (i, 0) - eventTime i (0 : Fin 5)) continuous_subtype_val he
      hei.toIsIdentification hxe (h1.mono ?_)
    rintro _ hy z rfl
    rw [hy]
    ring
  · obtain ⟨ψ, hψ⟩ := h.exists_forall_apply_eq w
    refine isNear_cylinder (c := softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1))
      continuous_subtype_val (fun y hy => ?_) hei.toIsIdentification hxe hw hψ
    rw [sub_add_cancel]
    exact he y hy

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
