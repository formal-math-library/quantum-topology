/-
The components of the strata of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Singular
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Components of strata

Near each point of an orbifold, the points which all moves keep are an Euclidean space.  So the
components of the singular set and of its complement are open and closed in the strata.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isClopenOnStrata_connectedComponentIn_of_forall`
* `FurtherProofs.Orbifold.MetricFrame.isClopenOnStrata_connectedComponentIn`
-/

open scoped Manifold Topology
open Set Metric

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

omit [I.Boundaryless] in
/-- Near a singular point all points are singular which the moves keep, and near any other point
none. -/
private theorem IsLinearChart.mem_singularSet_iff {k : T.cover.Index}
    {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
    {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : IsLinearChart T k p r R θ s L) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R)
    (hL : ∀ m ∈ s, L m a = a) :
    (proj (p a : Cover I X) ∈ singularSet I X) ↔ ∃ m ∈ s, ∃ b, L m b ≠ b := by
  rw [proj_mem_singularSet]
  constructor
  · intro h1
    by_contra! h2
    refine h1 _ (h.isUniformized.isOpen.mem_nhds ⟨a, ha, rfl⟩) ?_
    rintro _ ⟨b, hb, rfl⟩ v hv hbv
    obtain ⟨m, hm, rfl⟩ := h.isUniformized.surjOn ⟨b, hb, rfl⟩ ⟨hv, hbv.symm⟩
    show _ = move m (p b)
    rw [← h.apply_isometry hm hb, h2 m hm b]
  · rintro ⟨m, hm, b, hb⟩ O hO hi
    -- points near `a` in the direction `b`
    have h1 (c : EuclideanSpace ℝ (Fin n)) :
        ∀ᶠ t : ℝ in 𝓝 0, a + t • c ∈ ball 0 R ∧ (p (a + t • c) : Cover I X) ∈ O := by
      have h2 : Filter.Tendsto (fun t : ℝ => a + t • c) (𝓝 0) (𝓝 a) := by
        have h3 : Continuous fun t : ℝ => a + t • c := by fun_prop
        simpa using h3.tendsto 0
      exact h2 (Filter.inter_mem (isOpen_ball.mem_nhds ha) ((h.contMDiffAt_val ha).continuousAt hO))
    obtain ⟨t, ⟨⟨h2, h3⟩, h4, h5⟩, ht⟩ := (((h1 b).and (h1 (L m b))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have h6 : L m (a + t • b) = a + t • L m b := by rw [map_add, map_smul, hL m hm]
    have h7 : (p (a + t • L m b) : Cover I X) = move m (p (a + t • b)) := by
      rw [← h6, h.apply_isometry hm h2]
    have h8 := hi h5 h3 ((congrArg proj h7).trans
      (proj_move m (h.isUniformized.subset_source hm ⟨_, h2, rfl⟩)))
    have h9 := congrArg r (Subtype.ext h8)
    rw [h.left_inv _ h4, h.left_inv _ h2] at h9
    exact hb (smul_right_injective _ ht (add_left_cancel h9))

/-- **The components of a set** are open and closed in the strata if, in each linear chart, the set
contains all points which the moves keep or none. -/
theorem MetricFrame.isClopenOnStrata_connectedComponentIn_of_forall (T : MetricFrame I X n)
    {P : Set X} (hP : ∀ {k} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r R θ s L},
      IsLinearChart T k p r R θ s L → ∀ a ∈ ball 0 R, (∀ m ∈ s, L m a = a) →
        (proj (p a : Cover I X) ∈ P ↔ proj (p 0 : Cover I X) ∈ P)) (x : X) :
    IsClopenOnStrata I (connectedComponentIn P x) := by
  intro z
  obtain ⟨k, hk⟩ : ∃ k, lift z ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, -⟩ := T.exists_isLinearChart hk Filter.univ_mem one_pos
  have h0 : proj (p 0 : Cover I X) = z := by rw [hp0, proj_lift]
  refine ⟨(fun a => (p a : Cover I X)) '' ball 0 R, s, ⟨0, mem_ball_self hp.pos, hp0⟩,
    hp.isUniformized, fun m hm => ?_, ?_⟩
  · rw [← hp0, ← hp.apply_isometry hm (mem_ball_self hp.pos), map_zero]
  · rintro _ ⟨a, ha, rfl⟩ hm
    have hL (m) (h : m ∈ s) : L m a = a := by
      have h1 := hm m h
      rw [← hp.apply_isometry h ha] at h1
      rw [← hp.left_inv _ (by simpa using ha : L m a ∈ ball 0 R), Subtype.ext h1, hp.left_inv a ha]
    -- the segment from `z` to the point
    set C := (fun t : ℝ => proj (p (t • a) : Cover I X)) '' Icc 0 1
    have hb {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • a ∈ ball 0 R :=
      Gauge.RadialGauge.smul_mem_ball ha ht
    have hC : IsPreconnected C := isPreconnected_Icc.image _ fun t ht =>
      ((continuous_proj.continuousAt.comp (hp.contMDiffAt_val (hb ht)).continuousAt).comp
        (f := fun t : ℝ => t • a) (by fun_prop)).continuousWithinAt
    have hzC : z ∈ C := ⟨0, by simp, by simpa using h0⟩
    have haC : proj (p a : Cover I X) ∈ C := ⟨1, by simp, by simp⟩
    have hCP {y} (hy : y ∈ C) : y ∈ P ↔ proj (p 0 : Cover I X) ∈ P := by
      obtain ⟨t, ht, rfl⟩ := hy
      exact hP hp _ (hb ht) fun m hm => by rw [map_smul, hL m hm]
    have key {y w} (hy : y ∈ C) (hw : w ∈ C) (hyU : y ∈ connectedComponentIn P x) :
        w ∈ connectedComponentIn P x := by
      rw [connectedComponentIn_eq hyU]
      exact hC.subset_connectedComponentIn hy (fun v hv => ((hCP hv).trans (hCP hy).symm).2
        (connectedComponentIn_subset _ _ hyU)) hw
    exact ⟨key haC hzC, key hzC haC⟩

/-- **The components of the singular set** and of its complement are open and closed in the
strata. -/
theorem MetricFrame.isClopenOnStrata_connectedComponentIn (T : MetricFrame I X n) (x : X) :
    IsClopenOnStrata I
      (connectedComponentIn {y | y ∈ singularSet I X ↔ x ∈ singularSet I X} x) :=
  T.isClopenOnStrata_connectedComponentIn_of_forall (fun hp _ ha hL => iff_congr
    ((hp.mem_singularSet_iff ha hL).trans
      (hp.mem_singularSet_iff (mem_ball_self hp.pos) fun _ _ => map_zero _).symm) Iff.rfl) x

end FurtherProofs.Orbifold
