/-
The part between two slices of the example of three changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPart
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleArcs
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep

/-!
# The part between two slices of the example

Each point of the surface of the three changes can be moved within the surface to an earlier time:
first to the boundary of the ball, at a fixed time, and then along a line.  Off the surface all
points are joined.  So there is a part between two slices.

## Main results

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_mem_of_isClopenOnStratumAt`: between two times
  each component of a stratum reaches the earlier one.
* `FurtherProofs.SkeinTriangle.IsTripleStep.nonempty_passage`: the part between two slices.
-/

open Manifold Metric Module Set

namespace FurtherProofs.SkeinTriangle

open InstantonFloer.CubeExample SingularCube Orbifold

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- At a fixed time the ball shows a stage of a change. -/
private theorem IsTripleStep.exists_mem_zeros_iff (hG : IsTripleStep Q B S τ G j)
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) (t : ℝ) :
    ∃ (i : ZMod 3) (s : ℝ), ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ≤ 1 →
      ((t, B q) ∈ D.zeros ↔ turnEquation i (s, q) = 0) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l) := by
    rcases lt_or_ge t (τ 1) with h | h
    · exact ⟨2, fun l => by fin_cases l <;> simp <;> linarith⟩
    · rcases lt_or_ge t (τ 0) with h' | h'
      · exact ⟨1, fun l => by fin_cases l <;> simp <;> linarith⟩
      · exact ⟨0, fun l => by fin_cases l <;> simp <;> linarith⟩
  refine ⟨(i : ℕ), t - τ i, fun q hq => ?_⟩
  obtain ⟨k, hk⟩ := D.exists_mem_source (t, B q)
  exact ((D.isEquationSystem.eq_zero_iff hk).symm.trans
    (hG.isConformalAt_moving hi (by linarith) hk).eq_zero_iff).trans
      ((Q.isEquation_moving (i : ℕ)).eq_zero_iff _)

/-- Off the open ball the surface does not change. -/
private theorem IsTripleStep.mem_zeros_congr (hG : IsTripleStep Q B S τ G j)
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) {y : CircleSphere} (hy : y ∉ B '' ball 0 1)
    (s t : ℝ) : (s, y) ∈ D.zeros ↔ (t, y) ∈ D.zeros := by
  by_cases hb : y ∈ B '' closedBall 0 1
  · obtain ⟨q, hq, rfl⟩ := hb
    have h1 : 1 ≤ ‖q‖ := not_lt.1 fun h => hy ⟨q, mem_ball_zero_iff.2 h, rfl⟩
    have h2 := mem_closedBall_zero_iff.1 hq
    obtain ⟨i, s', hs⟩ := hG.exists_mem_zeros_iff h₁ h₀ s
    obtain ⟨k, t', ht⟩ := hG.exists_mem_zeros_iff h₁ h₀ t
    have h3 (i : ZMod 3) (s : ℝ) := turnEquation_eq_zero_iff_ray i (x := (s, q))
      (by dsimp only; nlinarith)
    rw [hs q h2, ht q h2, h3, h3]
  · have h1 (t : ℝ) : (t, y) ∈ D.zeros ↔ torusEquation y = 0 := by
      obtain ⟨k, hk⟩ := D.exists_mem_source (t, y)
      exact (D.isEquationSystem.eq_zero_iff hk).symm.trans (hG.isConformalAt hb hk).eq_zero_iff
    rw [h1, h1]

/-- **Between two times** each component of a stratum reaches the earlier one. -/
theorem IsTripleStep.exists_mem_of_isClopenOnStratumAt (hG : IsTripleStep Q B S τ G j)
    (hB : IsTorusBall B) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) {a b ε : ℝ} (hε : 0 < ε)
    {V : Set (ConeManifold D)} (hV : ∀ p : ℝ × CircleSphere, p.1 ∈ Ioo a b →
      IsClopenOnStratumAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) V p)
    {p : ℝ × CircleSphere} (hp : p ∈ V) (hpt : p.1 ∈ Ioo a b) :
    ∃ q : ℝ × CircleSphere, q ∈ V ∧ q.1 ∈ Ioo a b ∧ q.1 < a + ε := by
  have hD : singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) = D.zeros :=
    ConeManifold.singularSet_eq
  -- connected parts of the strata
  have key {p : ℝ × CircleSphere} (hp : p ∈ V) {A : Set (ℝ × CircleSphere)} (hA : IsPreconnected A)
      (hAt : ∀ y ∈ A, y.1 ∈ Ioo a b) (hpA : p ∈ A) (hAD : ∀ y ∈ A, y ∈ D.zeros ↔ p ∈ D.zeros) :
      ∀ y ∈ A, y ∈ V :=
    ConeManifold.isLocallyDouble.subset_of_isPreconnected (X := ConeManifold D) hA
      (fun y hy => hV y (hAt y hy)) hpA hp fun y hy =>
        (Set.ext_iff.1 hD y).trans ((hAD y hy).trans (Set.ext_iff.1 hD p).symm)
  -- points off the open ball move along lines
  have line {t : ℝ} {y : CircleSphere} (hp : (t, y) ∈ V) (ht : t ∈ Ioo a b)
      (hy : y ∉ B '' ball 0 1) : ∃ q : ℝ × CircleSphere, q ∈ V ∧ q.1 ∈ Ioo a b ∧ q.1 < a + ε := by
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min ht.1 (lt_add_of_pos_right a hε))
    have hst : s < t := hs'.trans_le (min_le_left _ _)
    refine ⟨(s, y), key hp (A := (fun s => (s, y)) '' Ioc a t)
      (isPreconnected_Ioc.image _ (by fun_prop)) ?_ ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩ ?_ _
      ⟨s, ⟨hs, hst.le⟩, rfl⟩, ⟨hs, hst.trans ht.2⟩, hs'.trans_le (min_le_right _ _)⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hr.1, hr.2.trans_lt ht.2⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact hG.mem_zeros_congr h₁ h₀ hy r t
  by_cases hpD : p ∈ D.zeros
  · by_cases hb : p.2 ∈ B '' ball 0 1
    · -- points in the open ball move to its boundary at a fixed time
      obtain ⟨t, _⟩ := p
      obtain ⟨q, hq, rfl⟩ := hb
      have hq1 := (mem_ball_zero_iff.1 hq).le
      obtain ⟨i, s, hs⟩ := hG.exists_mem_zeros_iff h₁ h₀ t
      obtain ⟨A, hA1, hA, hqA, hA0, q', hq'A, hq'⟩ :=
        exists_isPreconnected_turnEquation i hq1 ((hs q hq1).1 hpD)
      refine line (key hp (hA.image (fun a => (t, B a)) ?_) ?_ ⟨q, hqA, rfl⟩ ?_ _ ⟨q', hq'A, rfl⟩)
        hpt ?_
      · exact (continuous_const.prodMk hB.isLocalDiffeomorph.contMDiff.continuous).continuousOn
      · rintro _ ⟨a, -, rfl⟩
        exact hpt
      · rintro _ ⟨a, ha, rfl⟩
        exact iff_of_true ((hs a (mem_closedBall_zero_iff.1 (hA1 ha))).2 (hA0 a ha)) hpD
      · rintro ⟨x, hx, hxq⟩
        rw [hB.injective hxq, mem_ball_zero_iff, hq'] at hx
        exact lt_irrefl 1 hx
    · exact line hp hpt hb
  · -- the surface does not separate
    have hfin : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
    have h1 := isSlight_of_forall_isSubmanifoldAt hfin D.isSubmanifoldAt
    have : ConnectedSpace CircleSphere := inferInstanceAs (ConnectedSpace torusSlice.Slice)
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hpt.1 (lt_add_of_pos_right a hε))
    obtain ⟨q, ⟨hq, -⟩, hqD⟩ := h1.dense_compl.inter_open_nonempty
      (Ioo a (min p.1 (a + ε)) ×ˢ univ) (isOpen_Ioo.prod isOpen_univ) ⟨(t, p.2), ⟨ht, ht'⟩, trivial⟩
    have hqb : q.1 ∈ Ioo a b := ⟨hq.1, (hq.2.trans_le (min_le_left _ _)).trans hpt.2⟩
    exact ⟨q, key hp (h1.isPreconnected_diff (isOpen_Ioo.prod isOpen_univ)
      (isPreconnected_Ioo.prod isPreconnected_univ)) (fun y hy => hy.1.1) ⟨⟨hpt, trivial⟩, hpD⟩
        (fun y hy => iff_of_false hy.2 hpD) q ⟨⟨hqb, trivial⟩, hqD⟩, hqb,
          hq.2.trans_le (min_le_right _ _)⟩

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4} {F : QuaternionBundle T}
  {r : ℝ}

/-- **The part between two slices** exists. -/
theorem IsTripleStep.nonempty_passage (hG : IsTripleStep Q B S τ G j) (hB : IsTorusBall B)
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) {N N' : FloerSlice} {K : Wall F N.datum r}
    {K' : Wall F N'.datum r} (hr : 0 < r) {a a' s : ℝ} (hs : 0 < s)
    (hK : ∀ x : ℝ × CircleSphere, K.place x = (x.1 - a) / s)
    (hK' : ∀ x : ℝ × CircleSphere, K'.place x = (x.1 - a') / s) (hKK : K.AreApart K' 1 1) :
    Nonempty (Passage K K') := by
  have hr' : 0 < s * (r + 3) := mul_pos hs (by linarith)
  have h1 (x : ℝ × CircleSphere) : -(r + 3) < K.place x ↔ a - s * (r + 3) < x.1 := by
    rw [hK, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have h2 (x : ℝ × CircleSphere) : K'.place x < r + 3 ↔ x.1 < a' + s * (r + 3) := by
    rw [hK', div_lt_iff₀ hs]
    constructor <;> intro h <;> linarith
  have h3 (x : ℝ × CircleSphere) : K.place x < r + 3 ↔ x.1 < a + s * (r + 3) := by
    rw [hK, div_lt_iff₀ hs]
    constructor <;> intro h <;> linarith
  refine Passage.nonempty hr.le hKK ?_ fun V hV ⟨x, hxV, hx, hx'⟩ => ?_
  · refine Eq.subst (motive := IsCompact (X := ℝ × CircleSphere)) (Set.ext fun p => ?_)
      ((isCompact_Icc (a := a) (b := a')).prod isCompact_univ)
    change p.1 ∈ Icc a a' ∧ True ↔ 0 ≤ K.place p ∧ K'.place p ≤ 0
    rw [hK, hK', and_true, le_div_iff₀ hs, div_le_iff₀ hs, zero_mul]
    exact and_congr sub_nonneg.symm sub_nonpos.symm
  · obtain ⟨q, hqV, hq, hq'⟩ := hG.exists_mem_of_isClopenOnStratumAt hB h₁ h₀
      (ε := 2 * (s * (r + 3))) (by linarith) (V := V) (fun p hp => by
        obtain ⟨e, he⟩ := G.isIdentification_remodel c₀ p trivial
        exact (hV p ((h1 p).2 hp.1) ((h2 p).2 hp.2)).preimage he.toIsLift) hxV
          ⟨(h1 x).1 hx, (h2 x).1 hx'⟩
    exact ⟨q, hqV, (h1 q).2 hq.1, (h2 q).2 hq.2, .inl ((h3 q).2 (by linarith))⟩

end FurtherProofs.SkeinTriangle
