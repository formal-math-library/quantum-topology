/-
The critical points of the time on the surfaces of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyStructure
import Canon.Lemmas.InstantonFloer.ClosedBalls
import Canon.Lemmas.InstantonFloer.CubeExample.Critical
import Canon.Lemmas.Supplements.InstantonFloer.CrossingSaddle
import Canon.Lemmas.Knot.Stereographic

/-!
# The critical points of the time

Between two vertices of a cube of resolutions the surface is a product in time off the balls of the
crossings where they differ.  In each of these balls it is a saddle, whose one critical point lies
over the centre of the ball, half a unit of time after the piece begins.  When the pieces are moved
in time the critical points move with them.

## Main results

* `FurtherProofs.SingularCube.apply_mem_movedSurface_iff`: the moved surface in a ball.
* `FurtherProofs.SingularCube.isTimeCritical_movedSurface_iff`: the critical points.
* `FurtherProofs.SingularCube.isTimeSaddle_pairSurface`: they are saddles.
* `FurtherProofs.SingularCube.isClosedBall_pieceBall`: the pieces lie over closed balls.
* `FurtherProofs.SingularCube.isFamilyStructure`: the family of metrics of a pair of vertices.
-/

open Set Filter Topology Metric SingularInstanton InstantonFloer.CubeExample
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- A curve that stays in the set for short times and moves in time starts at no critical point. -/
theorem not_isTimeCritical {S : Set (ℝ × ℍ[ℝ])} {γ : ℝ → ℝ × ℍ[ℝ]} {w : ℝ × ℍ[ℝ]}
    (hγ : HasDerivAt γ w 0) (hw : w.1 ≠ 0) (hS : ∀ᶠ s in 𝓝 0, γ s ∈ S) :
    ¬IsTimeCritical S (γ 0) := by
  classical
  rintro ⟨h0, h⟩
  have hd := hγ.congr_of_eventuallyEq (f₁ := fun s => if γ s ∈ S then γ s else γ 0)
    (hS.mono fun s hs => if_pos hs)
  exact hw (h _ w (ite_self _) (fun s => by split_ifs <;> assumption) hd)

/-- A point is not critical when the set contains the vertical line through it. -/
theorem not_isTimeCritical_of_line {S : Set (ℝ × ℍ[ℝ])} {p : ℝ × ℍ[ℝ]}
    (h : ∀ t, (t, p.2) ∈ S) : ¬IsTimeCritical S p := by
  have hγ : HasDerivAt (fun s : ℝ => (p.1 + s, p.2)) (1, 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const _ _)
  simpa using not_isTimeCritical hγ one_ne_zero (.of_forall fun s => h _)

/-- The time of a curve in the saddle is stationary at the centre. -/
theorem deriv_eq_zero_of_turnEquation {a : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)} (j : ZMod 3)
    (ha : DifferentiableAt ℝ a 0) (hq : DifferentiableAt ℝ q 0) (ha0 : a 0 = 1 / 2) (hq0 : q 0 = 0)
    (h : ∀ᶠ s in 𝓝 0, turnEquation j (a s, q s) = 0) : deriv a 0 = 0 := by
  set r : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => √3 • (Knot.saddleTurn j).symm (q s) with hr
  have hr0 : r 0 = 0 := by simp [hr, hq0]
  have hd : DifferentiableAt ℝ r 0 :=
    ((Knot.saddleTurn j).symm.toContinuousLinearEquiv.differentiableAt.comp _ hq).fun_const_smul _
  have hc (k : Fin 3) : HasDerivAt (fun s => r s k ^ 2) 0 0 := by
    have h1 := (differentiableAt_euclidean.1 hd k).hasDerivAt.fun_pow 2
    simpa [hr0] using h1
  have ht : HasDerivAt (fun s => saddleTime (a s)) (2 * deriv a 0) 0 := by
    have h1 := hasDerivAt_saddleTime_half
    rw [← ha0] at h1
    exact h1.comp 0 ha.hasDerivAt
  have hb : HasDerivAt (fun s => bend (2 - radSq (r s))) _ 0 :=
    ((contDiff_bend.differentiable (by simp) _).comp _ (((hc 0).add (hc 2)).const_sub
      2).differentiableAt).hasDerivAt
  have hl := ((hc 2).sub (hc 0)).sub (ht.mul hb)
  have h0 := hl.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (h.mono fun s hs => (saddleEquation_eq_zero.1 hs).2))
  have hz : saddleTime (a 0) = 0 := by
    rw [ha0, saddleTime_of_sq_le (by norm_num)]
    norm_num
  simpa [hr0, radSq, hz, bend_of_ge (show (1 / 2 : ℝ) ≤ 2 by norm_num)] using h0

/-- The centre lies in the saddle. -/
theorem turnEquation_half_zero (j : ZMod 3) :
    turnEquation j (1 / 2, (0 : EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hz : saddleTime (1 / 2) = 0 := by
    rw [saddleTime_of_sq_le (by norm_num)]
    norm_num
  exact saddleEquation_eq_zero.2 ⟨by simp [planeEquation], by
    dsimp only [levelEquation]
    rw [hz]
    simp⟩

/-- A curve of unit quaternions that starts at the centre of a ball is for short times a curve of
the coordinates of the ball. -/
theorem exists_curve_of_isOrientedBall
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {x : ℝ → ℍ[ℝ]}
    (hx : DifferentiableAt ℝ x 0) (h1 : ∀ s, ‖x s‖ = 1)
    (h0 : x 0 = toQuaternion (Knot.stereoInv (φ 0))) :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin 3), q 0 = 0 ∧ DifferentiableAt ℝ q 0 ∧
      ∀ᶠ s in 𝓝 0, x s = toQuaternion (Knot.stereoInv (φ (q s))) := by
  set e := Quaternion.linearIsometryEquivTuple
  have hz : DifferentiableAt ℝ (fun s => e (x s)) 0 :=
    e.toContinuousLinearEquiv.differentiableAt.comp _ hx
  have hz0 : e (x 0) = Knot.stereoInv (φ 0) := by rw [h0]; exact e.apply_symm_apply _
  have hp : e (x 0) 3 ≠ 1 := by rw [hz0]; exact Knot.stereoInv_apply_three_ne_one _
  have hy : DifferentiableAt ℝ (fun s => Knot.stereoProj (e (x s))) 0 :=
    DifferentiableAt.comp (g := Knot.stereoProj) (0 : ℝ) (Knot.differentiableAt_stereoProj hp) hz
  have hy0 : Knot.stereoProj (e (x 0)) = φ 0 := by rw [hz0, Knot.stereoProj_stereoInv]
  -- the chart has a local inverse
  obtain ⟨A, hA, -⟩ := hφ.2.1 0
  have hA' (v : EuclideanSpace ℝ (Fin 3)) : A v = fderiv ℝ φ 0 v :=
    (hA v).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)
  have hd : HasStrictFDerivAt φ (ContinuousLinearEquiv.ofBijective (fderiv ℝ φ 0)
      (LinearMap.ker_eq_bot.2 fun v w h => A.injective ((hA' v).trans (h.trans (hA' w).symm)))
      (LinearMap.range_eq_top.2 fun w => (A.surjective w).imp fun v h => (hA' v).symm.trans h) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
    hφ.1.contDiff.contDiffAt.hasStrictFDerivAt (by simp)
  refine ⟨fun s => hd.localInverse φ _ 0 (Knot.stereoProj (e (x s))), ?_, ?_, ?_⟩
  · dsimp only
    rw [hy0, hd.localInverse_apply_image]
  · refine DifferentiableAt.comp (0 : ℝ) ?_ hy
    rw [hy0]
    exact hd.to_localInverse.hasFDerivAt.differentiableAt
  · have h3 : ∀ᶠ s in 𝓝 0, e (x s) 3 ≠ 1 :=
      (differentiableAt_euclidean.1 hz 3).continuousAt.eventually_ne hp
    have h4 := hy.continuousAt.tendsto
    rw [hy0] at h4
    filter_upwards [h3, h4.eventually hd.eventually_right_inverse] with s h5 h6
    rw [h6]
    refine e.injective (Eq.trans ?_ (e.apply_symm_apply _).symm)
    exact (Knot.stereoInv_stereoProj (by rw [e.norm_map, h1]) h5).symm

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : Fin P.numCrossings → Fin 2}

/-- **The moved surface in a ball** where the vertices differ is the saddle from the picture `1` to
the picture `0`, which begins at the time of its piece. -/
theorem apply_mem_movedSurface_iff (h : u ≤ v) {I : Finset (Fin P.numCrossings)}
    (τ : Fin P.numCrossings → ℝ) {i : Fin P.numCrossings} (hi : i ∈ I) (hvu : v i ≠ u i)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (t : ℝ) :
    (t, toQuaternion (Knot.stereoInv (X.chart i q))) ∈
        movedSurface (pieceBall X) I (hopfSurface (X.surface v u h).carrier (X.ball u)) τ ↔
      turnEquation 1 (t - τ i, q) = 0 := by
  have hq' : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_closedBall_zero_iff.2 hq
  have hx : toQuaternion (Knot.stereoInv (X.chart i q)) ∈ pieceBall X i :=
    stereo_mem_crossingBalls.2 ⟨i, rfl, q, hq', rfl⟩
  have hinj {a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (e : toQuaternion a = toQuaternion b) : a = b :=
    Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)
  -- the Hopf link is not in the ball
  have hd {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
      toQuaternion (Knot.stereoInv (X.chart i q)) ≠ toQuaternion (X.ball u p) := fun e =>
    disjoint_left.1 (X.ball_disjoint u i) ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩
      ⟨_, mem_image_of_mem _ hq', hinj e⟩
  have h1 := (X.surface_standard v u h i hvu).trans
    (congrArg _ (Supplements.crossingSaddle_eq 1))
  obtain ⟨_, _, _, _, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  change (movedTime (pieceBall X) I τ t _, _) ∈ hopfSurface _ _ ↔ _
  rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) hi hx]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨θ, e | e⟩)
    · obtain rfl := Knot.stereoInv_injective (hinj e)
      obtain ⟨⟨p, s⟩, ⟨hp, hps⟩, e1⟩ := h1.le ⟨hy, mem_image_of_mem _ hq', trivial⟩
      obtain ⟨e2, rfl⟩ := Prod.mk.inj e1
      have hb {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) : p ∈ Skein.standardBall := fun k =>
        ((PiLp.norm_apply_le p k).trans hp).trans (by norm_num)
      rwa [(hφ i).1.2.2 (hb hp) (hb hq) e2] at hps
    · exact (hd (norm_ballCircle θ) e).elim
    · exact (hd (norm_ballDisk (Complex.norm_exp_ofReal_mul_I θ).le) e).elim
  · exact fun h2 => .inl ⟨_, (h1.ge ⟨(q, t - τ i), ⟨hq, h2⟩, rfl⟩).1, rfl⟩

/-- **The critical points of the time** on the surface between two vertices whose pieces are moved:
the centres of the balls where the vertices differ, half a unit of time after the pieces begin. -/
theorem isTimeCritical_movedSurface_iff (h : u < v) (τ : Fin P.numCrossings → ℝ)
    (p : ℝ × ℍ[ℝ]) :
    IsTimeCritical (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ) p ↔
      ∃ i ∈ differing v u, p = (τ i + 1 / 2, toQuaternion (Knot.stereoInv (X.chart i 0))) := by
  set S := movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ with hS
  have hn {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) : ‖p.2‖ = 1 :=
    (X.cobordism v u h.le).isSurface.1 (movedTime _ _ τ p.1 p.2, p.2) hp
  have key {i : Fin P.numCrossings} (hi : i ∈ differing v u) {q : EuclideanSpace ℝ (Fin 3)}
      (hq : ‖q‖ ≤ 1) (t : ℝ) :
      (t, toQuaternion (Knot.stereoInv (X.chart i q))) ∈ S ↔ turnEquation 1 (t - τ i, q) = 0 :=
    apply_mem_movedSurface_iff X h.le τ hi (Finset.mem_filter.1 hi).2 hq t
  obtain ⟨_, _, _, _, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  constructor
  · intro hp
    by_cases hb : ∃ i ∈ differing v u, p.2 ∈ pieceBall X i
    · obtain ⟨i, hi, hx⟩ := hb
      obtain ⟨k, rfl, q, hq, e⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, x⟩ := p
      obtain rfl : _ = x := e
      have hq := mem_closedBall_zero_iff.1 hq
      have h1 := (key hi hq t).1 hp.1
      by_contra hne
      rcases le_or_gt (7 / 8) (‖q‖ ^ 2) with h2 | h2
      · -- near the sphere the surface is a product
        exact not_isTimeCritical_of_line (fun s => (key hi hq s).2
          ((turnEquation_eq_zero_iff_ray 1 (x := (s - τ k, q)) h2).2
            ((turnEquation_eq_zero_iff_ray 1 (x := (t - τ k, q)) h2).1 h1))) hp
      · obtain ⟨γ, w, h0, hγ, hw, hev⟩ := exists_curve_exampleSurface 1 (x := (t - τ k, q))
          ((mem_exampleSurface_iff_inner 1 (by dsimp only; linarith)).2 h1) fun e => hne ⟨k, hi, by
            obtain ⟨e1, rfl⟩ := Prod.mk.inj e
            rw [← e1, add_sub_cancel]⟩
        have hΦ : DifferentiableAt ℝ (fun q => toQuaternion (Knot.stereoInv (X.chart k q)))
            (γ 0).2 :=
          (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.differentiableAt.comp _
            (Knot.contDiff_coe_stereoInv.differentiable (by simp) _)).comp _
              ((hφ k).1.1.contDiff.differentiable (by simp) _)
        have h4 : HasDerivAt (fun s => ((γ s).1 + τ k,
            toQuaternion (Knot.stereoInv (X.chart k (γ s).2)))) (w.1, _) 0 :=
          ((hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hγ).add_const _).prodMk
            (hΦ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hγ))
        refine not_isTimeCritical h4 hw ?_ (by simpa [h0] using hp)
        have h5 : ∀ᶠ s in 𝓝 0, ‖(γ s).2‖ ^ 2 < 7 / 8 :=
          (hγ.continuousAt.snd.norm.pow 2).eventually_lt continuousAt_const
            (show ‖(γ 0).2‖ ^ 2 < 7 / 8 by rwa [h0])
        filter_upwards [hev, h5] with s h6 h7
        refine (key hi (by nlinarith [norm_nonneg (γ s).2]) _).2 ?_
        rw [add_sub_cancel_right]
        exact (mem_exampleSurface_iff_inner 1 (by linarith)).1 h6
    · push Not at hb
      refine (not_isTimeCritical_of_line (fun t => ?_) hp).elim
      have h1 := hp.1
      change (movedTime _ _ τ _ _, _) ∈ pairSurface X h at h1 ⊢
      exact (isStaticOff_pairSurface X h _ _ p.2 (hn hp.1) hb).mp h1
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(key hi (by simp) _).2 (by simpa using turnEquation_half_zero 1),
      fun γ w h0 hγ hd => ?_⟩
    obtain ⟨q, hq0, hq, he⟩ := exists_curve_of_isOrientedBall (hφ i).1
      hd.differentiableAt.snd (fun s => hn (hγ s)) (congrArg Prod.snd h0)
    have h1 : ∀ᶠ s in 𝓝 0, ‖q s‖ < 1 :=
      hq.continuousAt.norm.eventually_lt continuousAt_const (by simp [hq0])
    have h2 := deriv_eq_zero_of_turnEquation 1 (a := fun s => (γ s).1 - τ i)
      (hd.differentiableAt.fst.sub_const _) hq (by simp [h0]) hq0 (by
        filter_upwards [h1, he] with s h3 h4
        refine (key hi h3.le _).1 ?_
        rw [← h4]
        exact hγ s)
    rw [deriv_sub_const] at h2
    exact (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hd).deriv.symm.trans h2

/-- Outside the pieces the surface and the metric of a pair of vertices are products. -/
theorem isProductOutsidePieces (h : u < v) : IsProductOutsidePieces (pieceBall X) (differing v u)
    (pairSurface X h) (X.cobordism v u h.le).metric := by
  set c := X.cobordism v u h.le
  refine ⟨(X.aux v).metric, (X.aux u).metric, fun t x hx => ⟨fun ht => ?_, fun ht => ⟨?_, fun hS =>
    c.metric_ends.2 t ht x hx fun i θ e => hS ((c.mem_iff_of_one_le t ht x).2 ⟨i, θ, e⟩)⟩⟩⟩
  · have h0 : (t, x) ∈ pairSurface X h ↔ (0, x) ∈ pairSurface X h := by
      rcases ht with ht | ht
      · exact (c.mem_iff_of_nonpos t ht x).trans (c.mem_iff_of_nonpos 0 le_rfl x).symm
      · exact iff_of_eq (isStaticOff_pairSurface X h t 0 x hx ht)
    have h1 {s : ℝ} (hs : s ≤ 0) (hS : (s, x) ∉ pairSurface X h) :
        c.metric s x = productGram ((X.aux v).metric x) :=
      c.metric_ends.1 s hs x hx fun i θ e => hS ((c.mem_iff_of_nonpos s hs x).2 ⟨i, θ, e⟩)
    refine ⟨h0, fun hS => ht.elim (fun ht => h1 ht hS) fun ht => ?_⟩
    exact (metric_static X h.le hx ((notMem_crossingBalls_iff X).2 ht) hS).trans
      (h1 le_rfl (h0.not.1 hS))
  · exact (c.mem_iff_of_one_le t ht x).trans (c.mem_iff_of_one_le 1 le_rfl x).symm

/-- **The saddles.**  At the centre of a ball where the vertices differ the time has a saddle on the
surface. -/
theorem isTimeSaddle_pairSurface (h : u < v) {i : Fin P.numCrossings} (hi : i ∈ differing v u) :
    IsTimeSaddle (pairSurface X h) (1 / 2, toQuaternion (Knot.stereoInv (X.chart i 0))) := by
  have hS : movedSurface (pieceBall X) (differing v u) (pairSurface X h) 0 = pairSurface X h := by
    simp [movedSurface, movedTime]
  obtain ⟨_, _, _, _, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  have h0 (j : ZMod 3) : saddleParam j 0 = (1 / 2, 0) := by simp [saddleParam]
  -- the curves of the parameters at the centre
  have key {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 0) {ε : ℝ}
      (hε : ∀ s, (saddleParam 1 (c s)).1 = 1 / 2 + ε * s ^ 2) : ∃ γ : ℝ → ℝ × ℍ[ℝ],
        ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = (1 / 2, toQuaternion (Knot.stereoInv (X.chart i 0))) ∧
          ∀ᶠ s in 𝓝 0, γ s ∈ pairSurface X h ∧ (γ s).1 = 1 / 2 + ε * s ^ 2 := by
    have hp := (contDiff_saddleParam 1).comp hc
    refine ⟨fun s => ((saddleParam 1 (c s)).1, toQuaternion (Knot.stereoInv (X.chart i
      (saddleParam 1 (c s)).2))), (contDiff_fst.comp hp).contDiffAt.prodMk
        ((Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp
          (Knot.contDiff_coe_stereoInv.comp ((hφ i).1.1.contDiff.comp
            (contDiff_snd.comp hp)))).contDiffAt), by simp [hc0, h0], ?_⟩
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(saddleParam 1 (c s)).2‖ < 1 :=
      hp.continuous.snd.norm.continuousAt.eventually_lt continuousAt_const (by simp [hc0, h0])
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (c s).1 ^ 2 + (c s).2 ^ 2 < 1 / 8 :=
      ((hc.continuous.fst.pow 2).add (hc.continuous.snd.pow 2)).continuousAt.eventually_lt
        continuousAt_const (by simp [hc0])
    filter_upwards [h1, h2] with s h1 h2
    refine ⟨hS.subset ((apply_mem_movedSurface_iff X h.le 0 hi (Finset.mem_filter.1 hi).2 h1.le
      _).2 ?_), hε s⟩
    simpa using (mem_exampleSurface_iff_inner 1 ((pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero).trans
      (by norm_num))).1 (saddleParam_mem 1 h2).2
  refine ⟨hS ▸ (isTimeCritical_movedSurface_iff X h 0 _).2 ⟨i, hi, by simp⟩, ?_⟩
  rintro ε (rfl | rfl)
  · exact key (contDiff_id.prodMk contDiff_const) rfl fun s => by simp [saddleParam]
  · exact key (contDiff_const.prodMk contDiff_id) rfl fun s => by simp [saddleParam]; ring

/-- **The balls of the crossings** are closed balls in the sphere. -/
theorem isClosedBall_pieceBall (i : P.Crossing) :
    Supplements.InstantonFamilies.IsClosedBall (pieceBall X i) := by
  obtain ⟨_, _, _, _, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  have hb {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Metric.closedBall 0 1) :
      p ∈ Skein.standardBall := fun k =>
    ((PiLp.norm_apply_le p k).trans (mem_closedBall_zero_iff.1 hp)).trans (by norm_num)
  rw [pieceBall, crossingBalls, biUnion_singleton]
  refine Supplements.InstantonFamilies.isClosedBall_stereoInv (hφ i).1.1.contDiff
    (fun p _ => ?_) fun p hp q hq e => (hφ i).1.2.2 (hb hp) (hb hq) e
  obtain ⟨A, hA, -⟩ := (hφ i).1.2.1 p
  exact fun v w e => A.injective ((hA v).trans ((DFunLike.congr_fun mfderiv_eq_fderiv v).trans
    (e.trans ((hA w).trans (DFunLike.congr_fun mfderiv_eq_fderiv w)).symm)))

/-- **The family of metrics** of a pair of vertices. -/
theorem isFamilyStructure (h : u < v) : IsFamilyStructure v u (pieceBall X) (pairSurface X h)
    (X.cobordism v u h.le).metric :=
  ⟨(X.cobordism v u h.le).isSurface, ⟨fun i _ => isClosedBall_pieceBall X i,
    pairwiseDisjoint_pieceBall X _⟩, isProductOutsidePieces X h,
    fun _ => 1 / 2, fun i => toQuaternion (Knot.stereoInv (X.chart i 0)),
    fun i hi => ⟨stereo_mem_crossingBalls.2 ⟨i, rfl, 0, by simp, rfl⟩,
      isTimeSaddle_pairSurface X h hi⟩, fun _ => ⟨isOrbifoldMetricAlong_pair X h _, fun p =>
      (isTimeCritical_movedSurface_iff X h _ p).trans (by simp)⟩⟩

end FurtherProofs.SingularCube
