/-
The changes in one ball of a cube of links as changes in a host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host
import Canon.Lemmas.FurtherProofs.SingularCube.Outer
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TongueAngles

/-!
# The triple steps of a cube are changes in a host

After three changes in one ball a link of a cube is the same as before.  The changes take place at
the end of a tongue, which leads to this ball.

## Main results

* `FurtherProofs.SingularCube.CubeEquations.isConformalAt_surface`: the surface of all changes
  near one change.
* `FurtherProofs.SingularCube.SaddleCube.Realization.isHostChange`
* `FurtherProofs.SingularCube.SaddleCube.Realization.showsChanges`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SingularInstanton SkeinTriangle

section Times

variable {N m : ℕ} {i : Fin N} {j : Fin m} {t : ℝ}
  (h : ∀ l, (j < l → eventTime i l + 1 < t) ∧ (l < j → t < eventTime i l))
include h

/-- Before a change and after the ones before it. -/
private theorem mem_restTimes_succ (ht : t < eventTime i j) : t ∈ restTimes i j.succ := fun l =>
  ⟨fun hl => (h l).1 (Fin.succ_le_castSucc_iff.1 hl),
    fun hl => (Fin.succ_le_succ_iff.1 hl).lt_or_eq.elim (h l).2 fun e => e ▸ ht⟩

/-- After a change and before the ones after it. -/
private theorem mem_restTimes_castSucc (ht : eventTime i j + 1 < t) : t ∈ restTimes i j.castSucc :=
  fun l => ⟨fun hl => (Fin.castSucc_le_castSucc_iff.1 hl).lt_or_eq.elim (h l).1 fun e => e ▸ ht,
    fun hl => (h l).2 (Fin.succ_le_castSucc_iff.1 hl)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {T : SaddleEquations} {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- **The surface of all changes near one change** is that of this change, until the next one. -/
theorem CubeEquations.isConformalAt_surface (Z : CubeEquations T L φ) (hL : IsSaddleCube L φ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2) {k : (Z.surface hL m).Index}
    (hk : (t, φ i q) ∈ (Z.surface hL m).source k) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun x => (Z.surface hL m).equation k (x.1, φ i x.2))
      (fun x => T.moving (j + 1 : ℕ) (x.1 - eventTime i j, x.2)) (t, q) := by
  let g (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × Y := (x.1, φ i x.2)
  have hg : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g :=
    contDiff_fst.contMDiff.prodMk ((hL.isLocalDiffeomorph i).contMDiff.comp contDiff_snd.contMDiff)
  let e (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (x.1 - eventTime i j, x.2)
  have he : ContDiff ℝ ∞ e := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  -- it is enough to know one of the local equations
  suffices H : ∃ l, (t, φ i q) ∈ (Z.surface hL m).source l ∧
      IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((Z.surface hL m).equation l ∘ g)
        (T.moving (j + 1 : ℕ) ∘ e) (t, q) by
    obtain ⟨l, hl, h1⟩ := H
    exact (((Z.surface hL m).isEquationSystem.isConformalAt hk hl).comp (φ := g) hg).trans h1
  -- a picture
  have key {a : Fin (m + 1)} (ha : t ∈ restTimes i a)
      (h1 : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (T.moving (j + 1 : ℕ))
        (T.still (a : ℕ) ∘ Prod.snd) (e (t, q))) :
      ∃ l, (t, φ i q) ∈ (Z.surface hL m).source l ∧
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((Z.surface hL m).equation l ∘ g)
          (T.moving (j + 1 : ℕ) ∘ e) (t, q) := by
    let w : Fin N → Fin (m + 1) := update (fun _ => 0) i a
    have hw : w i = a := by simp [w]
    refine ⟨.inl w, fun l hl => ?_, ?_⟩
    · obtain rfl : i = l := by
        by_contra hil
        exact disjoint_left.1 (hL.disjoint hil)
          (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by linarith)))
          (image_mono (closedBall_subset_closedBall (by norm_num)) hl)
      exact hw ▸ ha
    · have h2 := (Z.isConformalAt_ball (pictures w) i hq.le).comp (φ := Prod.snd) (x := (t, q))
        contDiff_snd.contMDiff
      rw [pictures, hw] at h2
      exact h2.trans (h1.comp he.contMDiff).symm
  rcases lt_or_ge t (eventTime i j) with h1 | h1
  · exact key (mem_restTimes_succ h h1) (T.isConformalAt_early _ (.inl (by simp [e]; linarith)))
  rcases lt_or_ge (eventTime i j + 1) t with h2 | h2
  · refine key (mem_restTimes_castSucc h h2) ?_
    have h3 := T.isConformalAt_late (j + 1 : ℕ) (x := e (t, q)) (.inl (by simp [e]; linarith))
    rwa [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ] at h3
  · have hq' : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) := mem_ball_zero_iff.2 hq
    refine ⟨.inr (i, j), ⟨?_, q, hq', rfl⟩, (IsConformalAt.refl _ _).congr ?_ .rfl⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [twenty_le_period m i]
    · filter_upwards [continuous_snd.continuousAt.eventually_mem (isOpen_ball.mem_nhds hq')]
        with x hx
      exact congrArg (fun y => T.moving (j + 1 : ℕ) (x.1 - eventTime i j, y))
        (hL.leftInvOn i hx)

end Times

variable {N n : ℕ} {X : SaddleCube N} {R : X.Realization n} {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
  {ι : Type} {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}

/-- The times of one of three changes in a row, until the next one, come after all earlier changes
in the ball and before all later ones. -/
private theorem eventTime_lt_or {i : Fin N} {b : ℕ} (hb : b + 2 < n) {τ : Fin 3 → ℝ}
    (hτ : ∀ l, τ l = eventTime i (⟨b + l, by omega⟩ : Fin n)) {a : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (τ 2 - 6) (τ 0 + 7)) (hta : ∀ l, (a < l → τ l + 1 < t) ∧ (l < a → t < τ l))
    (j : Fin n) : ((⟨b + a, by omega⟩ : Fin n) < j → eventTime i j + 1 < t) ∧
      (j < (⟨b + a, by omega⟩ : Fin n) → t < eventTime i j) := by
  have h2 := twenty_le_period n i
  have key (l : Fin 3) (hl : (j : ℕ) = b + l) : τ l = eventTime i j := by
    rw [hτ]
    exact congrArg _ (Fin.ext hl.symm)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have hj : b + a < (j : ℕ) := hj
    by_cases hj' : (j : ℕ) ≤ b + 2
    · obtain ⟨l, hl⟩ : ∃ l : Fin 3, (j : ℕ) = b + l := ⟨⟨j - b, by omega⟩, by simp; omega⟩
      rw [← key l hl]
      exact (hta l).1 (Fin.lt_def.2 (by omega))
    · have h3 := eventTime_add_period_le (i := i) (j := (⟨b + 2, hb⟩ : Fin n)) (k := j)
        (Fin.lt_def.2 (by simp; omega))
      have h4 : τ 2 = eventTime i (⟨b + 2, hb⟩ : Fin n) := hτ 2
      linarith [ht.1]
  · have hj : (j : ℕ) < b + a := hj
    by_cases hj' : b ≤ j
    · obtain ⟨l, hl⟩ : ∃ l : Fin 3, (j : ℕ) = b + l := ⟨⟨j - b, by omega⟩, by simp; omega⟩
      rw [← key l hl]
      exact (hta l).2 (Fin.lt_def.2 (by omega))
    · have h3 := eventTime_add_period_le (i := i) (j := j) (k := (⟨b, by omega⟩ : Fin n))
        (Fin.lt_def.2 (by simp; omega))
      have h4 : τ 0 = eventTime i (⟨b, by omega⟩ : Fin n) := hτ 0
      linarith [ht.2]

variable {k : Fin N} {c : ZMod 3} {ε m : ℝ}
  {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r : EuclideanSpace ℝ (Fin 3) → ℝ}

section

variable {v : Fin N → Fin 3}
  (hΨ : IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε m Ψ)
  (hr : IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ r)
include hΨ hr

/-- **Changes in a ball of a cube** happen in a host.  Nothing changes elsewhere near the host. -/
theorem SaddleCube.Realization.isHostChange_of_isTotal (hm : 1 ≤ m)
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (hF : R.ground.IsTotal F) {j : OpenPartialHomeomorph (ℝ × (R.slice v).Space) (ConeManifold D)}
    (hj : ∀ p ∈ j.source, j p = (p.1, R.homeo v p.2))
    (hjT : (R.slice v).datum.frame.cylinder.IsIdentification T j)
    (hjF : (R.slice v).bundle.cylinder.AgreesAlong F.toMetricBundle j) {a b : ℝ}
    (hjs : ∀ t ∈ Ioo (a - 4) (b + 4), ∀ x, (t ∈ Icc a b → Ψ x ∉ X.ball k '' closedBall 0 1) →
      (t, (R.homeo v).symm (Ψ x)) ∈ j.source) :
    IsHostChange (R.slice v).bundle F sphereFrame (R.homeo v) ε m Ψ a b := by
  have hΨB {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) :
      Ψ (tonguePoint ε p) = X.ball k (Knot.saddleTurn c (r p • p)) :=
    hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)
  refine ⟨R.base_ground ▸ hF.isPositiveOver, ⟨j, hj, fun t ht x _ hx => hjs t ht x fun ht' => ?_,
    hjT, hjF⟩, _, (isClosed_univ.prod R.ground.isClosed_core).isOpen_compl, fun t _ p hp h1 => ?_,
      hF.agreesAlong.symm⟩
  · rintro ⟨q, hq1, hqx⟩
    have h3 : ‖(Knot.saddleTurn c).symm q‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 hq1
    refine hx ht' ⟨_, mem_closedBall_zero_iff.2 h3, hΨ.injective ?_⟩
    rw [hΨB (h3.trans hm), hr.eq_one h3, one_smul, LinearIsometryEquiv.apply_symm_apply, hqx]
  · rw [hΨB hp] at h1
    refine disjoint_left.1 (R.disjoint_region k) (subset_closure (R.ground.core_subset h1.2))
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_))
    rw [LinearIsometryEquiv.norm_map]
    linarith [hr.norm_lt p]

/-- **The link of a host** shows the picture in the ball. -/
theorem SaddleCube.Realization.showsPicture (hR : IsAngular h U f R.saddles) {d : ZMod 3}
    (hd : v k = d + c) : ShowsPicture R.saddles d (R.equations.cone v) ε m Ψ := fun p _ hp _ => by
  refine hR.isConformalAt_still_tongue hr (X.isSaddleCube.isLocalDiffeomorph k)
    ((X.isSaddleCube.injOn k).mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)))) hΨ.isLocalDiffeomorph.contMDiff hp ?_
  rw [sub_add_eq_add_sub, sub_add_cancel, ← hd]
  refine R.equations.isConformalAt_ball v k ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (hr.norm_lt p).le

end

variable {v u : Fin N → Fin (n + 1)} (hvu : (v k : ℕ) = u k + 3) (hvu' : ∀ i ≠ k, v i = u i)
  (hm : 1 ≤ m) (hΨ : IsHost (R.slice (pictures v)).bundle sphereFrame
    (R.equations.cone (pictures v)) (R.homeo (pictures v)) ε m Ψ)
  (hr : IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ r)
  (hd : ∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2))) {τ : Fin 3 → ℝ}
  (hτ : ∀ i, τ i = eventTime k (⟨u k + i, by have := (v k).isLt; omega⟩ : Fin n))
include hvu hΨ hr hτ

include hvu' hm hd in
/-- **The triple steps of a cube** happen in a host. -/
theorem SaddleCube.Realization.isHostChange {a b : ℝ} (ha : a ≤ τ 2) (ha' : τ 2 - 2 ≤ a)
    (hb : τ 0 + 1 ≤ b) (hb' : b ≤ τ 0 + 3) :
    IsHostChange (R.slice (pictures v)).bundle R.bundle sphereFrame (R.homeo (pictures v)) ε m Ψ
      a b := by
  have hun : (u k : ℕ) + 2 < n := by have := (v k).isLt; omega
  have huv : pictures u = pictures v := funext fun i => by
    obtain rfl | hi := eq_or_ne i k
    · rw [pictures, pictures, hvu, Nat.cast_add]
      exact (add_zero _).symm
    · rw [pictures, pictures, hvu' i hi]
  have h1 := R.isIdentification_part huv
  refine R.isHostChange_of_isTotal hΨ hr hm R.isTotal (fun p _ => rfl) h1.toIsIdentification
    ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩ fun t ht x htx => ⟨trivial, ?_⟩
  change (t, R.homeo _ ((R.homeo _).symm (Ψ x))) ∈ stillRegion X.ball v ∪ stillRegion X.ball u
  rw [Homeomorph.apply_symm_apply]
  have ht : t ∈ Ioo (τ 2 - 6) (τ 0 + 7) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hτ' {a l : Fin 3} (hal : a < l) : τ l + 1 ≤ τ a := by
    rw [hτ, hτ]
    linarith [twenty_le_period n k, eventTime_add_period_le (i := k)
      (j := (⟨u k + a, by omega⟩ : Fin n)) (k := (⟨u k + l, by omega⟩ : Fin n))
      (Fin.lt_def.2 (Nat.add_lt_add_left hal _))]
  -- the place meets no other ball
  have hx {l : Fin N} (hl : Ψ x ∈ X.ball l '' closedBall 0 1) : l = k := by
    by_contra hlk
    exact disjoint_left.1 (hd l hlk) (mem_range_self x)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hl)
  rcases lt_or_ge t (τ 2) with h1 | h1
  · refine .inl fun l hl => ?_
    obtain rfl := hx hl
    have h2 : v l = (⟨u l + (2 : Fin 3), hun⟩ : Fin n).succ := Fin.ext hvu
    rw [h2]
    exact mem_restTimes_succ (eventTime_lt_or hun hτ ht fun j =>
      ⟨fun hj => absurd (Fin.le_last j) hj.not_ge, fun hj => by linarith [hτ' hj]⟩) (hτ 2 ▸ h1)
  rcases lt_or_ge (τ 0 + 1) t with h2 | h2
  · refine .inr fun l hl => ?_
    obtain rfl := hx hl
    have h3 : u l = (⟨u l + (0 : Fin 3), by omega⟩ : Fin n).castSucc := rfl
    rw [h3]
    exact mem_restTimes_castSucc (eventTime_lt_or hun hτ ht fun j =>
      ⟨fun hj => by linarith [hτ' hj], fun hj => absurd hj (Fin.not_lt_zero j)⟩) (hτ 0 ▸ h2)
  -- during the changes the point is not in the ball
  · exact .inl fun l hl => absurd (hx hl ▸ hl) (htx ⟨ha.trans h1, h2.trans hb⟩)

/-- **The triple steps of a cube** show the changes of a crossing. -/
theorem SaddleCube.Realization.showsChanges (hR : IsAngular h U f R.saddles) :
    ShowsPicture R.saddles ((u k : ℕ) - c) (R.equations.cone (pictures v)) ε m Ψ ∧
      ShowsChanges R.saddles ((u k : ℕ) - c) (R.equations.surface X.isSaddleCube n) ε m Ψ τ := by
  have hun : (u k : ℕ) + 2 < n := by have := (v k).isLt; omega
  refine ⟨R.showsPicture hΨ hr hR ?_, fun i t p l ht hti hp hl => ?_⟩
  · rw [pictures, hvu, Nat.cast_add, sub_add_cancel]
    exact add_zero _
  · refine hR.isConformalAt_moving_tongue hr (X.isSaddleCube.isLocalDiffeomorph k)
      ((X.isSaddleCube.injOn k).mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)))) hΨ.isLocalDiffeomorph.contMDiff hp ?_
    rw [hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)] at hl
    have h1 := R.equations.isConformalAt_surface (eventTime_lt_or hun hτ ht hti) X.isSaddleCube
      (q := Knot.saddleTurn c (r p • p)) (by
        rw [LinearIsometryEquiv.norm_map]
        exact hr.norm_lt p) hl
    have h3 : ((u k : ℕ) - c + (i : ℕ) + c + 1 : ZMod 3) = ((u k + i + 1 : ℕ) : ZMod 3) := by
      push_cast
      ring
    rwa [h3, hτ]

end FurtherProofs.SingularCube
