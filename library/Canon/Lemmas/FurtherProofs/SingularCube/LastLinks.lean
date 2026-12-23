/-
The links of a cube with the last two pictures in each ball, as walls in the metric of a clock.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube
import Canon.Lemmas.FurtherProofs.SingularCube.BaseClock
import Canon.Lemmas.FurtherProofs.SingularCube.LastLevels
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TurnedGraphs
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WithSteps

/-!
# The last links of a cube

In the orbifold of all changes of a cube the links with the pictures `0` and `1` lie along the
graphs of functions.  Near these graphs the clock of the last changes depends on the time alone.  So
in the metric for which this clock has the speed one the links are walls.

## Main definitions

* `FurtherProofs.SingularCube.lastLinks N m`: the links with the pictures `0` and `1`.
* `FurtherProofs.SingularCube.SaddleCube.Realization.place R r v`: the places near a link.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.isClock`: late enough the metric is that of
  the clock, where nothing changes.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isClockCube`: the walls.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (IsWallClock)

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N}

/-- The places in the neighbourhoods of the links. -/
def SaddleCube.Realization.place {m : ℕ} (R : X.Realization m) (r : ℝ) (v : Fin N → Fin (m + 1))
    (p : ℝ × S3) : ℝ := 4 * (r + 4) * (p.1 - R.graph v p.2)

/-- The links which show the last two pictures of each ball. -/
def lastLinks (N m : ℕ) : Set (Fin N → Fin (m + 1)) := {v | ∀ i, (v i : ℕ) ≤ 1}

/-- The products of the derivatives of a time and of a clock. -/
private theorem sum_mul_eq {v w : Fin 4 → ℝ} {b : ℝ} (hv : v = Pi.single 0 1)
    (hw : w = Pi.single 0 b) : ∑ i, v i * w i = b := by
  simp [hv, hw, Pi.single_apply]

/-- The frames of a clock which depends on the time alone. -/
private theorem clockMatrix_eq {v w : Fin 4 → ℝ} {b : ℝ} (hb : b ≠ 0) (hv : v = Pi.single 0 1)
    (hw : w = Pi.single 0 b) : 1 + (b⁻¹ - 1) • Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ℝ) =
      1 + (∑ i, v i * w i)⁻¹ • Matrix.vecMulVec (fun i => v i - w i) fun i => v i := by
  rw [sum_mul_eq hv hw, hv, hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, hb, mul_sub]

variable {β : ℝ × S3 → ℝ} {v : Fin N → Fin 6}

private theorem le_one_of_mem (hv : v ∈ lastLinks N 5) : v ≤ 1 :=
  fun i => Fin.le_def.2 (hv i)

/-- The levels of the last links lie between those of the first and of the last of them. -/
private theorem levels_mem (hv : v ∈ lastLinks N 5) :
    outerLevel v ∈ Icc (outerLevel (1 : Fin N → Fin 6)) (outerLevel (0 : Fin N → Fin 6)) ∧
      ∀ k, innerLevel (1 : Fin N → Fin 6) k ≤ innerLevel v k := by
  refine ⟨⟨?_, ?_⟩, fun k => ?_⟩
  · rcases (le_one_of_mem hv).eq_or_lt with rfl | h
    exacts [le_rfl, by linarith [outerLevel_add_two_le h]]
  · rcases (show 0 ≤ v from fun i => Fin.zero_le _).eq_or_lt with rfl | h
    exacts [le_rfl, by linarith [outerLevel_add_two_le h]]
  · rcases (le_one_of_mem hv).eq_or_lt with rfl | h
    exacts [le_rfl, by linarith [innerLevel_add_two_le h k]]

/-- Late enough the clock depends on the time alone. -/
theorem SaddleCube.IsBaseClock.eventually_eq_of_graph_le (hβ : X.IsBaseClock β)
    (R : X.Realization 5) {p : ℝ × S3} (hp : R.graph 1 p.2 ≤ p.1 + 2) :
    ∀ᶠ q in 𝓝 p, β q = β (q.1, p.2) := by
  by_cases h : ∃ k, p.2 ∈ X.ball k '' Metric.ball 0 (3 / 2)
  · obtain ⟨k, hk⟩ := h
    have h1 := R.graph_mem 1 k p.2 hk
    rw [uIcc_of_ge (innerLevel_le_outerLevel (fun _ => le_rfl) k)] at h1
    exact hβ.eventually_eq_left k (image_mono ball_subset_closedBall hk) (by linarith [h1.1])
  · have h := not_exists.1 h
    have h1 := (R.eventually_graph_eq_outerLevel 1).self_of_nhdsSet p.2 (by simpa using h)
    exact hβ.eventually_eq_right h (by linarith)

/-- The times of the clock near the last links. -/
private theorem SaddleCube.IsBaseClock.mem_Icc (hβ : X.IsBaseClock β) (R : X.Realization 5)
    (hv : v ∈ lastLinks N 5) {p : ℝ × S3} (hp : |p.1 - R.graph v p.2| ≤ 2) :
    β p ∈ Icc (-1 / 20 : ℝ) (21 / 20) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  obtain ⟨⟨h3, h4⟩, h5⟩ := levels_mem hv
  by_cases h : ∃ k, p.2 ∈ X.ball k '' Metric.ball 0 (3 / 2)
  · obtain ⟨k, hk⟩ := h
    have h6 := R.graph_mem v k _ hk
    have h7 := innerLevel_le_outerLevel hv k
    rw [uIcc_of_ge h7] at h6
    have h8 := h5 k
    exact Ioo_subset_Icc_self (hβ.mem_left k (image_mono ball_subset_closedBall hk)
      ⟨by linarith [h6.1], by linarith [h6.2]⟩)
  · have h := not_exists.1 h
    have h6 := (R.eventually_graph_eq_outerLevel v).self_of_nhdsSet p.2 (by simpa using h)
    have h7 := hβ.mem_right h ⟨by linarith, by linarith⟩
    exact ⟨by linarith [h7.1], h7.2.le⟩

variable (R : X.Realization 5)

/-- The link with the picture `1` in each ball is the first one. -/
theorem SaddleCube.Realization.graph_one_le (hv : v ∈ lastLinks N 5) (x : S3) :
    R.graph 1 x ≤ R.graph v x := by
  rcases (le_one_of_mem hv).eq_or_lt with rfl | h
  exacts [le_rfl, by linarith [R.graph_add_two_le 1 v h x]]

variable (hβ : X.IsBaseClock β) {G : R.frame.Stretch}
  (hG : ∀ p : ℝ × S3, R.graph 1 p.2 ≤ p.1 + 3 → G.toFun p =
    1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
include hβ hG

/-- **The metric is that of the clock** late enough, where nothing changes. -/
theorem SaddleCube.Realization.isClock {U : Set (ℝ × S3)}
    (hU : ∀ x ∈ U, x ∈ stillRegion X.ball v ∧ R.graph 1 x.2 ≤ x.1 + 2) :
    R.frame.IsClock (fun p : ℝ × S3 => p.1) β G U := by
  have h1 {x : ℝ × S3} (hx : x ∈ U) :
      (fun i => R.frame.frameDeriv i (fun p : ℝ × S3 => p.1) x) = Pi.single 0 1 ∧
      (fun i => R.frame.frameDeriv i β x) = Pi.single 0 (deriv (fun t => β (t, x.2)) x.1) := by
    obtain ⟨y, hy⟩ := (R.homeo (pictures v)).surjective x.2
    have h2 : (x.1, R.homeo (pictures v) y) ∈ stillRegion X.ball v := hy ▸ (hU x hx).1
    have h3 := R.frameDeriv_eq (p := (x.1, y)) h2 contMDiff_fst
    have h4 := R.frameDeriv_eq (p := (x.1, y)) h2 hβ.contMDiff
    simp only [hy] at h3 h4
    refine ⟨funext (Fin.cases (h3.1.trans (deriv_id _)) fun i =>
      (h3.2 i).trans ((R.slice _).frame.frameDeriv_fun_const i x.1 y)),
      funext (Fin.cases h4.1 fun i => (h4.2 i).trans ?_)⟩
    refine ((R.slice _).frame.frameDeriv_congr i ?_).trans
      ((R.slice _).frame.frameDeriv_fun_const i (β x) y)
    have h5 : Filter.Tendsto (fun z => (x.1, R.homeo (pictures v) z)) (𝓝 y) (𝓝 x) := by
      have h6 : ContinuousAt (fun z => (x.1, R.homeo (pictures v) z)) y := by fun_prop
      rw [ContinuousAt, hy] at h6
      exact h6
    exact h5.eventually (hβ.eventually_eq_of_graph_le R (hU x hx).2)
  refine ⟨fun {x} hx => (hG x (by linarith [(hU x hx).2])).trans
    (clockMatrix_eq (hβ.deriv_pos x).ne' (h1 hx).1 (h1 hx).2), fun {x} hx => .inr ?_⟩
  rw [show ∑ i, _ = _ from sum_mul_eq (h1 hx).1 (h1 hx).2]
  exact hβ.deriv_pos x

/-- Near the last links the orbifold is a cylinder with the time `β`. -/
private theorem SaddleCube.Realization.exists_cylinder
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    (hv : v ∈ lastLinks N 5) :
    ∃ c : OpenPartialHomeomorph (ℝ × (R.slice (pictures v)).Space)
        (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))),
      c.target = {p : ℝ × S3 | |p.1 - R.graph v p.2| < 1} ∧
      (∀ p : ℝ × S3, |p.1 - R.graph v p.2| < 1 →
        c.symm p = (β p, (R.homeo (pictures v)).symm p.2)) ∧
      (R.slice (pictures v)).bundle.cylinder.toMetricBundle.IsIdentification
        ((R.bundle.stretch G).remodel c₀).toMetricBundle c := by
  have hU : IsOpen {p : ℝ × S3 | |p.1 - R.graph v p.2| < 1} := by
    have h1 : Continuous (R.graph v) := (R.graph v).contMDiff.continuous
    exact isOpen_lt (by fun_prop) continuous_const
  have hs : IsSmoothFunction (X := ConeManifold (R.equations.surface X.isSaddleCube 5))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) β := hβ.contMDiff.comp ConeManifold.contMDiff_proj
  have hUv : ∀ p : ℝ × S3, |p.1 - R.graph v p.2| < 1 → p ∈ stillRegion X.ball v := fun p hp =>
    R.mem_stillRegion v p (hp.le.trans (by norm_num))
  obtain ⟨e, he, hes, hei⟩ := (R.isClock hβ hG fun p (hp : |p.1 - R.graph v p.2| < 1) =>
    ⟨hUv p hp, by linarith [R.graph_one_le hv p.2, (abs_lt.1 hp).1]⟩).exists_isIdentification hU hs
    (R.isStill v) (fun p _ => rfl) (fun (p : ℝ × S3) hp => ⟨hUv p hp, trivial⟩)
    fun s s' y _ _ _ _ h => strictMono_of_deriv_pos
      (f := fun t => β (t, R.homeo (pictures v) y)) (fun t => hβ.deriv_pos (t, _)) h
  exact ⟨e.trans (.refl _), (univ_inter e.target).trans he, hes, hei.trans
    ((R.bundle.stretch G).isIdentification_remodel c₀)⟩

variable {r : ℝ}

/-- The last links are places in cylinders with the time `β`. -/
private theorem SaddleCube.Realization.exists_isPlace
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    (hr : 0 ≤ r) (hv : v ∈ lastLinks N 5) :
    ∃ c, ((R.bundle.stretch G).remodel c₀).IsPlace β (R.slice (pictures v)).datum r c
        (R.place r v) ∧ ∀ p ∈ c.source, (c p : ℝ × S3).2 = R.homeo (pictures v) p.2 := by
  obtain ⟨c, hc, hcs, hci⟩ := R.exists_cylinder hβ hG c₀ hv
  have hκ : 0 < 4 * (r + 4) := by linarith
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (R.graph v) := (R.graph v).contMDiff
  have hg' : Continuous (R.graph v) := hg.continuous
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (R.place r v) :=
    contMDiff_const.mul (contMDiff_fst.sub (hg.comp contMDiff_snd))
  have hnear {p : ℝ × S3} (hp : |R.place r v p| ≤ r + 5) : |p.1 - R.graph v p.2| < 1 := by
    rw [SaddleCube.Realization.place, abs_mul, abs_of_pos hκ] at hp
    by_contra! h
    nlinarith
  have hcp {p : ℝ × (R.slice (pictures v)).Space} (hp : p ∈ c.source) :
      |(c p : ℝ × S3).1 - R.graph v (c p : ℝ × S3).2| < 1 ∧ β (c p) = p.1 ∧
        (c p : ℝ × S3).2 = R.homeo (pictures v) p.2 := by
    have h1 : c p ∈ {p : ℝ × S3 | |p.1 - R.graph v p.2| < 1} := hc ▸ c.map_source hp
    have h2 := (hcs _ h1).symm.trans (c.left_inv hp)
    exact ⟨h1, congrArg Prod.fst h2, ((R.homeo _).symm_apply_eq.1 (congrArg Prod.snd h2))⟩
  refine ⟨c, ⟨?_, hci, fun hp => (hcp hp).2.1, ?_, fun x hx => ?_, fun {x} hx => ?_,
    fun {p} hp hp' => ?_, fun y a ha => ?_⟩, fun p hp => (hcp hp).2.2⟩
  · exact (hq.comp ConeManifold.contMDiff_proj).comp (Remodel.diffeomorph c₀ _).contMDiff
  · have h1 : IsClosed {p : ℝ × S3 | |R.place r v p| ≤ r + 5} :=
      isClosed_le hq.continuous.abs continuous_const
    obtain ⟨C, hC⟩ := (isCompact_range hg').isBounded.exists_norm_le
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset h1 fun p hp =>
      (⟨?_, trivial⟩ : p ∈ Icc (-(C + 1)) (C + 1) ×ˢ univ)
    have h2 := hC _ ⟨p.2, rfl⟩
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_le.1 h2
    have h4 := abs_lt.1 (hnear hp)
    constructor <;> linarith
  · rw [hc]
    exact hnear hx
  · exact hβ.mem_Icc R hv (by linarith [hnear hx])
  · obtain ⟨s, y⟩ := p
    let x := R.homeo (pictures v) y
    let t (s : ℝ) : ℝ := (c (s, y) : ℝ × S3).1
    have h1 : ∀ᶠ s' in 𝓝 s, (s', y) ∈ c.source :=
      (Continuous.prodMk_left y).continuousAt (x := s) |>.eventually (c.open_source.mem_nhds hp)
    have h2 {s'} (hs : (s', y) ∈ c.source) : (c (s', y) : ℝ × S3) = (t s', x) :=
      Prod.ext rfl (hcp hs).2.2
    have h3 : ContinuousAt t s := (continuous_fst (X := ℝ) (Y := S3)).continuousAt.comp
      (ContinuousAt.comp (f := fun s => (s, y)) (c.continuousAt hp) (by fun_prop))
    have h4 := hβ.deriv_pos (t s, x)
    have h5 := HasDerivAt.of_local_left_inverse h3
      (differentiableAt_of_deriv_ne_zero h4.ne').hasDerivAt h4.ne' (h1.mono fun s' hs =>
        (congrArg β (h2 hs)).symm.trans (hcp hs).2.1)
    have h6 := ((h5.sub_const (R.graph v x)).const_mul (4 * (r + 4))).congr_of_eventuallyEq
      (f₁ := fun s => R.place r v (c (s, y))) (h1.mono fun s' hs => congrArg (R.place r v) (h2 hs))
    exact (mul_pos hκ (inv_pos.2 h4)).trans_eq h6.deriv.symm
  · let x := R.homeo (pictures v) y
    let p : ℝ × S3 := (R.graph v x + a / (4 * (r + 4)), x)
    have h1 : R.place r v p = a := by
      rw [SaddleCube.Realization.place, add_sub_cancel_left, mul_div_cancel₀ _ hκ.ne']
    have h2 := hnear (h1 ▸ ha)
    have h3 : c.symm p = (β p, y) :=
      (hcs p h2).trans (Prod.ext rfl ((R.homeo _).symm_apply_apply y))
    have h4 : p ∈ c.target := hc ▸ h2
    refine ⟨β p, ⟨h3 ▸ c.map_target h4, ?_⟩, fun s ⟨hs, hs'⟩ => ?_⟩
    · rw [← h3, c.right_inv h4, h1]
    · have h5 := (hcp hs).2.2
      have h6 : 4 * (r + 4) * ((c (s, y) : ℝ × S3).1 - R.graph v (c (s, y) : ℝ × S3).2) = a := hs'
      rw [h5] at h6
      have h7 : (c (s, y) : ℝ × S3) = p := Prod.ext
        (sub_eq_iff_eq_add'.1 (eq_div_of_mul_eq hκ.ne' ((mul_comm _ _).trans h6))) h5
      exact (hcp hs).2.1.symm.trans (congrArg β h7)

omit hβ hG in
/-- The neighbourhood of a link as a cylinder over its slice. -/
private def SaddleCube.Realization.placeHomeo (R : X.Realization 5) (v : Fin N → Fin 6)
    (hr : 0 ≤ r) : ℝ × (R.slice (pictures v)).Space ≃ₜ ℝ × S3 :=
  have hr : 4 * (r + 4) ≠ 0 := by linarith
  have hg : Continuous (R.graph v) := (R.graph v).contMDiff.continuous
  { toFun p := (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2)
    invFun p := (R.place r v p, (R.homeo _).symm p.2)
    left_inv p := Prod.ext (by
      show 4 * (r + 4) * (_ + _ - _) = _
      rw [add_sub_cancel_left, ← mul_assoc, mul_one_div_cancel hr, one_mul])
      ((R.homeo _).symm_apply_apply p.2)
    right_inv p := Prod.ext (by
      show R.graph v (R.homeo _ ((R.homeo _).symm p.2)) + 1 / _ * (4 * (r + 4) * (_ - _)) = _
      rw [(R.homeo _).apply_symm_apply, ← mul_assoc, one_div_mul_cancel hr, one_mul,
        add_sub_cancel]) ((R.homeo _).apply_symm_apply p.2)
    continuous_toFun := by fun_prop
    continuous_invFun := by
      unfold SaddleCube.Realization.place
      fun_prop }

/-- One of the last links is a wall. -/
private theorem SaddleCube.Realization.exists_wall
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    (hr : 0 ≤ r) {g : ℝ × ℝ → ℝ} (hg : IsWallClock r g) (hv : v ∈ lastLinks N 5) :
    ∃ K : Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v)).datum r,
      K.place = R.place r v ∧ K.core = {x | |R.place r v x| ≤ r + 4 + 1 / 20} ∧
      (∃ c, ((R.bundle.stretch G).remodel c₀).IsPlace β (R.slice (pictures v)).datum r c
        (R.place r v) ∧ ∀ p ∈ K.map.source, (c.symm (K.map p)).2 = p.2) ∧
      ((R.frame.stretch G).remodel c₀).IsClock β (fun x => β x + g (β x, R.place r v x)) K.metric
        {x | |R.place r v x| ≤ r + 5} ∧ ∀ p, K.map p = R.placeHomeo v hr p := by
  obtain ⟨c, hc, hcp⟩ := R.exists_isPlace hβ hG c₀ hr hv
  have hs : IsSmoothFunction (X := Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) β := (hβ.contMDiff.comp ConeManifold.contMDiff_proj).comp
        (Remodel.diffeomorph c₀ _).contMDiff
  obtain ⟨w, hw, hwc, hwp, hwG⟩ := hc.exists_wall hs hg
  let m : OpenPartialHomeomorph (ℝ × (R.slice (pictures v)).Space)
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) :=
    (R.placeHomeo v hr).toOpenPartialHomeomorph.restrOpen w.map.source w.map.open_source
  have hm : m ≈ w.map := by
    refine ⟨univ_inter _, fun p hp => (R.placeHomeo v hr).eq_symm_apply.1 ?_⟩
    obtain ⟨h1, h2⟩ := hwp p hp.2
    have h3 : w.map p ∈ c.target := hc.subset_target (by
      have h3 := w.mem_target_iff.1 (w.map.map_source hp.2)
      rw [hw] at h3
      exact h3.le.trans (by linarith))
    have h4 := hcp _ (c.map_target h3)
    rw [c.right_inv h3, h2] at h4
    exact Prod.ext h1.symm ((R.homeo _).eq_symm_apply.2 h4.symm)
  refine ⟨{ w with
    map := m
    source_eq := hm.source_eq.trans w.source_eq
    isIdentification := w.isIdentification.of_eqOnSource hm
    isStraight_mul := hm.target_eq ▸ w.isStraight_mul
    place_map := fun hp => (congrArg w.place (hm.eqOn hp)).trans (w.place_map hp.2)
    mem_target_iff := hm.target_eq ▸ w.mem_target_iff
    target_subset := hm.target_eq ▸ w.target_subset }, hw, hwc, ⟨c, hc, fun p hp =>
      (congrArg (fun x => (c.symm x).2) (hm.eqOn hp)).trans (hwp p hp.2).2⟩, hwG, fun p => rfl⟩

omit hβ hG in
/-- **The walls of the last links** in the metric for which the clock `β` has the speed one. -/
theorem SaddleCube.Realization.exists_isClockCube (R : X.Realization 5)
    {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} (hs : X.AreSteps s) {β : ℝ × S3 → ℝ} (hβ : X.IsBaseClock β)
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    {G : R.frame.Stretch} (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 → G.toFun p =
      1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1) {r : ℝ} (hr : 0 ≤ r)
    {g : ℝ × ℝ → ℝ} (hg : IsWallClock r g) :
    ∃ K : ∀ v : lastLinks N 5,
        Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r,
      IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))
        (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K ∧
      ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
        ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2) := by
  choose K hK hKc hKp hKG hKm using fun v : lastLinks N 5 =>
    (R.withSteps hs).exists_wall hβ hG c₀ hr hg v.2
  have h {v u : lastLinks N 5} (hu : u < v) (x : ℝ × S3) :
      (K u).place x + 8 * (r + 4) ≤ (K v).place x := by
    rw [hK, hK]
    have := (R.withSteps hs).graph_add_two_le v u hu x.2
    simp only [SaddleCube.Realization.place]
    nlinarith
  have hc {v : lastLinks N 5} {x : ℝ × S3} (hx : x ∈ (K v).core) :
      |(K v).place x| ≤ r + 4 + 1 / 20 := by
    rw [hKc] at hx
    rw [hK]
    exact hx
  refine ⟨K, {
    isSmoothFunction := (hβ.contMDiff.comp ConeManifold.contMDiff_proj).comp
      (Remodel.diffeomorph c₀ _).contMDiff
    isWallClock := hg
    isLowerSet := fun v u hu hv i => (Fin.le_def.1 (hu i)).trans (hv i)
    le_one := fun hv => hv
    place_eq := hK
    exists_isPlace := hKp
    core_eq := hKc
    isClock := hKG
    areApart := fun v u hu => {
      disjoint_core := disjoint_left.2 fun x hx hx' => by
        linarith [h hu x, (abs_le.1 (hc hx)).2, (abs_le.1 (hc hx')).1]
      place_le := fun {x} _ => by linarith [h hu x]
      le_place := fun {x} _ => by linarith [h hu x]
      place_le_of_mem_core := fun {x} hx => by linarith [h hu x, (abs_le.1 (hc hx)).2]
      le_place_of_mem_core := fun {x} hx => by linarith [h hu x, (abs_le.1 (hc hx)).1] } }, hKm⟩

end FurtherProofs.SingularCube
