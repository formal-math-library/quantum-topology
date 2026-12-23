/-
Walls along graphs, and longer walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.GraphLine
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Walls along graphs

A part of a four-orbifold with a bundle may look like a cylinder.  Then the graphs of smooth
functions on the slice are walls.  The neighbourhood of a wall may have any length.

## Main results

* `FurtherProofs.Orbifold.exists_wall_graph`: graphs are walls where for another metric the part
  is a cylinder.
* `FurtherProofs.Orbifold.Wall.exists_longer`: longer walls.
* `FurtherProofs.Orbifold.exists_wall`: graphs are walls.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.InstantonKnot.Join (graphLine)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T} {N : SliceDatum J}

/-- The time runs `c` times as fast. -/
private theorem single_mul (c d : ℝ) (v : Fin 3 → ℝ) :
    (1 + (c - 1) • Matrix.single 0 0 1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (1 + Matrix.vecMulVec (Fin.cons (d - 1) v) (Pi.single 0 1 : Fin 4 → ℝ)) =
      1 + Matrix.vecMulVec (Fin.cons (c * d - 1) v) (Pi.single 0 1 : Fin 4 → ℝ) := by
  rw [Matrix.add_mul, one_mul, Matrix.smul_mul]
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_mul_apply_same, one_mul]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Fin.cons_zero, Matrix.one_apply,
      Pi.single_apply, smul_eq_mul, eq_comm (a := (0 : Fin 4))]
    split_ifs <;> ring
  · rw [Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ (Fin.succ_ne_zero i), smul_zero, add_zero]
    rfl

variable (N) in
omit [J.Boundaryless] in
/-- The change of the frames along the graph of the function zero. -/
theorem vecMulVec_frameDeriv_zero (b c : ℝ) (y : N.Slice) :
    Matrix.vecMulVec (Fin.cons (c - 1) fun i => b * N.frame.frameDeriv i (0 : C(N.Slice, ℝ)) y)
      (Pi.single 0 1 : Fin 4 → ℝ) = (c - 1) • Matrix.single 0 0 1 := by
  have h (i : Fin 3) : N.frame.frameDeriv i (0 : C(N.Slice, ℝ)) y = 0 :=
    N.frame.frameDeriv_fun_const i 0 y
  simp only [h, mul_zero]
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply, eq_comm]
  · simp [Matrix.vecMulVec_apply, (Fin.succ_ne_zero i).symm]

/-- **Graphs are walls** where for the metric `G` the bundle is a cylinder.  The neighbourhood of
the graph of `h` has the length `2 R + 8`. -/
theorem exists_wall_graph {G : T.Stretch} {j : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (hj : N.bundle.cylinder.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j)
    {h : C(N.Slice, ℝ)} (hh : IsSmoothFunction J h) {τ : M → ℝ} (hτ : Continuous τ)
    (hτj : ∀ p ∈ j.source, τ (j p) = p.1 - h p.2) {a : ℝ} (ha : 0 < a)
    (hjs : ∀ p, |p.1 - h p.2| < 2 * a → p ∈ j.source) (hjt : ∀ x, |τ x| < 2 * a → x ∈ j.target)
    {K : Set M} (hK : IsCompact K) (hGK : ∀ x ∉ K, G.toFun x = 1)
    (hτK : ∀ x, |τ x| ≤ 3 / 2 * a → x ∈ K) {R : ℝ} (hR : -4 < R)
    (hG : ∀ x, IsStraight (G.toFun x))
    (hs : ∀ p ∈ j.source, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c > 0, IsStraight ((1 + Matrix.vecMulVec
      (Fin.cons (c - 1) fun i => b * N.frame.frameDeriv i h p.2) (Pi.single 0 1)) *
        G.toFun (j p))) :
    ∃ w : Wall F N R, w.core = K ∧ (∀ x, w.place x = (R + 4) / a * τ x) ∧
      ∀ p, w.map p = j (h p.2 + a / (R + 4) * p.1, p.2) := by
  have hR' : 0 < R + 4 := by linarith
  have hε : 0 < a / (R + 4) := div_pos ha hR'
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N.Slice => χ ((p.1 - h p.2) / a) :=
    (χ.contDiff.comp (contDiff_id.div_const a)).contMDiff.comp
      (contMDiff_fst.sub (hh.comp contMDiff_snd))
  obtain ⟨G₁, hG₁⟩ := N.frame.exists_stretch_graph (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hh hε
  obtain ⟨G₀, hG₀⟩ := N.frame.exists_stretch_graph hφ (fun _ => χ.nonneg) (fun _ => χ.le_one) hh hε
  have hc : Continuous fun p : ℝ × N.Slice => |p.1 - h p.2| := by fun_prop
  have hU : IsOpen {p : ℝ × N.Slice | |p.1 - h p.2| < a} := isOpen_lt hc continuous_const
  set U := {p : ℝ × N.Slice | |p.1 - h p.2| < a}
  have h1 : N.bundle.cylinder.toMetricBundle.IsIdentification
      (N.bundle.cylinder.toMetricBundle.stretch G₁) _ :=
    N.bundle.toMetricBundle.isIdentification_graphLine hh hε fun p => (hG₁ p).trans
      (congrArg (1 + ·) (one_smul ℝ _))
  have h2 := (N.bundle.cylinder.toMetricBundle.isIdentification_ofSet hU).stretch (G := G₀)
    (G' := G₁) fun p hp => by
      have h2 : |(p.1 - h p.2) / a| ≤ 1 := by
        rw [abs_div, abs_of_pos ha]
        exact (div_lt_one ha).2 hp |>.le
      show G₀.toFun p = _
      rw [hG₀, hG₁, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2)]
  obtain ⟨G₂, hG₂, hG₂'⟩ := hj.toIsIdentification.exists_stretch G₀
    (isClosed_le (continuous_abs.comp hτ) (continuous_const (y := 3 / 2 * a)))
      (fun x hx => hjt x (lt_of_le_of_lt hx (by linarith))) fun p hp hp' => by
        have h3 : 3 / 2 ≤ |(p.1 - h p.2) / a| := by
          rw [abs_div, abs_of_pos ha, le_div_iff₀ ha, ← hτj p hp]
          exact (not_le.1 hp').le
        rw [hG₀, χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul, add_zero]
  let G' : T.Stretch := (⟨G₂.toFun, G₂.det_pos, G₂.contMDiffOn⟩ : T.Stretch) * G
  have h3 : G.relative G' = G₂ := MetricFrame.Stretch.ext (funext fun x => by
    show G₂.toFun x * G.toFun x * (G.toFun x)⁻¹ = G₂.toFun x
    exact Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos x).ne'.isUnit)
  have h4 := F.toMetricBundle.isIdentification_relative G G'
  rw [h3] at h4
  have h5 := h1.trans (h2.trans ((hj.stretch hG₂).trans h4))
  rw [OpenPartialHomeomorph.trans_refl] at h5
  -- the matrices are straight
  have h6 {p : ℝ × N.Slice} (hp : p ∈ j.source) {c : ℝ} (hc : 0 < c) :
      IsStraight ((1 + (c - 1) • Matrix.single 0 0 1) * G'.toFun (j p)) := by
    show IsStraight (_ * (G₂.toFun (j p) * G.toFun (j p)))
    set b := χ ((p.1 - h p.2) / a)
    have h6 : b • Matrix.vecMulVec (Fin.cons (a / (R + 4) - 1) fun i => N.frame.frameDeriv i h p.2)
        (Pi.single 0 1) = Matrix.vecMulVec (Fin.cons (1 + b * (a / (R + 4) - 1) - 1) fun i =>
          b * N.frame.frameDeriv i h p.2) (Pi.single 0 1 : Fin 4 → ℝ) := by
      rw [← Matrix.smul_vecMulVec, add_sub_cancel_left]
      exact congrArg (Matrix.vecMulVec · _) (funext (Fin.cases rfl fun _ => rfl))
    have h7 : 0 < 1 + b * (a / (R + 4) - 1) := by
      have h7 : 0 ≤ b := χ.nonneg
      have h8 : b ≤ 1 := χ.le_one
      rcases h8.eq_or_lt with h9 | h9
      · rw [h9]
        linarith
      · linarith [mul_nonneg h7 hε.le, mul_sub b (a / (R + 4)) 1]
    rw [← Matrix.mul_assoc, hG₂ p hp, hG₀, h6, single_mul]
    exact hs p hp b ⟨χ.nonneg, χ.le_one⟩ _ (mul_pos hc h7)
  have h7 {x : M} (hx : ¬|τ x| ≤ 3 / 2 * a) : G'.toFun x = G.toFun x := by
    show G₂.toFun x * G.toFun x = _
    rw [hG₂' x hx, one_mul]
  have h8 {x : M} : x ∈ ((graphLine h hε).toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.ofSet U hU).trans j)).target ↔ |τ x| < a := by
    have h8 {x : M} (hx : x ∈ j.target) : j.symm x ∈ U ↔ |τ x| < a := by
      show |(j.symm x).1 - h (j.symm x).2| < a ↔ _
      rw [← hτj _ (j.map_target hx), j.right_inv hx]
    exact ⟨fun hx => (h8 hx.1.1).1 hx.1.2, fun hx =>
      have hx' := hjt x (by linarith)
      ⟨⟨hx', (h8 hx').2 hx⟩, mem_univ _⟩⟩
  have h9 {p : ℝ × N.Slice} : graphLine h hε p ∈ U ↔ |p.1| < R + 4 := by
    show |h p.2 + a / (R + 4) * p.1 - h p.2| < a ↔ _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε, div_mul_eq_mul_div, div_lt_iff₀ hR',
      mul_lt_mul_iff_right₀ ha]
  refine ⟨{
    metric := G'
    core := K
    isCompact_core := hK
    metric_eq_one := fun {x} hx => (h7 fun h => hx (hτK x h)).trans (hGK x hx)
    isStraight := fun x => ?_
    map := _
    source_eq := ?_
    isIdentification := h5
    isStraight_mul := fun {c x} hc hx => ?_
    place := fun x => (R + 4) / a * τ x
    continuous_place := continuous_const.mul hτ
    place_map := fun {p} hp => ?_
    mem_target_iff := fun {x} => ?_
    target_subset := fun x hx => ?_ }, rfl, fun _ => rfl, fun _ => rfl⟩
  · by_cases hx : |τ x| ≤ 3 / 2 * a
    · have hx' := hjt x (hx.trans_lt (by linarith))
      have h8 := h6 (j.map_target hx') one_pos
      rwa [sub_self, zero_smul, add_zero, one_mul, j.right_inv hx'] at h8
    · exact h7 hx ▸ hG x
  · ext p
    refine ⟨fun hp => ⟨abs_lt.1 (h9.1 hp.2.1), mem_univ _⟩, fun hp => ?_⟩
    have h10 := h9.2 (abs_lt.2 hp.1)
    exact ⟨mem_univ _, h10, hjs _ (lt_trans h10 (by linarith))⟩
  · have hx' : x ∈ j.target := hx.1.1
    have h8 := h6 (j.map_target hx') hc
    rwa [j.right_inv hx'] at h8
  · refine (congrArg ((R + 4) / a * ·) (hτj _ hp.2.2)).trans ?_
    show (R + 4) / a * (h p.2 + a / (R + 4) * p.1 - h p.2) = p.1
    field_simp
    ring
  · rw [h8, abs_mul, abs_of_pos (div_pos hR' ha), div_mul_eq_mul_div, div_lt_iff₀ ha,
      mul_lt_mul_iff_right₀ hR']
  · exact hτK x ((h8.1 hx).le.trans (by linarith))

/-- **Longer walls** in a part of the neighbourhood of a wall. -/
theorem Wall.exists_longer {r : ℝ} (w : Wall F N r) (hr : -4 < r) {R : ℝ} (hR : -4 < R) :
    ∃ w' : Wall F N R, w'.core ⊆ w.core ∧
      (∀ x, w'.place x = 2 * (R + 4) / (r + 4) * w.place x) ∧
      ∀ p, w'.map p = w.map ((r + 4) / (2 * (R + 4)) * p.1, p.2) := by
  have hr' : 0 < r + 4 := by linarith
  have h1 (p : ℝ × N.Slice) (hp : |p.1 - 0| < 2 * ((r + 4) / 2)) : p ∈ w.map.source := by
    rw [sub_zero, mul_div_cancel₀ _ two_ne_zero] at hp
    exact w.source_eq ▸ ⟨abs_lt.1 hp, mem_univ _⟩
  obtain ⟨w', hw, hw', hm⟩ := exists_wall_graph (h := 0) w.isIdentification contMDiff_const
    w.continuous_place (fun p hp => (w.place_map hp).trans (sub_zero _).symm) (half_pos hr') h1
    (fun x hx => w.mem_target_iff.2 (by linarith)) w.isCompact_core (fun x => w.metric_eq_one)
    (fun x hx => w.target_subset (w.mem_target_iff.2 (by linarith))) hR w.isStraight
    fun p hp b _ c hc => by
      rw [vecMulVec_frameDeriv_zero]
      exact w.isStraight_mul hc (w.map.map_source hp)
  refine ⟨w', hw.le, fun x => (hw' x).trans ?_, fun p => (hm p).trans ?_⟩
  · field_simp
  · rw [div_div]
    exact congrArg (fun t => w.map (t, p.2)) (zero_add _)

/-- **Graphs are walls** where the metric and the bundle do not depend on the time.  Their
neighbourhoods may be thin. -/
theorem exists_wall {j : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (hj : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j) {h : N.Slice → ℝ}
    (hh : IsSmoothFunction J h) {τ : M → ℝ} (hτ : Continuous τ)
    (hτj : ∀ p ∈ j.source, τ (j p) = p.1 - h p.2) {d : ℝ} (hd : 0 < d)
    (hjs : ∀ p, |p.1 - h p.2| < 2 * d → p ∈ j.source) (hjt : ∀ x, |τ x| < 2 * d → x ∈ j.target) :
    ∃ w : Wall F N (d - 4), w.place = τ ∧ w.core ⊆ {x | |τ x| ≤ 3 / 2 * d} ∧
      ∀ p, w.map p = j (h p.2 + p.1, p.2) := by
  have h1 := hj.trans (F.toMetricBundle.isIdentification_stretch (G := (1 : T.Stretch))
    isOpen_univ fun _ _ => rfl)
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl, OpenPartialHomeomorph.trans_refl] at h1
  have h2 {p : ℝ × N.Slice} (hp : p ∈ Icc (-(3 / 2 * d)) (3 / 2 * d) ×ˢ univ) :
      (p.1 + h p.2, p.2) ∈ j.source := hjs _ (by
    rw [add_sub_cancel_right]
    exact (abs_le.2 hp.1).trans_lt (by linarith))
  have h3 : {x | |τ x| ≤ 3 / 2 * d} = (fun p : ℝ × N.Slice => j (p.1 + h p.2, p.2)) ''
      Icc (-(3 / 2 * d)) (3 / 2 * d) ×ˢ univ := by
    ext x
    constructor
    · intro (hx : |τ x| ≤ 3 / 2 * d)
      have hx' := hjt x (hx.trans_lt (by linarith))
      have h3 := hτj _ (j.map_target hx')
      rw [j.right_inv hx'] at h3
      refine ⟨(τ x, (j.symm x).2), ⟨abs_le.1 hx, mem_univ _⟩, ?_⟩
      show j (τ x + h (j.symm x).2, (j.symm x).2) = x
      rw [h3, sub_add_cancel]
      exact j.right_inv hx'
    · rintro ⟨p, hp, rfl⟩
      show |τ (j _)| ≤ 3 / 2 * d
      rw [hτj _ (h2 hp), add_sub_cancel_right]
      exact abs_le.2 hp.1
  have h4 : IsCompact {x | |τ x| ≤ 3 / 2 * d} :=
    h3 ▸ (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (j.continuousOn.comp (Continuous.continuousOn ((continuous_fst.add
        (hh.continuous.comp continuous_snd)).prodMk continuous_snd)) fun p hp => h2 hp)
  obtain ⟨w, hw, hw', hm⟩ := exists_wall_graph (h := ⟨h, hh.continuous⟩) h1 hh hτ hτj hd hjs hjt h4
    (fun _ _ => rfl) (fun _ hx => hx) (R := d - 4) (by linarith) (fun _ => .one)
      fun p hp b _ c hc => by
        rw [show (1 : T.Stretch).toFun (j p) = 1 from rfl, mul_one]
        refine isStraight_one_add_vecMulVec ?_
        rw [single_one_dotProduct, Fin.cons_zero]
        linarith
  refine ⟨w, funext fun x => (hw' x).trans ?_, hw.le, fun p => (hm p).trans ?_⟩
  · rw [sub_add_cancel, div_self hd.ne', one_mul]
  · rw [sub_add_cancel, div_self hd.ne', one_mul]
    rfl

end FurtherProofs.Orbifold
