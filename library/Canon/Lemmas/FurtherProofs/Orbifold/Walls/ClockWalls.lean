/-
Walls whose metric is that of another clock.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCylinders

/-!
# Clock walls

Let an orbifold be a cylinder near a hypersurface, and let a function, the place, be zero on the
hypersurface and grow with the time of the cylinder. For the metric of a clock that shows the place
the hypersurface is a wall.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsPlace F t N r c q`: hypersurfaces of cylinders.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPlace.exists_wall`: the wall.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsWallClock)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {r : ℝ}

/-- **A hypersurface of a cylinder** over the slice `N`: the place `q` is zero on it, and grows with
the time `t` of the cylinder near it. -/
structure QuaternionBundle.IsPlace (F : QuaternionBundle T) (t : M → ℝ) (N : SliceDatum J) (r : ℝ)
    (c : OpenPartialHomeomorph (ℝ × N.Slice) M) (q : M → ℝ) : Prop where
  isSmoothFunction : IsSmoothFunction I q
  isIdentification : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle c
  apply_eq {p : ℝ × N.Slice} : p ∈ c.source → t (c p) = p.1
  isCompact : IsCompact {x | |q x| ≤ r + 5}
  subset_target : {x | |q x| ≤ r + 5} ⊆ c.target
  mem_Icc {x : M} : |q x| ≤ r + 5 → t x ∈ Icc (-1 / 20 : ℝ) (21 / 20)
  deriv_pos {p : ℝ × N.Slice} : p ∈ c.source → |q (c p)| ≤ r + 5 →
    0 < deriv (fun s => q (c (s, p.2))) p.1
  /-- The place takes all values once. -/
  existsUnique (y : N.Slice) {a : ℝ} : |a| ≤ r + 5 → ∃! s, (s, y) ∈ c.source ∧ q (c (s, y)) = a

namespace QuaternionBundle.IsPlace

variable {t q : M → ℝ} {N : SliceDatum J} {c : OpenPartialHomeomorph (ℝ × N.Slice) M}
  (h : F.IsPlace t N r c q)
include h

/-- The place grows with the time. -/
private theorem strictMonoOn [T2Space M] (y : N.Slice) : StrictMonoOn (fun s => q (c (s, y)))
    {s | (s, y) ∈ c.source ∧ |q (c (s, y))| ≤ r + 5} := by
  have hq : Continuous q := h.isSmoothFunction.continuous
  have hK : IsClosed {x | |q x| ≤ r + 5} := isClosed_le hq.abs continuous_const
  -- the points over `y`
  let L : Set M := {x | |q x| ≤ r + 5} ∩ (fun x => (c.symm x).2) ⁻¹' {y}
  have hc : ContinuousOn c.symm {x | |q x| ≤ r + 5} := c.continuousOn_symm.mono h.subset_target
  have hL : IsCompact L := h.isCompact.of_isClosed_subset
    ((continuous_snd.comp_continuousOn hc).preimage_isClosed_of_isClosed hK isClosed_singleton)
    inter_subset_left
  have := isCompact_iff_compactSpace.1 hL
  have hc' (x : L) : ((c.symm x).1, y) ∈ c.source ∧ c ((c.symm x).1, y) = x := by
    have h1 : ((c.symm x).1, y) = c.symm x := Prod.ext rfl x.2.2.symm
    rw [h1]
    exact ⟨c.map_target (h.subset_target x.2.1), c.right_inv (h.subset_target x.2.1)⟩
  have hy {s : ℝ} (hs : (s, y) ∈ c.source) (hs' : |q (c (s, y))| ≤ r + 5) : c (s, y) ∈ L :=
    ⟨hs', congrArg Prod.snd (c.left_inv hs)⟩
  let f : L → Icc (-(r + 5)) (r + 5) := fun x => ⟨q x, abs_le.1 x.2.1⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x x' hx => Subtype.ext ?_, fun a => ?_⟩
    · have h1 := (h.existsUnique y x.2.1).unique ⟨(hc' x).1, congrArg q (hc' x).2⟩
        ⟨(hc' x').1, (congrArg q (hc' x').2).trans (congrArg Subtype.val hx).symm⟩
      rw [← (hc' x).2, ← (hc' x').2, h1]
    · obtain ⟨s, hs, hs'⟩ := (h.existsUnique y (abs_le.2 a.2)).exists
      exact ⟨⟨_, hy hs (hs' ▸ abs_le.2 a.2)⟩, Subtype.ext hs'⟩
  have hfc : Continuous (Equiv.ofBijective f hf) := (hq.comp continuous_subtype_val).subtype_mk _
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := -(r + 5)) (b := r + 5))
  have hLc : PreconnectedSpace L :=
    (Continuous.homeoOfEquivCompactToT2 hfc).symm.surjective.denseRange.preconnectedSpace
      (Continuous.homeoOfEquivCompactToT2 hfc).symm.continuous
  have hS : {s | (s, y) ∈ c.source ∧ |q (c (s, y))| ≤ r + 5} =
      range fun x : L => (c.symm x).1 := by
    ext s
    refine ⟨fun hs => ⟨⟨_, hy hs.1 hs.2⟩, congrArg Prod.fst (c.left_inv hs.1)⟩, ?_⟩
    rintro ⟨x, rfl⟩
    exact ⟨(hc' x).1, by rw [(hc' x).2]; exact x.2.1⟩
  refine strictMonoOn_of_deriv_pos ?_ (fun s hs => ?_) fun s hs => ?_
  · rw [hS, Real.convex_iff_isPreconnected]
    exact isPreconnected_range (continuous_fst.comp
      (hc.mono inter_subset_left).domRestrict)
  · exact (hq.continuousAt.comp (ContinuousAt.comp (f := fun s : ℝ => (s, y))
      (c.continuousAt hs.1) (by fun_prop))).continuousWithinAt
  · exact h.deriv_pos (interior_subset hs).1 (interior_subset hs).2

/-- Near the place the time is that of the cylinder. -/
theorem frameDeriv_time (ht : IsSmoothFunction I t) {x : M} (hx : |q x| ≤ r + 5)
    (i : Fin 4) : T.frameDeriv i t x = (Pi.single 0 1 : Fin 4 → ℝ) i := by
  have h1 := c.map_target (h.subset_target hx)
  have h2 := h.isIdentification.toIsIdentification.frameDeriv_comp h1 i (ht.isDiffFunctionAt _)
  rw [c.right_inv (h.subset_target hx)] at h2
  have h3 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N.Slice => p.1 := contMDiff_fst
  refine h2.symm.trans ((MetricFrame.frameDeriv_congr _ i (g := fun p : ℝ × N.Slice => p.1)
    ?_).trans (Fin.cases ?_ (fun i => ?_) i))
  · filter_upwards [c.open_source.mem_nhds h1] with p hp using h.apply_eq hp
  · refine (N.frame.frameDeriv_cylinder_zero (h3.isDiffFunctionAt _)).trans ?_
    simp
  · exact (N.frame.frameDeriv_cylinder_succ i (h3.isDiffFunctionAt _)).trans
      (N.frame.frameDeriv_fun_const i _ _)

/-- The place grows in the direction of the time. -/
theorem frameDeriv_place_pos {x : M} (hx : |q x| ≤ r + 5) : 0 < T.frameDeriv 0 q x := by
  have h1 := c.map_target (h.subset_target hx)
  have h0 := c.right_inv (h.subset_target hx)
  have hc := h.isIdentification.toIsIdentification
  have h2 := hc.frameDeriv_comp h1 0 (h.isSmoothFunction.isDiffFunctionAt _)
  have h3 : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod J) (q ∘ c) (c.symm x) :=
    ((hc.isSmoothFunctionAt_comp_iff h1).2 (h.isSmoothFunction.isSmoothFunctionAt _)).of_le
      (by simp)
  rw [h0, MetricFrame.frameDeriv_cylinder_zero _ h3] at h2
  exact (h.deriv_pos h1 (h0.symm ▸ hx)).trans_eq h2

/-- Near the place the clock goes forward. -/
private theorem frameDeriv_clock_pos {g : ℝ × ℝ → ℝ} (hg : IsWallClock r g)
    (hθ : IsSmoothFunction I fun x => t x + g (t x, q x)) {x : M} (hx : |q x| ≤ r + 5) :
    0 < T.frameDeriv 0 (fun x => t x + g (t x, q x)) x := by
  have h1 := c.map_target (h.subset_target hx)
  have h0 := c.right_inv (h.subset_target hx)
  have hc := h.isIdentification.toIsIdentification
  have h2 := hc.frameDeriv_comp h1 0 (hθ.isDiffFunctionAt _)
  rw [h0] at h2
  generalize c.symm x = p at h0 h1 h2
  obtain ⟨s, y⟩ := p
  have h3 : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod J) ((fun x => t x + g (t x, q x)) ∘ c) (s, y) :=
    ((hc.isSmoothFunctionAt_comp_iff h1).2 (hθ.isSmoothFunctionAt _)).of_le (by simp)
  have h4 : 0 < deriv (fun s => q (c (s, y))) s := h.deriv_pos h1 (h0 ▸ hx)
  have h5 := (hasDerivAt_id s).add ((hg.contDiff.differentiable (by simp)
    (s, q (c (s, y)))).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk
      (differentiableAt_of_deriv_ne_zero h4.ne').hasDerivAt))
  have h6 : ∀ᶠ s' in 𝓝 s, (s', y) ∈ c.source :=
    (Continuous.prodMk_left y).continuousAt (x := s) |>.eventually (c.open_source.mem_nhds h1)
  rw [← h2, MetricFrame.frameDeriv_cylinder_zero _ h3]
  refine (hg.pos ?_ (q (c (s, y))) one_pos h4).trans_eq
    (Eq.symm ((h5.congr_of_eventuallyEq ?_).deriv))
  · have h7 : t (c (s, y)) = s := h.apply_eq h1
    rw [← h7, h0]
    exact h.mem_Icc hx
  · filter_upwards [h6] with s' hs'
    have h7 : t (c (s', y)) = s' := h.apply_eq hs'
    simp [h7]

end QuaternionBundle.IsPlace

/-- Off the wall the clock is the time up to a constant. -/
private theorem frameDeriv_clock_eq {t q : M → ℝ} {g : ℝ × ℝ → ℝ} (hg : IsWallClock r g)
    (ht : IsSmoothFunction I t) (hq : Continuous q) {x : M} (hx : r + 4 + 1 / 20 < |q x|)
    (i : Fin 4) : T.frameDeriv i (fun x => t x + g (t x, q x)) x = T.frameDeriv i t x := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (fun x => t x + g (t x, q x)) =ᶠ[𝓝 x] fun x => t x + a := by
    rcases lt_abs.1 hx with h1 | h1
    · exact ⟨_, (hq.continuousAt.eventually_const_lt h1).mono fun y hy =>
        congrArg (t y + ·) (hg.eq_length hy.le)⟩
    · exact ⟨_, (hq.neg.continuousAt.eventually_const_lt h1).mono fun y hy =>
        congrArg (t y + ·) (hg.eq_zero (le_neg_of_le_neg (le_of_lt hy)))⟩
  have h1 : IsSmoothFunction I fun _ : M => a := contMDiff_const
  rw [T.frameDeriv_congr i ha, T.frameDeriv_fun_add i (ht.isDiffFunctionAt x)
    (h1.isDiffFunctionAt x), MetricFrame.frameDeriv_fun_const, add_zero]

/-- The times of a cylinder may run faster or slower where the frames change along the time. -/
private theorem isStraight_single_mul_line {a : Fin 4 → ℝ} (ha : 0 < 1 + a 0) {k : ℝ} (hk : 0 < k) :
    IsStraight ((1 + (k - 1) • Matrix.single 0 0 1) *
      (1 + Matrix.vecMulVec a (Pi.single 0 1) : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have h1 : (1 + (k - 1) • Matrix.single 0 0 1) *
      (1 + Matrix.vecMulVec a (Pi.single 0 1) : Matrix (Fin 4) (Fin 4) ℝ) =
        1 + Matrix.vecMulVec (a + Pi.single 0 ((k - 1) * (1 + a 0))) (Pi.single 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.single_apply]
    ring
  rw [h1]
  refine isStraight_one_add_vecMulVec ?_
  simp
  nlinarith [mul_pos hk ha]

variable [I.Boundaryless] [J.Boundaryless]

/-- **Clock walls.**  A hypersurface of a cylinder is a wall whose metric is that of a clock. -/
theorem QuaternionBundle.IsPlace.exists_wall [T2Space M] {t q : M → ℝ} (ht : IsSmoothFunction I t)
    {N : SliceDatum J} {c : OpenPartialHomeomorph (ℝ × N.Slice) M} (h : F.IsPlace t N r c q)
    {g : ℝ × ℝ → ℝ} (hg : IsWallClock r g) :
    ∃ w : Wall F N r, w.place = q ∧ w.core = {x | |q x| ≤ r + 4 + 1 / 20} ∧
      (∀ p ∈ w.map.source, q (w.map p) = p.1 ∧ (c.symm (w.map p)).2 = p.2) ∧
      T.IsClock t (fun x => t x + g (t x, q x)) w.metric {x | |q x| ≤ r + 5} := by
  have hq : Continuous q := h.isSmoothFunction.continuous
  have hθ : IsSmoothFunction I fun x => t x + g (t x, q x) :=
    ContMDiff.add ht (hg.contDiff.contMDiff.comp (ht.prodMk_space h.isSmoothFunction))
  have hS {x : M} (hx : |q x| ≤ r + 5) :
      ∑ i, T.frameDeriv i t x * T.frameDeriv i (fun x => t x + g (t x, q x)) x =
        T.frameDeriv 0 (fun x => t x + g (t x, q x)) x := by
    simp [h.frameDeriv_time ht hx, Pi.single_apply]
  -- the metric
  obtain ⟨G, -, hG⟩ := T.exists_isClock ht (Λ := ℝ) (θ := fun _ x => t x + g (t x, q x))
    (ContMDiff.comp hθ contMDiff_snd) fun l x => by
      rcases lt_or_ge (r + 4 + 1 / 20) |q x| with hx | hx
      · refine .inl ?_
        filter_upwards [(isOpen_lt continuous_const (hq.comp continuous_snd).abs).mem_nhds
          (show (l, x) ∈ {z : ℝ × M | r + 4 + 1 / 20 < |q z.2|} from hx)] with z hz i
            using frameDeriv_clock_eq hg ht hq hz i
      · have hx : |q x| ≤ r + 5 := hx.trans (by linarith)
        exact .inr ((h.frameDeriv_clock_pos hg hθ hx).trans_eq (hS hx).symm)
  have h1 {x : M} (hx : |q x| < r + 4) : t x + g (t x, q x) = q x + (r + 4 + 9 / 8) :=
    hg.add_eq hx.le
  have hU : IsOpen {x | |q x| < r + 4} := isOpen_lt hq.abs continuous_const
  have hU' {x : M} (hx : |q x| < r + 4) : |q x| ≤ r + 5 := hx.le.trans (by linarith)
  have hGU {U : Set M} : T.IsClock t (fun x => t x + g (t x, q x)) (G 0) U :=
    ⟨fun _ => (hG 0).toFun_eq (mem_univ _), fun _ => (hG 0).eq_or_pos (mem_univ _)⟩
  -- the cylinder
  obtain ⟨e, he, hes, hei⟩ := (hGU (U := {x | |q x| < r + 4})).exists_isIdentification hU hθ
    (P := N.bundle.toMetricBundle) (F := F.toMetricBundle) (c := c) h.isIdentification
    (fun p hp => h.apply_eq hp) (fun x hx => h.subset_target (hU' hx))
    fun s s' y hs hs' hx hx' hss => by
      rw [h1 hx, h1 hx']
      exact add_lt_add_left (h.strictMonoOn y ⟨hs, hU' hx⟩ ⟨hs', hU' hx'⟩ hss) _
  have hmap {p : ℝ × N.Slice} (hp : (p.1 + (r + 4 + 9 / 8), p.2) ∈ e.source) :
      q (e (p.1 + (r + 4 + 9 / 8), p.2)) = p.1 ∧
        (c.symm (e (p.1 + (r + 4 + 9 / 8), p.2))).2 = p.2 := by
    have h2 : |q (e (p.1 + (r + 4 + 9 / 8), p.2))| < r + 4 := he.subset (e.map_source hp)
    have h3 := (e.left_inv hp).symm.trans (hes _ h2)
    rw [h1 h2] at h3
    exact ⟨(add_right_cancel (congrArg Prod.fst h3)).symm, (congrArg Prod.snd h3).symm⟩
  have hsrc (p : ℝ × N.Slice) : (p.1 + (r + 4 + 9 / 8), p.2) ∈ e.source ↔ |p.1| < r + 4 := by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have h2 : |q (e (p.1 + (r + 4 + 9 / 8), p.2))| < r + 4 := he.subset (e.map_source hp)
      rwa [(hmap hp).1] at h2
    · obtain ⟨s, hs, hs'⟩ := (h.existsUnique p.2 (hp.le.trans (by linarith))).exists
      rw [← hs'] at hp ⊢
      have h3 := hes _ hp
      rw [h1 hp, c.left_inv hs] at h3
      exact h3 ▸ e.map_target (he.symm.subset hp)
  have hline {x : M} (hx : |q x| ≤ r + 5) : ∃ a : Fin 4 → ℝ, 0 < 1 + a 0 ∧
      (G 0).toFun x = 1 + Matrix.vecMulVec a (Pi.single 0 1) := by
    have h2 := h.frameDeriv_clock_pos hg hθ hx
    have h3 := (hG 0).toFun_eq (mem_univ x)
    rw [hS hx, ← Matrix.smul_vecMulVec] at h3
    simp only [h.frameDeriv_time ht hx] at h3
    refine ⟨_, ?_, h3⟩
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_sub, inv_mul_cancel₀ h2.ne', mul_one,
      add_sub_cancel]
    exact inv_pos.2 h2
  have hcore {x : M} (hx : |q x| ≤ r + 4 + 1 / 20) : |q x| ≤ r + 5 := hx.trans (by linarith)
  have h1' {x : M} (hx : r + 4 + 1 / 20 < |q x|) : (G 0).toFun x = 1 :=
    (hG 0).toFun_eq_one (mem_univ x) (frameDeriv_clock_eq hg ht hq hx)
  have htar {x : M} : x ∈ ((InstantonKnot.translate N.Slice (r + 4 + 9 / 8)).trans e).target ↔
      |q x| < r + 4 := by
    rw [OpenPartialHomeomorph.trans_target, he]
    exact and_iff_left (mem_univ _)
  refine ⟨⟨G 0, {x | |q x| ≤ r + 4 + 1 / 20}, h.isCompact.of_isClosed_subset
    (isClosed_le hq.abs continuous_const) fun x hx => hcore hx,
    fun hx => h1' (not_le.1 hx), fun x => ?_, (InstantonKnot.translate _ (r + 4 + 9 / 8)).trans e,
    ?_, (N.bundle.toMetricBundle.isIdentification_translate _).trans hei, fun hk hx => ?_, q, hq,
    fun hp => ?_, htar, fun x hx => ?_⟩, rfl, rfl, fun p hp => ?_, hGU⟩
  · rcases le_or_gt |q x| (r + 4 + 1 / 20) with hx | hx
    · obtain ⟨a, ha, hGa⟩ := hline (hcore hx)
      rw [hGa]
      exact isStraight_one_add_vecMulVec (by simpa using ha)
    · rw [h1' hx]
      exact .one
  · ext p
    exact (and_iff_right (mem_univ _)).trans ((hsrc p).trans (abs_lt.trans
      (and_iff_left (mem_univ p.2)).symm))
  · obtain ⟨a, ha, hGa⟩ := hline (hU' (htar.1 hx))
    rw [hGa]
    exact isStraight_single_mul_line ha hk
  · exact (hmap hp.2).1
  · exact (htar.1 hx).le.trans (by linarith)
  · exact hmap hp.2

end FurtherProofs.Orbifold
