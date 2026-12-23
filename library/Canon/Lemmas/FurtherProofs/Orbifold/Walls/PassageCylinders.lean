/-
The part between two links of a cube consists of cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageTime

/-!
# The metrics between two links

Let the links of a cube be the walls of one clock.  For given times of the changes between two links
the metric on the part between their walls is that of the time `passageTime`: cylinders remain
cylinders, with this time.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.isClock_passageTime`: the metrics for other times of the
  changes are those of clocks.
* `FurtherProofs.Orbifold.IsClockCube.exists_isIdentification`: cylinders remain cylinders.
* `FurtherProofs.Orbifold.IsClockCube.exists_isIdentification_inl`,
  `FurtherProofs.Orbifold.IsClockCube.exists_isIdentification_inr`: the ends are cylinders.
* `FurtherProofs.Orbifold.IsClockCube.eventually_passageTime_eq`,
  `FurtherProofs.Orbifold.IsClockCube.exists_isIdentification_of_notMem`: far from the walls the
  time and the metric are the given ones.
-/

open scoped ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularCube
open InstantonKnot (Slab)

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {t θ : M → ℝ}

private theorem frameDeriv_eq_of_eventually (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ)
    {θ' : M → ℝ} {x : M} {c : ℝ} (h : ∀ᶠ y in 𝓝 x, θ' y = θ y + c) (i : Fin 4) :
    T.frameDeriv i θ' x = T.frameDeriv i θ x := by
  rw [T.frameDeriv_congr i h, T.frameDeriv_fun_add i (hθ.isDiffFunctionAt x)
    ((isSmoothFunction_const c).isDiffFunctionAt x), MetricFrame.frameDeriv_fun_const, add_zero]

/-- A metric is that of a clock if at each point it is that of some clock. -/
private theorem isClock_of_forall {M' : Type} [TopologicalSpace M']
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M'] {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4}
    {t' θ' : M' → ℝ} {G' : T'.Stretch} (h : ∀ x, (G'.toFun x = 1 ∧
      ∀ i, T'.frameDeriv i θ' x = T'.frameDeriv i t' x) ∨ ∃ (y : M) (θ : M → ℝ) (G : T.Stretch),
        T.IsClock t θ G {y} ∧ G'.toFun x = G.toFun y ∧
          (∀ i, T'.frameDeriv i t' x = T.frameDeriv i t y) ∧
            ∀ i, T'.frameDeriv i θ' x = T.frameDeriv i θ y) :
    T'.IsClock t' θ' G' univ := by
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_⟩
  · rcases h x with ⟨h1, h2⟩ | ⟨y, θ, G, h1, h2, h3, h4⟩
    · simp [h1, h2, ← Pi.zero_def]
    · simp only [h2, h3, h4]
      exact h1.toFun_eq rfl
  · rcases h x with ⟨h1, h2⟩ | ⟨y, θ, G, h1, h2, h3, h4⟩
    · exact .inl h2
    · simp only [h3, h4]
      exact h1.eq_or_pos rfl

variable {n m : ℕ} {F : QuaternionBundle T} {r : ℝ}
  {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))}
  {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {K : ∀ v : B, Wall F (S v).datum r} {v u : B} {L : Slab r}

namespace IsClockCube

variable (h : IsClockCube t g q K)
include h

private theorem continuous_place (w : B) : Continuous (q w) :=
  (h.isSmoothFunction_place w.2).continuous

private theorem lt_abs_of_notMem {w : B} {x : M} (hx : x ∉ (K w).core) :
    r + 4 + 1 / 20 < |q w x| := by
  rwa [h.core_eq, mem_ofPred_eq, not_le] at hx

/-- Off the wall and its end the place is large. -/
private theorem lt_place {w : B} {x : M} (hx : x ∉ (K w).core) (hw : -(r + 3) < q w x) :
    r + 4 + 1 / 20 < q w x :=
  (lt_abs.1 (h.lt_abs_of_notMem hx)).resolve_right fun h1 => by linarith

private theorem place_lt {w : B} {x : M} (hx : x ∉ (K w).core) (hw : q w x < r + 3) :
    q w x < -(r + 4 + 1 / 20) :=
  lt_neg_of_lt_neg ((lt_abs.1 (h.lt_abs_of_notMem hx)).resolve_left fun h1 => by linarith)

variable (hr : 0 ≤ r)
include hr

/-- Near the first and the last wall the other places are far from zero. -/
private theorem lt_abs_of_mem_core {x : M} (hx : x ∈ (K v).core ∨ x ∈ (K u).core) :
    ∀ w ∈ Finset.Ioo u.1 v.1, r + 4 + 1 / 20 < |q w x| := fun w hw => by
  have hw' := Finset.mem_Ioo.1 hw
  exact lt_abs.2 (hx.elim
    (fun hx => .inr (lt_neg_of_lt_neg (h.lt_of_mem_core hr (w' := ⟨w, h.mem_of_mem_Ioo hw⟩)
      hw'.2 hx)))
    fun hx => .inl (h.lt_of_mem_core_left hr (w := ⟨w, h.mem_of_mem_Ioo hw⟩) hw'.1 hx))

/-- Between both walls the time is that of the clock. -/
private theorem eventually_eq_cubeClock {x : M} (hv : r + 4 + 1 / 20 < q v x)
    (hu : q u x < -(r + 4 + 1 / 20)) : ∀ᶠ y in 𝓝 x, ∀ l : Times (changes v.1 u.1),
      passageTime t g f q r v u l y = cubeClock t f q v u l y := by
  filter_upwards [(h.continuous_place v).continuousAt.eventually_const_lt hv,
    (h.continuous_place u).continuousAt.eventually_lt_const hu] with y hy hy' l
  exact h.passageTime_eq_cubeClock hr hy.le hy'.le

/-- Off the cores of the walls in between the clock differs from the time by a constant. -/
private theorem eventually_cubeClock (hf : L.IsNeckClock g f) {x : M}
    (hx : ∀ w ∈ Finset.Ioo u.1 v.1, r + 4 + 1 / 20 < |q w x|) :
    ∀ᶠ y in 𝓝 x, ∀ l : Times (changes v.1 u.1), cubeClock t f q v u l y =
      t y + ∑ w ∈ Finset.Ioo u.1 v.1 with 0 < q w x,
        cutLength (changes v.1 w) (changes w u.1) l.1 := by
  have h1 : ∀ w ∈ Finset.Ioo u.1 v.1, ∀ᶠ y in 𝓝 x, ∀ l : Times (changes v.1 u.1),
      f (cutLength (changes v.1 w) (changes w u.1) l.1, t y, q w y) =
        if 0 < q w x then cutLength (changes v.1 w) (changes w u.1) l.1 else 0 := fun w hw => by
    have hq := h.continuous_place ⟨w, h.mem_of_mem_Ioo hw⟩
    rcases lt_abs.1 (hx w hw) with hx | hx
    · simp only [if_pos (show 0 < q w x by linarith)]
      exact (hq.continuousAt.eventually_const_lt hx).mono fun y hy l => hf.eq_length hy.le
    · simp only [if_neg (show ¬0 < q w x by linarith)]
      exact (hq.neg.continuousAt.eventually_const_lt hx).mono fun y hy l =>
        hf.eq_zero (le_neg_of_le_neg (le_of_lt hy))
  filter_upwards [(Finset.eventually_all _).2 h1] with y hy l
  exact congrArg (t y + ·) ((Finset.sum_congr rfl fun w hw => hy w hw l).trans
    (Finset.sum_filter _ _).symm)

variable (huv : u < v)
include huv

/-- The metric of both walls is that of their time. -/
private theorem isClock_wallTime {G : T.Stretch}
    (hGv : ∀ x ∈ (K v).core, G.toFun x = (K v).metric.toFun x)
    (hGu : ∀ x ∈ (K u).core, G.toFun x = (K u).metric.toFun x)
    (hG : ∀ x, x ∉ (K v).core → x ∉ (K u).core → G.toFun x = 1) :
    T.IsClock t (wallTime t g q r v u) G univ := by
  -- off the core of a wall its clock is constant
  have h1 (w : B) {x : M} (hx : r + 4 + 1 / 20 < |q w x|) :
      ∃ c, ∀ᶠ y in 𝓝 x, g (t y, q w y) = c := by
    rcases lt_abs.1 hx with hx | hx
    · exact ⟨_, ((h.continuous_place w).continuousAt.eventually_const_lt hx).mono fun y hy =>
        h.isWallClock.eq_length hy.le⟩
    · exact ⟨_, ((h.continuous_place w).neg.continuousAt.eventually_const_lt hx).mono fun y hy =>
        h.isWallClock.eq_zero (le_neg_of_le_neg (le_of_lt hy))⟩
  have h2 (w : B) {x : M} (hx : x ∈ (K w).core) :
      T.IsClock t (fun y => t y + g (t y, q w y)) (K w).metric {x} := by
    have h3 : |q w x| ≤ r + 5 := by
      rw [h.core_eq, mem_ofPred_eq] at hx
      linarith
    refine ⟨?_, ?_⟩
    · rintro _ rfl
      exact (h.isClock w).toFun_eq h3
    · rintro _ rfl
      exact (h.isClock w).eq_or_pos h3
  have h3 (w : B) : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun y => t y + g (t y, q w y) :=
    ContMDiff.add h.isSmoothFunction (h.isWallClock.contDiff.contMDiff.comp
      (h.isSmoothFunction.prodMk_space (h.isSmoothFunction_place w.2)))
  refine isClock_of_forall (T := T) (t := t) fun x => ?_
  by_cases hv : x ∈ (K v).core
  · obtain ⟨c, hc⟩ := h1 u (lt_abs.2 (.inr (lt_neg_of_lt_neg (h.lt_of_mem_core hr huv hv))))
    refine .inr ⟨x, _, _, h2 v hv, hGv x hv, fun _ => rfl, frameDeriv_eq_of_eventually
      (c := c - (2 * (r + 4) + 5 / 4)) (h3 v) ?_⟩
    filter_upwards [hc] with y hy
    rw [wallTime, hy]
    ring
  by_cases hu : x ∈ (K u).core
  · obtain ⟨c, hc⟩ := h1 v (lt_abs.2 (.inl (h.lt_of_mem_core_left hr huv hu)))
    refine .inr ⟨x, _, _, h2 u hu, hGu x hu, fun _ => rfl, frameDeriv_eq_of_eventually
      (c := c - (2 * (r + 4) + 5 / 4)) (h3 u) ?_⟩
    filter_upwards [hc] with y hy
    rw [wallTime, hy]
    ring
  · obtain ⟨c, hc⟩ := h1 v (h.lt_abs_of_notMem hv)
    obtain ⟨c', hc'⟩ := h1 u (h.lt_abs_of_notMem hu)
    refine .inl ⟨hG x hv hu, frameDeriv_eq_of_eventually (c := c - (2 * (r + 4) + 5 / 4) + c')
      h.isSmoothFunction ?_⟩
    filter_upwards [hc, hc'] with y hy hy'
    rw [wallTime, hy, hy']
    ring

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The part without its ends has the metric of the time of both walls. -/
private theorem exists_isClock (p : Passage (K v) (K u)) :
    ∃ (G : T.Stretch) (j : OpenPartialHomeomorph p.part M),
      T.IsClock t (wallTime t g q r v u) G univ ∧
      (∀ x, x ∉ (K v).core → x ∉ (K u).core → G.toFun x = 1) ∧
      (∀ x, x ∈ j.source ↔ -(r + 1) < q v x ∧ q u x < r + 1) ∧ (∀ x ∈ j.source, j x = x) ∧
        p.bundle.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j := by
  obtain ⟨G, j, hG, hG1, hjs, hj, hjF⟩ := p.isPiece.exists_isIdentification
  have hG1 : ∀ x, x ∉ (K v).core → x ∉ (K u).core → G.toFun x = 1 := fun x hx hx' =>
    hG1 x (Sum.rec (fun _ => hx) fun _ => hx')
  refine ⟨G, j, h.isClock_wallTime hr huv (hG (.inl ())) (hG (.inr ())) hG1, hG1, fun x => ?_, hj,
    hjF⟩
  rw [hjs]
  refine ⟨fun hx => ?_, fun hx => Sum.rec (fun _ => ?_) fun _ => ?_⟩
  · have h1 : -1 * (K v).place x < r + 1 := hx (.inl ())
    have h2 : 1 * (K u).place x < r + 1 := hx (.inr ())
    rw [h.place_eq] at h1 h2
    constructor <;> linarith
  · show -1 * (K v).place x < r + 1
    rw [h.place_eq]
    linarith [hx.1]
  · show 1 * (K u).place x < r + 1
    rw [h.place_eq]
    linarith [hx.2]

variable (hf : L.IsNeckClock g f) {p : Passage (K v) (K u)} {l : Times (changes v.1 u.1)}
  {Q : p.frame.Stretch} (hQ : p.HasClock t (cubeClock t f q v u l) Q)
include hf hQ

/-- The metrics of the passage are those of clocks, seen from the time without necks. -/
private theorem isClock_part :
    p.frame.IsClock (fun x => passageTime t g 0 q r v u 0 x)
      (fun x => passageTime t g f q r v u l x) Q univ := by
  obtain ⟨G, j, -, hG, hjs, hj, hjF⟩ := h.exists_isClock hr huv p
  obtain ⟨G', hG', hQG⟩ := hQ
  have hc : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) (cubeClock t f q v u l) :=
    (h.contMDiff_cubeClock hf).comp (contMDiff_const.prodMk contMDiff_id)
  have hsub (x : M) : passageTime t g 0 q r v u 0 x =
      passageTime t g f q r v u l x - (cubeClock t f q v u l x - t x) := by
    simp only [passageTime, cubeClock, Pi.zero_apply, Finset.sum_const_zero]
    ring
  refine isClock_of_forall (T := T) (t := t) fun x => ?_
  by_cases hx : ↑x ∈ (K v).core ∨ ↑x ∈ (K u).core
  · have h1 := h.lt_abs_of_mem_core hr hx
    refine .inl ⟨(hQG x).trans (hG'.toFun_eq_one (mem_univ _) (h.frameDeriv_cubeClock_eq hf h1 l)),
      fun i => (frameDeriv_eq_of_eventually (c := -∑ w ∈ Finset.Ioo u.1 v.1 with 0 < q w x,
        cutLength (changes v.1 w) (changes w u.1) l.1)
          (h.isSmoothFunction_passageTime l p hr hf) ?_ i).symm⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (h.eventually_cubeClock hr hf h1)] with y hy
    rw [hsub, hy]
    ring
  · rw [not_or] at hx
    have h1 := (h.mem_part_iff p).1 x.2
    have hv := h.lt_place hx.1 (neg_lt.1 h1.1)
    have hu := h.place_lt hx.2 h1.2
    have h3 := (h.eventually_eq_cubeClock (f := f) hr hv hu).mono fun y hy => hy l
    have hxj : x ∈ j.source := (hjs x).2 ⟨by linarith, by linarith⟩
    have h4 {θ θ' : M → ℝ} (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ)
        (h : ∀ᶠ y in 𝓝 (x : M), θ' y = θ y) (i : Fin 4) :
        p.frame.frameDeriv i (fun y : p.part => θ' y) x = T.frameDeriv i θ x := by
      have h5 : (fun y : p.part => θ' y) =ᶠ[𝓝 x] θ ∘ j := by
        filter_upwards [continuous_subtype_val.continuousAt.eventually h,
          j.open_source.mem_nhds hxj] with y hy hy'
        rw [hy, Function.comp_apply, hj y hy']
      rw [p.frame.frameDeriv_congr i h5, hjF.toIsIdentification.frameDeriv_comp hxj i
        (hθ.isDiffFunctionAt _), hj x hxj, frameDeriv_stretch, hG _ hx.1 hx.2]
      simp [Matrix.one_apply]
    refine .inr ⟨x, _, G', ⟨fun _ => hG'.toFun_eq (mem_univ _), fun _ =>
      hG'.eq_or_pos (mem_univ _)⟩, hQG x, h4 h.isSmoothFunction ?_, h4 hc h3⟩
    filter_upwards [h3] with y hy
    rw [hsub, hy]
    ring

/-- **One metric of the passage** is that of a clock for another one. -/
theorem isClock_passageTime {l' : Times (changes v.1 u.1)} {Q' : p.frame.Stretch}
    (hQ' : p.HasClock t (cubeClock t f q v u l') Q') :
    (p.frame.stretch Q).IsClock (fun x => passageTime t g f q r v u l x)
      (fun x => passageTime t g f q r v u l' x) (Q.relative Q') univ :=
  MetricFrame.IsClock.relative (h.isClock_part hr huv hf hQ) (h.isClock_part hr huv hf hQ')

section

variable {N : SliceDatum (𝓡 3)} {c : OpenPartialHomeomorph (ℝ × N.Slice) M}
  (hc : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle c)
  (htc : ∀ z ∈ c.source, t (c z) = z.1)
include hc htc

/-- On cylinders this time grows with the old one. -/
theorem deriv_passageTime_pos {z : ℝ × N.Slice} (hz : z ∈ c.source) (hv : -(r + 1) < q v (c z))
    (hu : q u (c z) < r + 1) :
    0 < deriv (fun s => passageTime t g f q r v u l (c (s, z.2))) z.1 := by
  have h1 : Filter.Tendsto (fun s => c (s, z.2)) (𝓝 z.1) (𝓝 (c z)) :=
    ContinuousAt.comp (f := fun s : ℝ => (s, z.2)) (c.continuousAt hz) (by fun_prop)
  by_cases hx : c z ∈ (K v).core ∨ c z ∈ (K u).core
  · obtain ⟨G, -, hG, -⟩ := h.exists_isClock hr huv p
    have h2 := hG.deriv_pos h.isSmoothFunction_wallTime hc htc hz (mem_univ _)
    rw [← deriv_add_const] at h2
    refine h2.trans_eq (Filter.EventuallyEq.deriv_eq ?_).symm
    filter_upwards [h1.eventually (h.eventually_cubeClock hr hf (h.lt_abs_of_mem_core hr hx)),
      h1.eventually ((h.continuous_place v).continuousAt.eventually_const_lt hv),
      h1.eventually ((h.continuous_place u).continuousAt.eventually_lt_const hu)] with s hs hv hu
    rw [passageTime_eq hv.le hu.le, hs, add_sub_cancel_left]
  · rw [not_or] at hx
    obtain ⟨G, hG, -⟩ := hQ
    have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) (cubeClock t f q v u l) :=
      (h.contMDiff_cubeClock hf).comp (contMDiff_const.prodMk contMDiff_id)
    refine (hG.deriv_pos h2 hc htc hz (mem_univ _)).trans_eq (Filter.EventuallyEq.deriv_eq ?_).symm
    exact h1.eventually ((h.eventually_eq_cubeClock hr (h.lt_place hx.1 (by linarith))
      (h.place_lt hx.2 (by linarith))).mono fun y hy => hy l)

/-- **The parts of cylinders** between both walls are cylinders for this time. -/
theorem exists_isIdentification {x : p.part} (hx : ↑x ∈ c.target) (hv : -(r + 1) < q v x)
    (hu : q u x < r + 1) :
    ∃ e : OpenPartialHomeomorph (ℝ × N.Slice) p.part, x ∈ e.target ∧
      (∀ y ∈ e.target, ↑y ∈ c.target ∧
        e.symm y = (passageTime t g f q r v u l y, (c.symm y).2)) ∧
      N.bundle.cylinder.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e := by
  obtain ⟨G, j, hG, -, hjs, hj, hjF⟩ := h.exists_isClock hr huv p
  obtain ⟨e, hxe, he, hes, hei⟩ := hG.exists_isIdentification_of_mem h.isSmoothFunction_wallTime hc
    htc isOpen_univ (mem_univ _) hx
  have hxj : x ∈ j.source := (hjs x).2 ⟨hv, hu⟩
  have hej : ∀ y ∈ (e.trans j.symm).target, -(r + 1) < q v y ∧ q u y < r + 1 ∧
      ↑y ∈ c.target ∧ (e.trans j.symm).symm y = (wallTime t g q r v u y, (c.symm y).2) := by
    intro y hy
    have h1 : ↑y ∈ e.target := hj y hy.1 ▸ hy.2
    have h2 := (hjs y).1 hy.1
    exact ⟨h2.1, h2.2, (he h1).2, (congrArg e.symm (hj y hy.1)).trans (hes y h1)⟩
  have hk : ∀ z ∈ (e.trans j.symm).source,
      passageTime t g 0 q r v u 0 ((e.trans j.symm) z : p.part) = z.1 := by
    intro z hz
    obtain ⟨h1, h2, -, h3⟩ := hej _ ((e.trans j.symm).map_source hz)
    rw [(e.trans j.symm).left_inv hz] at h3
    refine (passageTime_eq h1.le h2.le).trans (.trans ?_ (congrArg Prod.fst h3).symm)
    simp [cubeClock]
  obtain ⟨e', hxe', he', hes', hei'⟩ := (h.isClock_part hr huv hf hQ).exists_isIdentification_of_mem
    (h.isSmoothFunction_passageTime l p hr hf) (hei.trans hjF.symm) hk isOpen_univ (mem_univ x)
      ⟨hxj, show j x ∈ e.target from (hj x hxj).symm ▸ hxe⟩
  refine ⟨e', hxe', fun y hy => ?_, hei'⟩
  obtain ⟨-, -, h1, h2⟩ := hej y (he' hy).2
  exact ⟨h1, (hes' y hy).trans (Prod.ext rfl (Prod.ext_iff.1 h2).2)⟩

end

omit hQ in
/-- **Far from all walls** the time is that of the orbifold, up to a constant. -/
theorem eventually_passageTime_eq {x : M} (hxp : x ∈ p.part)
    (hx : ∀ w : B, u ≤ w → w ≤ v → x ∉ (K w).core) :
    ∀ᶠ y in 𝓝 x, ∀ l : Times (changes v.1 u.1), passageTime t g f q r v u l y =
      t y + ∑ w ∈ Finset.Ioo u.1 v.1 with 0 < q w x,
        cutLength (changes v.1 w) (changes w u.1) l.1 := by
  have h1 := (h.mem_part_iff p).1 hxp
  filter_upwards [h.eventually_eq_cubeClock hr (h.lt_place (hx v huv.le le_rfl) (neg_lt.1 h1.1))
      (h.place_lt (hx u le_rfl huv.le) h1.2),
    h.eventually_cubeClock hr hf fun w hw => h.lt_abs_of_notMem (hx ⟨w, h.mem_of_mem_Ioo hw⟩
      (Finset.mem_Ioo.1 hw).1.le (Finset.mem_Ioo.1 hw).2.le)] with y hy hy' l
  exact (hy l).trans (hy' l)

/-- **Far from all walls** the metric is the given one. -/
theorem exists_isIdentification_of_notMem {x : p.part}
    (hx : ∀ w : B, u ≤ w → w ≤ v → ↑x ∉ (K w).core) :
    ∃ e : OpenPartialHomeomorph M p.part, x ∈ e.target ∧ (∀ y ∈ e.source, (e y : M) = y) ∧
      F.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e := by
  obtain ⟨G, j, -, hG, hjs, hj, hjF⟩ := h.exists_isClock hr huv p
  obtain ⟨G', hG', hQG⟩ := hQ
  have hD : IsOpen {y | ∀ w : B, u ≤ w → w ≤ v → y ∉ (K w).core} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => (K w).isCompact_core.isClosed.isOpen_compl
  have h1 := (h.mem_part_iff p).1 x.2
  have hv := h.lt_place (hx v huv.le le_rfl) (neg_lt.1 h1.1)
  have hu := h.place_lt (hx u le_rfl huv.le) h1.2
  have hxj : x ∈ j.source := (hjs x).2 ⟨by linarith, by linarith⟩
  have hjs' {y : M} (hy : y ∈ j.target) : (j.symm y : M) = y :=
    (hj _ (j.map_target hy)).symm.trans (j.right_inv hy)
  refine ⟨(OpenPartialHomeomorph.ofSet _ hD).trans (j.symm.trans
    (.ofSet _ (hD.preimage continuous_subtype_val))), ⟨⟨hx, hxj⟩, ?_⟩, fun y hy => hjs' hy.2.1,
      (F.isIdentification_stretch hD fun y hy => hG y (hy v huv.le le_rfl)
        (hy u le_rfl huv.le)).trans (hjF.symm.trans (p.bundle.isIdentification_stretch _
          fun y hy => (hQG y).trans (hG'.toFun_eq_one (mem_univ _)
            (h.frameDeriv_cubeClock_eq hf (fun w hw => h.lt_abs_of_notMem
              (hy ⟨w, h.mem_of_mem_Ioo hw⟩ (Finset.mem_Ioo.1 hw).1.le
                (Finset.mem_Ioo.1 hw).2.le)) l))))⟩
  show j x ∈ {y | ∀ w : B, u ≤ w → w ≤ v → y ∉ (K w).core}
  rwa [hj x hxj]

omit huv in
/-- Near the first and the last wall the metric is always the same. -/
theorem toFun_eq_one_of_mem_core {x : p.part} (hx : ↑x ∈ (K v).core ∨ ↑x ∈ (K u).core) :
    Q.toFun x = 1 := by
  obtain ⟨G, hG, hQG⟩ := hQ
  exact (hQG x).trans (hG.toFun_eq_one (mem_univ _) fun i =>
    h.frameDeriv_cubeClock_eq hf (h.lt_abs_of_mem_core hr hx) l i)

omit huv in
/-- On the ends the metric does not depend on the times of the changes. -/
private theorem exists_isIdentification_end {N : SliceDatum (𝓡 3)} {ε : ℝ}
    (W : p.bundle.EndAt N ε) {c : ℝ}
    (hW : ∀ z ∈ W.map.source, passageTime t g f q r v u l (W.map z) = z.1 - c)
    (hW' : ∀ x ∈ W.map.target, ↑x ∈ (K v).core ∨ ↑x ∈ (K u).core) :
    ∃ e : OpenPartialHomeomorph (ℝ × N.Slice) p.part, e.target = W.map.target ∧
      (∀ y ∈ e.target, e.symm y = (passageTime t g f q r v u l y, (W.map.symm y).2)) ∧
      N.bundle.cylinder.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e := by
  refine ⟨((InstantonKnot.translate N.Slice c).trans W.map).trans (.ofSet _ W.map.open_target),
    ?_, fun y hy => ?_, ((N.bundle.toMetricBundle.isIdentification_translate c).trans
      W.isIdentification).trans (p.bundle.isIdentification_stretch W.map.open_target fun x hx =>
        h.toFun_eq_one_of_mem_core hr hf hQ (hW' x hx))⟩
  · ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy, mem_univ _⟩⟩
  · have h2 := hW _ (W.map.map_target hy.1)
    rw [W.map.right_inv hy.1] at h2
    exact Prod.ext (h2.trans (sub_eq_add_neg _ _)).symm rfl

/-- **On the first end** the metric is that of a cylinder for this time, -/
theorem exists_isIdentification_inl :
    ∃ e : OpenPartialHomeomorph (ℝ × (S v).Space) p.part,
      e.target = (p.ends.endAt (.inl ())).map.target ∧
      (∀ y ∈ e.target, e.symm y = (passageTime t g f q r v u l y,
        ((p.ends.endAt (.inl ())).map.symm y).2)) ∧
      (S v).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e :=
  h.exists_isIdentification_end hr hf hQ (p.ends.endAt (.inl ())) (c := 9 / 8) (fun z hz =>
    h.passageTime_inl p hr hf huv (by
      have h1 : 0 < -1 * z.1 := ((p.ends.endAt (.inl ())).mem_source_map z).1 hz
      linarith)) fun x hx => .inl (p.isPiece.mem_core (.inl ()) hr hx)

/-- and on the last end, too. -/
theorem exists_isIdentification_inr :
    ∃ e : OpenPartialHomeomorph (ℝ × (S u).Space) p.part,
      e.target = (p.ends.endAt (.inr ())).map.target ∧
      (∀ y ∈ e.target, e.symm y = (passageTime t g f q r v u l y,
        ((p.ends.endAt (.inr ())).map.symm y).2)) ∧
      (S u).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e :=
  h.exists_isIdentification_end hr hf hQ (p.ends.endAt (.inr ()))
    (c := -(17 / 8 + ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1))
    (fun z hz => (h.passageTime_inr p hr hf huv (by
      have h1 : 0 < 1 * z.1 := ((p.ends.endAt (.inr ())).mem_source_map z).1 hz
      linarith)).trans (by ring)) fun x hx => .inr (p.isPiece.mem_core (.inr ()) hr hx)

end IsClockCube

end FurtherProofs.Orbifold
