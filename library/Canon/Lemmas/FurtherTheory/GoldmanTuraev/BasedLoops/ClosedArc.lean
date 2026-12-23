/-
Arcs of a disc closed up outside it, among one more ray.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcWords
import Canon.Lemmas.GoldmanTuraev.Geometry.ZeroCount

/-!
# Arcs closed up outside a disc

An arc of a disc between points of its boundary is closed up outside the disc by an arc that
passes once over a further point.  Among the rays and one more at this point, the closed curve has
the crossings of the arc and one more, which separates the end of the arc from its start.

## Main definitions and results

* `FurtherTheory.GoldmanTuraev.ClosedUp`: the closed curves.
* `FurtherTheory.GoldmanTuraev.addRay`: one more ray.
* `FurtherTheory.GoldmanTuraev.ClosedUp.exists_crossings`: the crossings.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ}

/-- Rays with one more on the right. -/
def addRay (R : Rays n) (F : EuclideanSpace ℝ (Fin 2)) (h : ∀ k, R.foot k 0 < F 0) :
    Rays (n + 1) where
  foot := Fin.snoc R.foot F
  base := !₂[0, min (R.base 1) (F 1 - 1)]
  strictMono i j hij := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
    induction j using Fin.lastCases with
    | last => simpa using h i
    | cast j => simpa using R.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)
  below i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [R.below i]

/-- A closed curve that continues an arc of a disc outside the disc and passes there over a point,
the foot, once. -/
structure ClosedUp (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (X V : ℝ → EuclideanSpace ℝ (Fin 2)) where
  /-- The curve. -/
  pos : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Its velocity. -/
  vel : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The point. -/
  foot : EuclideanSpace ℝ (Fin 2)
  /-- The parameter at which the curve is straight above the point. -/
  top : ℝ
  hasDerivAt : ∀ t, HasDerivAt pos (vel t) t
  continuous_vel : Continuous vel
  periodic : Function.Periodic pos (2 * π)
  eq_arc : ∀ t ∈ Icc (0 : ℝ) 1, pos t = X t ∧ vel t = V t
  injOn : InjOn pos (Icc 1 (2 * π))
  notMem_disc : ∀ t ∈ Ioo 1 (2 * π), pos t ∉ Metric.closedBall c ρ
  vel_ne_zero : ∀ t ∈ Icc 1 (2 * π), vel t ≠ 0
  le_fst : ∀ t ∈ Icc 1 (2 * π), X 1 0 ≤ pos t 0
  foot_notMem_disc : foot ∉ Metric.closedBall c ρ
  lt_foot_snd : c 1 < foot 1
  lt_foot_fst : X 1 0 < foot 0
  top_mem : top ∈ Ioo 1 (2 * π)
  top_fst : pos top 0 = foot 0
  lt_top : foot 1 < pos top 1
  vel_top : 0 < vel top 0
  eq_top : ∀ t ∈ Icc 1 (2 * π), pos t 0 = foot 0 → t = top
  exists_angle : ∃ ψ, IsAngleOn ψ vel (Icc 1 (2 * π)) ∧ ψ (2 * π) - ψ 1 = -π

section addRay

variable {R : Rays n} {F : EuclideanSpace ℝ (Fin 2)} {h : ∀ k, R.foot k 0 < F 0}
  {p : EuclideanSpace ℝ (Fin 2)}

theorem foot_addRay_castSucc (k : Fin n) : (addRay R F h).foot k.castSucc = R.foot k :=
  Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin 2)) _ _ _

theorem foot_addRay_last : (addRay R F h).foot (Fin.last n) = F :=
  Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin 2)) _ _

theorem mem_slit_addRay : p ∈ (addRay R F h).slit ↔ p ∈ R.slit ∧ (p 0 = F 0 → p 1 < F 1) := by
  simp only [Rays.slit, mem_ofPred_eq, Fin.forall_fin_succ', foot_addRay_castSucc,
    foot_addRay_last]

theorem mem_space_addRay : p ∈ (addRay R F h).space ↔ p ∈ R.space ∧ p ≠ F := by
  simp only [Rays.space, mem_compl_iff, mem_range, not_exists, Fin.forall_fin_succ',
    foot_addRay_castSucc, foot_addRay_last, ne_comm (a := p)]

end addRay

variable {R : Rays n} {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} {X V : ℝ → EuclideanSpace ℝ (Fin 2)}

namespace ClosedUp

variable (Y : ClosedUp c ρ X V)

theorem periodic_vel : Function.Periodic Y.vel (2 * π) := fun t => by
  have h := (HasDerivAt.scomp t (Y.hasDerivAt (t + 2 * π))
    ((hasDerivAt_id t).add_const (2 * π))).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (Y.periodic u).symm)
  simpa using h.unique (Y.hasDerivAt t)

/-- A point of the disc straight above or below the foot is below it. -/
theorem lt_foot {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.closedBall c ρ)
    (h : p 0 = Y.foot 0) : p 1 < Y.foot 1 := by
  by_contra! hlt
  refine Y.foot_notMem_disc (Metric.mem_closedBall.2 (le_trans ?_ (Metric.mem_closedBall.1 hp)))
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, h]
  have := Y.lt_foot_snd
  nlinarith

/-- Every parameter is that of the arc or of the rest in the standard period. -/
theorem exists_param (t : ℝ) : ∃ s ∈ Ico 0 (2 * π), Circle.exp s = Circle.exp t ∧
    Y.pos s = Y.pos t ∧ Y.vel s = Y.vel t := by
  refine ⟨toIcoMod Real.two_pi_pos 0 t, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, ?_⟩
  rw [toIcoMod]
  exact ⟨Circle.periodic_exp.sub_zsmul_eq _, Y.periodic.sub_zsmul_eq _,
    Y.periodic_vel.sub_zsmul_eq _⟩

variable (hsp : ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ R.space ∩ Metric.closedBall c ρ)
  (hne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0)
  (hreg : ∀ t ∈ Icc (0 : ℝ) 1, X t ∉ R.slit → V t 0 ≠ 0)
  (hfoot : ∀ k, R.foot k ∈ Metric.closedBall c ρ ∧ R.foot k 0 < X 1 0)

include hfoot in
theorem mem_slit_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 1 (2 * π)) : Y.pos t ∈ R.slit := fun k hk =>
  absurd ((hfoot k).2.trans_le (Y.le_fst t ht)) hk.not_gt

/-- The closed curve among the rays and one at its foot. -/
def rayCurve : RayCurve (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst) where
  pos := Y.pos
  vel := Y.vel
  hasDerivAt := Y.hasDerivAt
  continuous_vel := Y.continuous_vel
  periodic := Y.periodic
  mem_space t := by
    obtain ⟨s, hs, -, hp, -⟩ := Y.exists_param t
    rw [← hp, mem_space_addRay]
    rcases le_or_gt s 1 with h | h
    · rw [(Y.eq_arc s ⟨hs.1, h⟩).1]
      obtain ⟨h1, h2⟩ := hsp s ⟨hs.1, h⟩
      exact ⟨h1, fun e => Y.foot_notMem_disc (e ▸ h2)⟩
    · refine ⟨R.slit_subset_space (Y.mem_slit_of_mem_Icc hfoot ⟨h.le, hs.2.le⟩), fun e => ?_⟩
      have := Y.eq_top s ⟨h.le, hs.2.le⟩ (by rw [e])
      exact Y.lt_top.ne' (by rw [← this, e])
  vel_ne_zero t := by
    obtain ⟨s, hs, -, -, hv⟩ := Y.exists_param t
    rw [← hv]
    rcases le_or_gt s 1 with h | h
    · rw [(Y.eq_arc s ⟨hs.1, h⟩).2]
      exact hne s ⟨hs.1, h⟩
    · exact Y.vel_ne_zero s ⟨h.le, hs.2.le⟩
  vel_fst_ne_zero t := by
    obtain ⟨s, hs, -, hp, hv⟩ := Y.exists_param t
    rw [← hp, ← hv, mem_slit_addRay]
    rcases le_or_gt s 1 with h | h
    · rw [(Y.eq_arc s ⟨hs.1, h⟩).1, (Y.eq_arc s ⟨hs.1, h⟩).2]
      exact fun hn => hreg s ⟨hs.1, h⟩ fun hX => hn ⟨hX, Y.lt_foot (hsp s ⟨hs.1, h⟩).2⟩
    · intro hn
      have h0 : Y.pos s 0 = Y.foot 0 := by
        by_contra h0
        exact hn ⟨Y.mem_slit_of_mem_Icc hfoot ⟨h.le, hs.2.le⟩, fun e => absurd e h0⟩
      rw [Y.eq_top s ⟨h.le, hs.2.le⟩ h0]
      exact Y.vel_top.ne'

/-- The crossings counted from another one. -/
def shiftCrossings {Z : RayCurve R} {k : ℕ} (d : Z.Crossings k) (j : ℤ) : Z.Crossings k where
  time i := d.time (i + j)
  letter i := d.letter (i + j)
  pos_length := d.pos_length
  strictMono _ _ h := d.strictMono (by omega)
  time_add i := by rw [add_right_comm, d.time_add]
  letter_add i := by rw [add_right_comm, d.letter_add]
  crossesAt _ := d.crossesAt _
  vel_sign _ := d.vel_sign _
  mem_slit t ht := d.mem_slit t fun ⟨i, hi⟩ => ht ⟨i - j, by simp [hi]⟩

/-- Outside the arc the closed curve meets the rays only above the foot. -/
theorem eq_top_of_notMem_slit {t : ℝ} (ht : t ∈ Icc 1 (2 * π))
    (h : (Y.rayCurve hsp hne hreg hfoot).pos t ∉
      (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst).slit) : t = Y.top := by
  refine Y.eq_top t ht ?_
  by_contra h0
  exact h (mem_slit_addRay.2 ⟨Y.mem_slit_of_mem_Icc hfoot ht, fun e => absurd e h0⟩)

/-- The crossings of the closed curve are those of the arc and the one above the foot. -/
theorem exists_crossings : ∃ (w : List (Letter n)) (a : ArcCrossings R X w) (m : ℕ)
    (_ : w.length = m) (d : (Y.rayCurve hsp hne hreg hfoot).Crossings (m + 1)),
    d.time (-1) = Y.top - 2 * π ∧ d.letter m = (Fin.last n, true) ∧
      ∀ i (hi : i < w.length), d.time i = a.time (i + 1) ∧
        d.letter i = (w[i].1.castSucc, w[i].2) := by
  set C := Y.rayCurve hsp hne hreg hfoot with hC
  have htop : C.pos Y.top ∉ (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst).slit :=
    fun h => ((mem_slit_addRay.1 h).2 Y.top_fst).not_gt Y.lt_top
  obtain ⟨k, ⟨d₀⟩⟩ := C.forall_mem_slit_or_exists_crossings.resolve_left fun h => htop (h _)
  obtain ⟨i₀, hi₀⟩ : Y.top ∈ range d₀.time := by_contra fun hn => htop (d₀.mem_slit _ hn)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := d₀.pos_length; omega⟩
  set d := shiftCrossings d₀ (i₀ - m) with hd
  have hm : d.time m = Y.top := by simp [hd, shiftCrossings, hi₀]
  have hm' : d.time (-1) = Y.top - 2 * π := by
    have := d.time_add (-1)
    rw [show (-1 : ℤ) + (m + 1 : ℕ) = m by push_cast; ring, hm] at this
    linarith
  have hgap : ∀ i : ℤ, -1 < i → i < m → d.time i ∈ Ioo (0 : ℝ) 1 := fun i h0 h1 => by
    have h2 := d.strictMono h0
    have h3 := d.strictMono h1
    have h4 := d.notMem_slit i
    have h5 := Y.top_mem
    rw [hm'] at h2
    rw [hm] at h3
    constructor
    · by_contra! h6
      refine h2.ne ?_
      rw [← Y.eq_top_of_notMem_slit hsp hne hreg hfoot (t := d.time i + 2 * π)
        ⟨by linarith [h5.1], by linarith⟩ (by rwa [← hC, C.periodic])]
      ring
    · by_contra! h6
      exact h3.ne (Y.eq_top_of_notMem_slit hsp hne hreg hfoot ⟨h6, by linarith [h5.2]⟩ h4)
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, C.pos t = X t := fun t ht => (Y.eq_arc t ht).1
  have hlast : d.letter m = (Fin.last n, true) := by
    have h1 := (d.crossesAt m).1
    have h2 := d.vel_sign m
    rw [hm] at h1 h2
    have h3 : (d.letter m).1 = Fin.last n :=
      (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst).strictMono.injective (by
        simp only
        rw [← h1, foot_addRay_last]
        exact Y.top_fst)
    refine Prod.ext h3 ?_
    have h4 : 0 < C.vel Y.top 0 := Y.vel_top
    by_contra h5
    rw [if_neg h5] at h2
    linarith
  have hletter : ∀ i : Fin m, ∃ k : Fin n, k.castSucc = (d.letter i).1 := fun i => by
    have h1 := hgap i (by omega) (by exact_mod_cast i.isLt)
    have h2 := d.crossesAt i
    refine Fin.exists_castSucc_eq.2 fun h3 => ?_
    have h4 := Y.lt_foot (hsp _ (Ioo_subset_Icc_self h1)).2
    rw [← harc _ (Ioo_subset_Icc_self h1), h2.1, h3, foot_addRay_last] at h4
    have h5 := h2.2.1
    rw [h3, foot_addRay_last] at h5
    exact (h4 rfl).not_gt h5
  choose κ hκ using hletter
  set w : List (Letter n) := List.ofFn fun i : Fin m => (κ i, (d.letter i).2) with hw
  have hlen : w.length = m := List.length_ofFn
  have hwi : ∀ i (hi : i < w.length), d.letter i = (w[i].1.castSucc, w[i].2) := fun i hi => by
    simp only [hw, List.getElem_ofFn, hκ]
  let time : ℕ → ℝ
    | 0 => 0
    | i + 1 => if i < m then d.time i else i + 1 - m
  have htime : ∀ i, i < m → time (i + 1) = d.time i := fun i h => if_pos h
  have htime' : ∀ i, ¬i < m → time (i + 1) = i + 1 - m := fun i h => if_neg h
  refine ⟨w, {
    time := time
    strictMono := strictMono_nat_of_lt_succ fun i => ?_
    time_zero := rfl
    time_last := by rw [hlen, htime' m (lt_irrefl m)]; ring
    crossesAt := fun i hi => ?_
    mem_slit := fun t ht hne => ?_ }, m, hlen, d, hm', hlast, fun i hi =>
      ⟨(htime i (hlen ▸ hi)).symm, hwi i hi⟩⟩
  · cases i with
    | zero =>
      by_cases h : 0 < m
      · rw [htime 0 h]
        exact (hgap 0 (by omega) (by exact_mod_cast h)).1
      · rw [htime' 0 h, show m = 0 by omega]
        norm_num [time]
    | succ i =>
      by_cases h : i + 1 < m
      · rw [htime i (by omega), htime (i + 1) h]
        exact d.strictMono (by push_cast; omega)
      · rw [htime' (i + 1) h]
        by_cases h' : i < m
        · have hki : (m : ℝ) = i + 1 := by exact_mod_cast (show m = i + 1 by omega)
          rw [htime i h']
          push_cast
          linarith [(hgap i (by omega) (by exact_mod_cast h')).2]
        · rw [htime' i h']
          push_cast
          linarith
  · rw [hlen] at hi
    have h1 := hgap i (by omega) (by exact_mod_cast hi)
    have h2 := d.crossesAt i
    rw [hwi i (hlen.symm ▸ hi)] at h2
    rw [htime i hi]
    simp only [Rays.CrossesAt, foot_addRay_castSucc, harc _ (Ioo_subset_Icc_self h1)] at h2
    refine ⟨h2.1, h2.2.1, ?_⟩
    filter_upwards [h2.2.2, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h1.1 h1.2)] with τ hτ hτ'
    rwa [harc τ (Ioo_subset_Icc_self hτ')] at hτ
  · by_contra hns
    obtain ⟨i, hi⟩ : t ∈ range d.time := by
      by_contra hn
      have := (mem_slit_addRay.1 (d.mem_slit t hn)).1
      rw [harc t ht] at this
      exact hns this
    have h5 := Y.top_mem
    have h1 : -1 < i := d.strictMono.lt_iff_lt.1 (by rw [hm', hi]; linarith [ht.1, h5.2])
    have h2 : i < m := d.strictMono.lt_iff_lt.1 (by rw [hm, hi]; linarith [ht.2, h5.1])
    refine hne i.toNat (by omega) ?_
    rw [htime _ (by omega), ← hi, Int.toNat_of_nonneg (by omega)]

end ClosedUp

end FurtherTheory.GoldmanTuraev

end
