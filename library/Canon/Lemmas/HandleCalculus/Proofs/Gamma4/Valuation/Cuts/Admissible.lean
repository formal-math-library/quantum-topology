/-
The upper ball of a cut of an admissible straight ball is admissible, in the chart of the cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Cap
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Orbit

/-!
# Admissibility of a capped side

The sheet through the upper collar, with signs not agreeing with the apex of the cap, has its
empty disc on the side from which every orbit of a field crossing the sheet comes. So either it
is all of the boundary near the circle and the capped sheet is lidded, or, if it was lidded
already, there is a contradiction. Hence the upper ball of a straight admissible ball is
admissible.

## Main results

* `HandleCalculus.Gamma4.IsHalf.isAdmissible`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capBelow capProfile cutBox)

/-- A connected set in which points leave a slab of heights only vertically is connected in the
slab. -/
theorem isPreconnected_slab {T : Set (ℂ × ℝ)} (hT : IsPreconnected T) {l r : ℝ} (hlr : l ≤ r)
    (hlow : ∀ p ∈ T, p.2 < l → (p.1, l) ∈ T) (hhigh : ∀ p ∈ T, r < p.2 → (p.1, r) ∈ T) :
    IsPreconnected (T ∩ Prod.snd ⁻¹' Icc l r) := by
  have e : (fun p : ℂ × ℝ => (p.1, max l (min r p.2))) '' T = T ∩ Prod.snd ⁻¹' Icc l r := by
    refine Subset.antisymm ?_ fun p hp => ⟨p, hp.1, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, le_max_left _ _, max_le hlr (min_le_left _ _)⟩
      show (p.1, max l (min r p.2)) ∈ T
      rcases lt_or_ge p.2 l with h | h
      · rw [min_eq_right (h.le.trans hlr), max_eq_left h.le]
        exact hlow p hp h
      rcases lt_or_ge r p.2 with h' | h'
      · rw [min_eq_left h'.le, max_eq_right hlr]
        exact hhigh p hp h'
      · rwa [min_eq_right h', max_eq_right h]
    · show (p.1, max l (min r p.2)) = p
      rw [min_eq_right hp.2.2, max_eq_right hp.2.1]
  rw [← e]
  exact hT.image _ (Continuous.continuousOn (by fun_prop))

/-- A point of the closure of a sheet off the levels is in the sheet. -/
theorem mem_sheet_of_mem_closure {A : Finset ℝ} {B : Set (ℂ × ℝ)} {x p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B x)) (hA : p.2 ∉ A) : p ∈ sheet A B x := by
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
  have hT : IsPreconnected (sheet A B x) := isPreconnected_connectedComponentIn
  have hpre : IsPreconnected (insert p (sheet A B x)) :=
    hT.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  refine hpre.subset_connectedComponentIn (F := frontier B ∩ {p | p.2 ∉ A}) (mem_insert_of_mem _
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩)))
    (insert_subset ⟨?_, hA⟩ (connectedComponentIn_subset _ _)) (mem_insert _ _)
  exact isClosed_frontier.closure_subset_iff.2
    (fun q hq => (connectedComponentIn_subset _ _ hq).1) hp

namespace IsHalf

variable {A : Finset ℝ} {B B₂ : Set (ℂ × ℝ)} {κ : ℝ} {P Q : Set (ℂ × ℝ)}
  {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-! ## The sheet through the collar -/

/-- The closure of the sheet through the collar lies on the boundary, not below the level. -/
theorem closure_top_subset (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B rimPoint)) : p ∈ frontier B ∧ 0 ≤ p.2 :=
  closure_minimal (t := frontier B ∩ Prod.snd ⁻¹' Ici 0)
    (fun _ hq => ⟨(connectedComponentIn_subset _ _ hq).1,
    (h.sheet_top_subset hq).1.le⟩)
    (isClosed_frontier.inter (isClosed_Ici.preimage continuous_snd)) hp

/-- No level lies strictly between the circle and a height of the closure of the sheet. -/
theorem notMem_below (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B rimPoint)) {t : ℝ} (h0 : 0 < t) (ht : t < p.2) : t ∉ A := by
  obtain ⟨q, hq, hqT⟩ := mem_closure_iff.1 hp _ (isOpen_Ioi.preimage continuous_snd) ht
  rcases le_total t 2 with h2 | h2
  · exact h.notMem h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)
  · refine notMem_uIcc_of_mem_sheet hqT (mem_uIcc.2 (Or.inl ⟨?_, hq.le⟩))
    simpa [rimPoint] using h2

/-- Vertical moves near a level stay on the sheet. -/
theorem move_top {w : ℝ} (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
    ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {p : ℂ × ℝ} {a z : ℝ} (ha : a ∈ A)
    (hp : p ∈ sheet A B rimPoint) (hpa : |p.2 - a| ≤ w) (hz : |z - a| ≤ w)
    (hno : ∀ t ∈ uIcc p.2 z, t ∉ A) : (p.1, z) ∈ sheet A B rimPoint := by
  have hseg : ({p.1} ×ˢ uIcc p.2 z : Set (ℂ × ℝ)) ⊆ frontier B ∩ {q | q.2 ∉ A} := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨(hA a ha _ t ?_).2 ((hA a ha p.1 p.2 hpa).1 (connectedComponentIn_subset _ _ hp).1),
      hno t ht⟩
    rw [abs_le] at hpa hz ⊢
    rcases le_total p.2 z with hle | hle
    · rw [uIcc_of_le hle] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [uIcc_of_ge hle] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp' : p ∈ ({p.1} ×ˢ uIcc p.2 z : Set (ℂ × ℝ)) := ⟨rfl, left_mem_uIcc⟩
  unfold sheet at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact (isPreconnected_singleton.prod isPreconnected_uIcc).subset_connectedComponentIn hp' hseg
    (show (p.1, z) ∈ ({p.1} ×ˢ uIcc p.2 z : Set (ℂ × ℝ)) from ⟨rfl, right_mem_uIcc⟩)

/-- Low points of the closure of the sheet stand on the level. -/
theorem mem_top_of_low (h : IsHalf A B B₂ κ P Q) {w : ℝ} (hw : w ≤ 1 / 2)
    (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B rimPoint)) (hpw : p.2 < w) {z : ℝ} (hz : 0 < z) (hzw : z ≤ w) :
    (p.1, z) ∈ sheet A B rimPoint := by
  refine mem_sheet_of_mem_closure ?_ (h.notMem hz.ne' (abs_le.2 ⟨by linarith, by linarith⟩))
  have hp' : p ∈ closure (Prod.snd ⁻¹' Iio w ∩ sheet A B rimPoint) :=
    (isOpen_Iio.preimage continuous_snd).inter_closure ⟨hpw, hp⟩
  refine map_mem_closure (f := fun q : ℂ × ℝ => (q.1, z)) (by fun_prop) hp' fun q hq => ?_
  have hq0 := (h.sheet_top_subset hq.2).1
  have hqw : q.2 < w := hq.1
  refine move_top hA h.zero_mem hq.2 (by rw [sub_zero, abs_of_pos hq0]; exact hqw.le)
    (by rw [sub_zero, abs_of_pos hz]; exact hzw) fun t ht => ?_
  obtain ⟨h1, h2⟩ : 0 < t ∧ t ≤ w := by
    rcases le_total q.2 z with hle | hle
    · rw [uIcc_of_le hle] at ht; exact ⟨hq0.trans_le ht.1, ht.2.trans hzw⟩
    · rw [uIcc_of_ge hle] at ht; exact ⟨hz.trans_le ht.1, ht.2.trans hqw.le⟩
  exact h.notMem h1.ne' (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A height above which the sheet is vertical, with no level in the closure up to it; above the
whole closure if this meets no level above the circle. -/
theorem exists_top (h : IsHalf A B B₂ κ P Q) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2)
    (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) :
    ∃ r, 5 ≤ r ∧ (∀ p ∈ sheet A B rimPoint, r < p.2 → (p.1, r) ∈ sheet A B rimPoint) ∧
      (∀ p ∈ closure (sheet A B rimPoint), 0 < p.2 → p.2 ≤ r → p.2 ∉ A) ∧
      ((∀ p ∈ closure (sheet A B rimPoint), p.2 ∈ A → p.2 ≤ 0) →
        ∀ p ∈ closure (sheet A B rimPoint), p.2 < r) := by
  have h5 : ((1 : ℂ), (5 : ℝ)) ∈ closure (sheet A B rimPoint) :=
    subset_closure (h.collar_subset ⟨by simp, by norm_num⟩)
  have hc : IsCompact (closure (sheet A B rimPoint)) :=
    h.isBall.isCompact_frontier.of_isClosed_subset isClosed_closure
      fun p hp => (h.closure_top_subset hp).1
  obtain ⟨p₀, hp₀, hmax⟩ := hc.exists_isMaxOn ⟨_, h5⟩ continuous_snd.continuousOn
  have hM : ∀ p ∈ closure (sheet A B rimPoint), p.2 ≤ p₀.2 := hmax
  have hM5 : 5 ≤ p₀.2 := hM _ h5
  by_cases hMA : p₀.2 ∈ A
  · have hM10 := h.gap _ hMA (by linarith)
    rw [abs_of_pos (by linarith)] at hM10
    refine ⟨p₀.2 - w, by linarith, fun p hp hpr => ?_, fun p hp h0 hpr => ?_,
      fun hno => absurd (hno _ hp₀ hMA) (by linarith)⟩
    · have hle := hM p (subset_closure hp)
      have hlt : p.2 < p₀.2 :=
        hle.lt_of_ne fun e => (connectedComponentIn_subset _ _ hp).2 (e ▸ hMA)
      refine move_top hA hMA hp (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) fun t ht => ?_
      rw [uIcc_of_ge hpr.le] at ht
      exact h.notMem_below hp₀ (by linarith [ht.1]) (by linarith [ht.2])
    · exact h.notMem_below hp₀ h0
        (by linarith)
  · refine ⟨p₀.2 + 1, by linarith, fun p hp hpr => absurd (hM p (subset_closure hp)) (by linarith),
      fun p hp h0 _ => ?_, fun _ p hp => by linarith [hM p hp]⟩
    rcases (hM p hp).lt_or_eq with hlt | heq
    · exact h.notMem_below hp₀ h0 hlt
    · exact heq ▸ hMA

/-- The wall carries no tangency of the ball above the level. -/
theorem not_isTangency_wall (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ} (h1 : ‖p.1‖ = 1)
    (h2 : 0 < p.2) (h3 : p.2 ≤ 5) {τ : ℝ} : ¬ IsTangency B p τ :=
  not_isTangency_of_vertical h2 (by norm_num : (-1 : ℝ) ≠ 0) fun t ht =>
    h.cylinder_subset ⟨h1, by linarith [ht.2], by linarith [ht.1]⟩

/-- The differential of a multiple of a marking's function. -/
theorem fderiv_mul_ballFun (k : ℝ) (p v : ℂ × ℝ) :
    fderiv ℝ (fun q => k * ballFun φ q) p v = k * fderiv ℝ (ballFun φ) p v := by
  rw [fderiv_const_mul ((contDiff_ballFun φ).differentiable (by simp) _)]
  rfl

/-- At a point of the boundary with horizontal differential zero there is a tangency, signed by
the vertical derivative. -/
theorem isTangency_of_horizontal (hφ : φ '' unitBall = B) {p : ℂ × ℝ} (hp : p ∈ frontier B)
    (hh : ∀ a : ℂ, fderiv ℝ (ballFun φ) p (a, 0) = 0) :
    IsTangency B p (fderiv ℝ (ballFun φ) p (0, 1)) := by
  rw [← hφ] at hp ⊢
  rw [frontier_image_unitBall] at hp
  refine isTangency_image_iff.2 ⟨hp, hh, mul_self_pos.2 fun h0 => ?_⟩
  refine fderiv_ballFun_ne_zero φ hp (ContinuousLinearMap.ext fun v => ?_)
  rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, h0]
  simp

/-- What orbits need to know about the sheet in a slab above a low height. -/
theorem slab_facts (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) {w : ℝ} (hw : w ≤ 1 / 2)
    (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {k : ℝ}
    (hke : 0 < k * fderiv ℝ (ballFun φ) (1, 3) (1, 0)) {lo r : ℝ} (hlo : 0 < lo) (hlow : lo < w)
    (hr : 5 ≤ r) (hrT : ∀ p ∈ sheet A B rimPoint, r < p.2 → (p.1, r) ∈ sheet A B rimPoint)
    (hrA : ∀ p ∈ closure (sheet A B rimPoint), 0 < p.2 → p.2 ≤ r → p.2 ∉ A) :
    let K := sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc lo r
    IsCompact K ∧ (∀ p ∈ K, k * ballFun φ p = 0) ∧
      (∃ U, IsOpen U ∧ K ⊆ U ∧
        ∀ p ∈ U, p.2 ∈ Icc lo r → k * ballFun φ p = 0 → p ∈ K) ∧
      (∀ l ∈ Icc lo w, IsPreconnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc l r)) ∧
      (∀ x₀ ∈ sphere (0 : ℂ) 1, ∀ᶠ x in 𝓝 x₀, k * ballFun φ (x, lo) < 0 → x ∈ ball (0 : ℂ) 1) ∧
      ∀ x, (x, lo) ∈ K → (x, w) ∈ K := by
  intro K
  have hk : k ≠ 0 := left_ne_zero_of_mul hke.ne'
  have hB : frontier B = {p | ballFun φ p = 0} := by rw [← hφ, frontier_image_unitBall]
  have hlowT : ∀ l ∈ Icc lo w, ∀ p ∈ sheet A B rimPoint, p.2 < l →
      (p.1, l) ∈ sheet A B rimPoint := fun l hl p hp hpl =>
    h.mem_top_of_low hw hA (subset_closure hp) (hpl.trans_le hl.2) (hlo.trans_le hl.1) hl.2
  have hKeq : K = closure (sheet A B rimPoint) ∩ Prod.snd ⁻¹' Icc lo r :=
    Subset.antisymm (inter_subset_inter_left _ subset_closure) fun p hp =>
      ⟨mem_sheet_of_mem_closure hp.1 (hrA p hp.1 (hlo.trans_le hp.2.1) hp.2.2), hp.2⟩
  refine ⟨?_, fun p hp => by rw [hB.subset (connectedComponentIn_subset _ _ hp.1).1, mul_zero],
    ⟨interior {p | p ∈ frontier B → p ∈ sheet A B rimPoint}, isOpen_interior, ?_, ?_⟩,
    fun l hl => isPreconnected_slab isPreconnected_connectedComponentIn
      (by linarith [hl.2]) (hlowT l hl) hrT, fun x₀ hx₀ => ?_, fun x hx => ?_⟩
  · rw [hKeq]
    exact h.isBall.isCompact_frontier.of_isClosed_subset
      (isClosed_closure.inter (isClosed_Icc.preimage continuous_snd))
      fun p hp => (h.closure_top_subset hp.1).1
  · intro p hp
    rw [mem_interior_iff_mem_nhds]
    have hsub := connectedComponentIn_subset _ _ hp.1
    have := sheet_mem_nhdsWithin (A := A) φ (x := p) (hφ.symm ▸ hsub.1) hsub.2
    rw [hφ, sheet, ← connectedComponentIn_eq hp.1] at this
    exact mem_nhdsWithin_iff_eventually.1 this
  · exact fun p hp hps hp0 => ⟨interior_subset (s := {p | p ∈ frontier B → p ∈ sheet A B rimPoint})
      hp (hB.symm.subset ((mul_eq_zero.1 hp0).resolve_left hk)), hps⟩
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show x₀ ∈ {x : ℂ | ‖x‖ < 1 + κ} from by
        show ‖x₀‖ < 1 + κ; rw [mem_sphere_zero_iff_norm.1 hx₀]; linarith [h.pos])] with x hx hv
    rw [mem_ball_zero_iff]
    by_contra! hge
    rcases hge.lt_or_eq with hgt | heq
    · have := h.outer_sign hφ (p := (x, lo)) hgt hx ⟨by linarith, by linarith⟩
      set e := fderiv ℝ (ballFun φ) (1, 3) (1, 0)
      have h2 := mul_pos hke this
      rw [show k * e * (e * ballFun φ (x, lo)) = e ^ 2 * (k * ballFun φ (x, lo)) by ring] at h2
      nlinarith [sq_nonneg e]
    · have hm : ((x, lo) : ℂ × ℝ) ∈ frontier B :=
        h.cylinder_subset ⟨heq.symm, by linarith, by linarith⟩
      rw [show ballFun φ (x, lo) = 0 from hB.subset hm, mul_zero] at hv
      exact lt_irrefl _ hv
  · exact ⟨h.mem_top_of_low hw hA (subset_closure hx.1) hlow (hlo.trans hlow) le_rfl,
      by linarith, by linarith⟩

/-- **A rising sheet** near which the function is negative inside the circle stays over the
circle up to the top of the collar. -/
theorem top_norm_eq (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ 1 / 2) (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {σ : ℝ}
    (hσ : ∀ y ∈ sheet A B rimPoint, ∀ τ, IsTangency B y τ → 0 < σ * τ)
    (hse : 0 < σ * fderiv ℝ (ballFun φ) (1, 3) (1, 0)) {p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B rimPoint)) (hp5 : p.2 ≤ 5) : ‖p.1‖ = 1 := by
  obtain ⟨r, hr, hrT, hrA, -⟩ := h.exists_top hw0 hw hA
  have key : ∀ lo, 0 < lo → lo < w → ∀ q ∈ sheet A B rimPoint, lo ≤ q.2 → q.2 ≤ 5 →
      ‖q.1‖ = 1 := fun lo hlo hlow q hq hql hq5 => by
    obtain ⟨hKc, hK0, ⟨U, hU, hKU, hiso⟩, hpre, hside, hband⟩ :=
      h.slab_facts hφ hw hA hse hlo hlow hr hrT hrA
    have hne : (sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc lo r).Nonempty :=
      ⟨q, hq, hql, hq5.trans hr⟩
    have key := fst_mem_circle_of_rising (ψ := Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞)
      (v := fun p => σ * ballFun φ p) (lo := lo) (hi := r) (h := 5)
      (K := sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc lo r)
      (contDiff_const.mul (contDiff_ballFun φ)) (by linarith) hr hKc
      ⟨hne, hpre lo ⟨le_rfl, hlow.le⟩⟩ inter_subset_right hK0 hU hKU hiso
      (fun p hp hh => ?_) ?_ ?_ ?_ ?_ (fun x hx => ⟨w, hlow, by linarith, hband x hx⟩) q
      ⟨hq, hql, hq5.trans hr⟩ hq5
    · simpa using key
    · have hh' : ∀ a : ℂ, fderiv ℝ (ballFun φ) p (a, 0) = 0 := fun a => by
        have := hh a
        rw [fderiv_mul_ballFun, mul_eq_zero] at this
        exact this.resolve_left (left_ne_zero_of_mul hse.ne')
      rw [fderiv_mul_ballFun]
      exact hσ p hp.1 _ (isTangency_of_horizontal hφ (connectedComponentIn_subset _ _ hp.1).1 hh')
    · intro x hx z hz
      have hx' : ‖x‖ = 1 := by simpa using hx
      exact ⟨h.collar_subset ⟨hx', hlo.trans_le hz.1, hz.2⟩, hz.1, hz.2.trans hr⟩
    · intro y hy z hz hyz
      exact h.mem_box (connectedComponentIn_subset _ _ hyz.1).1
        (show ‖y‖ ≤ 1 + κ by linarith [mem_closedBall_zero_iff.1 hy, h.pos])
        ⟨show (-5 : ℝ) ≤ z by linarith [hz.1], hz.2⟩
    · simpa using hside
    · filter_upwards [Ioo_mem_nhdsGT hlow] with s hs
      have e : sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc lo r ∩ Prod.snd ⁻¹' Ici s =
          sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc s r := by
        ext q
        exact ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨h1, h3, h2⟩,
          fun ⟨h1, h3, h2⟩ => ⟨⟨h1, hs.1.le.trans h3, h2⟩, h3⟩⟩
      rw [e]
      exact hpre s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨hpB, hp0⟩ := h.closure_top_subset hp
  rcases hp0.lt_or_eq with hp0 | hp0
  · refine key (min p.2 (w / 2)) (lt_min hp0 (by linarith)) ((min_le_right _ _).trans_lt
      (by linarith)) p (mem_sheet_of_mem_closure hp ?_) (min_le_left _ _) hp5
    exact h.notMem hp0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact key (w / 2) (by linarith) (by linarith) (p.1, w / 2)
      (h.mem_top_of_low hw hA hp (by rw [← hp0]; exact hw0) (z := w / 2) (half_pos hw0)
        (by linarith))
      le_rfl (show w / 2 ≤ 5 by linarith)

/-- **No lid over a rising sheet.** -/
theorem false_of_lid (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ 1 / 2) (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {z₀ ε₀ : ℝ} (hz₀ : 5 < z₀)
    (hsec : IsConnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' {z₀}))
    (hsign : ∀ y ∈ sheet A B rimPoint, ∀ τ, IsTangency B y τ → 0 < ε₀ * (y.2 - z₀) * τ)
    (hno : ∀ p ∈ closure (sheet A B rimPoint), p.2 ∈ A → p.2 ≤ 0)
    (hεe : ε₀ * fderiv ℝ (ballFun φ) (1, 3) (1, 0) < 0) : False := by
  obtain ⟨r, hr, hrT, hrA, htop⟩ := h.exists_top hw0 hw hA
  have hlo : 0 < w / 2 := half_pos hw0
  have hlow : w / 2 < w := half_lt_self hw0
  obtain ⟨hKc, hK0, ⟨U, hU, hKU, hiso⟩, hpre, hside, hband⟩ :=
    h.slab_facts hφ hw hA (k := -ε₀) (by linarith) hlo hlow hr hrT hrA
  obtain ⟨q₀, hq₀, hq₀z⟩ := hsec.nonempty
  have hz₀r : z₀ ≤ r := by
    rw [← (hq₀z : q₀.2 = z₀)]
    exact (htop hno q₀ (subset_closure hq₀)).le
  have hε₀ : -ε₀ ≠ 0 := neg_ne_zero.2 (left_ne_zero_of_mul hεe.ne)
  have hlow₀ : IsPreconnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' Iic z₀) := by
    refine isPreconnected_inter_left isPreconnected_connectedComponentIn
      (isClosed_Iic.preimage continuous_snd) (D := Prod.snd ⁻¹' Ici z₀)
      (isClosed_Ici.preimage continuous_snd) (fun p _ => le_total p.2 z₀) ?_
    rw [← preimage_inter, Iic_inter_Ici, Icc_self]
    exact hsec.isPreconnected
  have hslab : ∀ l ∈ Icc (w / 2) w,
      IsPreconnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc l z₀) := fun l hl => by
    have e : sheet A B rimPoint ∩ Prod.snd ⁻¹' Iic z₀ ∩ Prod.snd ⁻¹' Icc l z₀ =
        sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc l z₀ := by
      ext q
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.2⟩, h2⟩⟩
    rw [← e]
    refine isPreconnected_slab hlow₀ (by linarith [hl.2]) (fun q hq hql => ⟨?_, ?_⟩)
      fun q hq hq' => absurd (hq.2 : q.2 ≤ z₀) (not_le.2 hq')
    · exact h.mem_top_of_low hw hA (subset_closure hq.1) (hql.trans_le hl.2)
        (hlo.trans_le hl.1) hl.2
    · show l ≤ z₀
      linarith [hl.2]
  have hhor : ∀ p ∈ sheet A B rimPoint,
      (∀ a : ℂ, fderiv ℝ (fun q => -ε₀ * ballFun φ q) p (a, 0) = 0) →
      0 < ε₀ * (p.2 - z₀) * fderiv ℝ (ballFun φ) p (0, 1) := fun p hp hh => by
    refine hsign p hp _ (isTangency_of_horizontal hφ (connectedComponentIn_subset _ _ hp).1
      fun a => ?_)
    have := hh a
    rw [fderiv_mul_ballFun, mul_eq_zero] at this
    exact this.resolve_left hε₀
  have hq₀z' : q₀.2 = z₀ := hq₀z
  have hq₀K : q₀ ∈ sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) r :=
    ⟨hq₀, by rw [hq₀z']; linarith, hq₀z'.le.trans hz₀r⟩
  have hK₀ : IsConnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) r ∩
      Prod.snd ⁻¹' Iic z₀) := by
    refine ⟨⟨q₀, hq₀K, hq₀z'.le⟩, ?_⟩
    rw [show sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) r ∩ Prod.snd ⁻¹' Iic z₀ =
        sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) z₀ from Set.ext fun q =>
      ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.trans hz₀r⟩, h3⟩⟩]
    exact hslab _ ⟨le_rfl, hlow.le⟩
  refine false_of_rising_lid (ψ := Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞)
    (v := fun p => -ε₀ * ballFun φ p) (lo := w / 2) (hi := r) (h := 5)
    (K := sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) r) (z₀ := z₀)
    (contDiff_const.mul (contDiff_ballFun φ)) (by linarith) hz₀.le hz₀r hKc
    ⟨⟨q₀, hq₀K⟩, hpre _ ⟨le_rfl, hlow.le⟩⟩ inter_subset_right hK0 hU hKU hiso
    (fun p hp hpz hh => ?_) (fun p hp hpz hh => ?_) hK₀ ⟨q₀, hq₀K, hq₀z'⟩
    (fun p hp e => (htop hno p (subset_closure hp.1)).ne e) ?_ ?_ ?_ ?_
    (fun x hx => ⟨w, hlow, by linarith, hband x hx⟩)
  · rw [fderiv_mul_ballFun]
    have := hhor p hp.1 hh
    nlinarith
  · rw [fderiv_mul_ballFun]
    have := hhor p hp.1 hh
    nlinarith
  · intro x hx z hz
    have hx' : ‖x‖ = 1 := by simpa using hx
    exact ⟨h.collar_subset ⟨hx', hlo.trans_le hz.1, hz.2⟩, hz.1, hz.2.trans hr⟩
  · intro y hy z hz hyz
    exact h.mem_box (connectedComponentIn_subset _ _ hyz.1).1
      (show ‖y‖ ≤ 1 + κ by linarith [mem_closedBall_zero_iff.1 hy, h.pos])
      ⟨show (-5 : ℝ) ≤ z by linarith [hz.1], hz.2⟩
  · simpa using hside
  · filter_upwards [Ioo_mem_nhdsGT hlow] with s hs
    have e : sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc (w / 2) r ∩ Prod.snd ⁻¹' Iic z₀ ∩
        Prod.snd ⁻¹' Ici s = sheet A B rimPoint ∩ Prod.snd ⁻¹' Icc s z₀ := by
      ext q
      exact ⟨fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ => ⟨h1, h3, h2⟩,
        fun ⟨h1, h3, h2⟩ => ⟨⟨⟨h1, hs.1.le.trans h3, h2.trans hz₀r⟩, h2⟩, h3⟩⟩
    rw [e]
    exact hslab s ⟨hs.1.le, hs.2.le⟩

/-! ## The capped sheet -/

/-- The closure of the capped sheet. -/
theorem closure_capped_subset (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ}
    (hp : p ∈ closure (sheet A B₂ rimPoint)) (hpA : p.2 ∈ A) :
    p ∈ closure (sheet A B rimPoint) ∧ p ∈ P := by
  rw [h.sheet_top] at hp
  rcases closure_minimal (union_subset_union_left _ (inter_subset_inter_left _ subset_closure))
    ((isClosed_closure.inter h.isClosed_upper).union
      (Canon.Alexander.Slicing.isCompact_capBelow 2).isClosed) hp with hp | hp
  · exact hp
  · obtain ⟨hz, -⟩ := Canon.Alexander.mem_capBelow_bounds hp
    norm_num at hz
    exact absurd hpA (h.notMem (by linarith [hz.1]) (abs_le.2 ⟨by linarith, by linarith⟩))

/-- **The capped sheet has one sign or is lidded**, when the sheet has one sign. -/
theorem top_of_oneSigned (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ 1 / 2) (hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)) {σ ε : ℝ}
    (hP : ∀ y ∈ P, ∀ τ, IsTangency B₂ y τ → IsTangency B y (ε * τ))
    (hC : ∀ y ∈ capBelow 2, ∀ τ, IsTangency B₂ y τ →
      y = (0, 1) ∧ τ * (ε * fderiv ℝ (ballFun φ) (1, 3) (1, 0)) < 0)
    (hσ : ∀ y ∈ sheet A B rimPoint, ∀ τ, IsTangency B y τ → 0 < σ * τ) :
    IsOneSigned A B₂ rimPoint ∨ IsLidded A B₂ rimPoint := by
  set e := fderiv ℝ (ballFun φ) (1, 3) (1, 0)
  have he : e ≠ 0 := h.radial_ne_zero hφ
  by_cases hse : 0 < σ * e
  · refine Or.inr ⟨3 / 2, ε * e, ?_, fun y hy τ hτ => ?_, Or.inl fun p hp hpA => ?_⟩
    · have hq : (0 : ℝ) < capProfile (1 / 2) := by
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_pos (by norm_num) (Canon.Alexander.capFactor_pos _)
      have e' : sheet A B₂ rimPoint ∩ Prod.snd ⁻¹' {(3 / 2 : ℝ)} =
          (fun x : ℂ => (x, (3 / 2 : ℝ))) '' sphere 0 (Real.sqrt (capProfile (1 / 2))) := by
        rw [h.sheet_top]
        refine Subset.antisymm ?_ ?_
        · rintro ⟨x, z⟩ ⟨hxz, rfl⟩
          rcases hxz with ⟨hT, hxP⟩ | hc
          · have := h.top_norm_eq hφ hw0 hw hA hσ hse (subset_closure hT) (by norm_num)
            have := (h.mem_upper_box hxP (by rw [this]; linarith [h.pos]) (by norm_num)).2.1
            norm_num at this
          · refine ⟨x, ?_, rfl⟩
            have h2 := hc.2
            norm_num at h2
            rw [mem_sphere_zero_iff_norm, ← h2, Real.sqrt_sq (norm_nonneg _)]
        · rintro _ ⟨x, hx, rfl⟩
          refine ⟨Or.inr ⟨by norm_num, ?_⟩, rfl⟩
          rw [mem_sphere_zero_iff_norm.1 hx, Real.sq_sqrt hq.le]
          norm_num
      rw [e']
      exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
        (Real.sqrt_nonneg _)).image _ (Continuous.continuousOn (by fun_prop))
    · rw [h.sheet_top] at hy
      rcases hy with ⟨hyT, hyP⟩ | hy
      · have ht := hP y hyP τ hτ
        have h5 : 5 < y.2 := lt_of_not_ge fun h5 => h.not_isTangency_wall
          (h.top_norm_eq hφ hw0 hw hA hσ hse (subset_closure hyT) h5)
          (h.sheet_top_subset hyT).1 h5 ht
        have h1 : 0 < σ * e * (σ * (ε * τ)) := mul_pos hse (hσ y hyT _ ht)
        rw [show σ * e * (σ * (ε * τ)) = σ ^ 2 * (ε * e * τ) by ring] at h1
        have h2 : 0 < ε * e * τ := pos_of_mul_pos_right h1 (sq_nonneg _)
        have h3 : (0 : ℝ) < y.2 - 3 / 2 := by linarith
        nlinarith [mul_pos h2 h3]
      · obtain ⟨rfl, ht⟩ := hC y hy τ hτ
        norm_num
        linarith
    · obtain ⟨hpT, hpP⟩ := h.closure_capped_subset hp hpA
      obtain ⟨-, hp0⟩ := h.closure_top_subset hpT
      rcases hp0.lt_or_eq with hp0 | hp0
      · have := h.gap _ hpA hp0.ne'
        rw [abs_of_pos hp0] at this
        linarith
      · have h1 := h.top_norm_eq hφ hw0 hw hA hσ hse hpT (by linarith)
        have := (h.mem_upper_box hpP (by rw [h1]; linarith [h.pos])
          ⟨by linarith, by linarith⟩).2.1
        linarith
  · -- the apex agrees, or the sheet has no tangency
    set σ' := if σ = 0 then -e else σ with hσ'def
    have hσ' : ∀ y ∈ sheet A B rimPoint, ∀ τ, IsTangency B y τ → 0 < σ' * τ := fun y hy τ hτ => by
      have := hσ y hy τ hτ
      rw [hσ'def, if_neg (left_ne_zero_of_mul this.ne')]
      exact this
    have hse' : σ' * e < 0 := by
      rw [hσ'def]
      split_ifs with h0
      · rw [neg_mul, neg_lt_zero]; exact mul_self_pos.2 he
      · exact (not_lt.1 hse).lt_of_ne (mul_ne_zero h0 he)
    refine Or.inl ⟨ε * σ', fun y hy τ hτ => ?_⟩
    rw [h.sheet_top] at hy
    rcases hy with ⟨hyT, hyP⟩ | hy
    · have := hσ' y hyT _ (hP y hyP τ hτ)
      linarith
    · obtain ⟨-, ht⟩ := hC y hy τ hτ
      have h1 := mul_pos_of_neg_of_neg ht hse'
      rw [show τ * (ε * e) * (σ' * e) = e ^ 2 * (ε * σ' * τ) by ring] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg _)

/-- **The upper ball is admissible.** -/
theorem isAdmissible (h : IsHalf A B B₂ κ P Q) (hs : IsStraight A B) (hadm : IsAdmissible A B) :
    IsAdmissible A B₂ := by
  obtain ⟨φ, -, hφ⟩ := id h.isBall
  obtain ⟨ε, -, hP, hC⟩ := h.exists_factor hφ
  refine ⟨fun a ha => (h.isStraight hs).isRegularLevel ha, fun x hx hxA => ?_⟩
  obtain ⟨w₁, hw₁, hA₁⟩ := hs
  set w := min w₁ (1 / 2)
  have hw0 : 0 < w := lt_min hw₁ (by norm_num)
  have hw : w ≤ 1 / 2 := min_le_right _ _
  have hA : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B) :=
    fun a ha x z hz => hA₁ a ha x z (hz.trans (min_le_left _ _))
  set e := fderiv ℝ (ballFun φ) (1, 3) (1, 0)
  have htop : IsOneSigned A B₂ rimPoint ∨ IsLidded A B₂ rimPoint := by
    rcases hadm.2 rimPoint (h.upper_subset h.rimPoint_mem.1).1 h.rimPoint_mem.2.2 with
      ⟨σ, hσ⟩ | ⟨z₀, ε₀, hsec, hsign, hlid⟩
    · exact h.top_of_oneSigned hφ hw0 hw hA hP hC hσ
    obtain ⟨q₀, hq₀, hq₀z⟩ := hsec.nonempty
    have hz0 : 0 < z₀ := (hq₀z : q₀.2 = z₀) ▸ (h.sheet_top_subset hq₀).1
    -- the circle is in the closure, so the other levels are not
    have hcirc : ((1 : ℂ), (0 : ℝ)) ∈ closure (sheet A B rimPoint) := by
      refine mem_closure_of_tendsto (f := fun t : ℝ => ((1 : ℂ), t)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · exact ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) _ rfl).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 5 by norm_num)] with t ht
        exact h.collar_subset ⟨by simp, ht.1, ht.2.le⟩
    have hlt : ∀ p ∈ closure (sheet A B rimPoint), p.2 ∈ A → p.2 < z₀ :=
      hlid.resolve_left fun h' => (h' _ hcirc h.zero_mem).not_gt hz0
    have hno : ∀ p ∈ closure (sheet A B rimPoint), p.2 ∈ A → p.2 ≤ 0 := fun p hp hpA =>
      not_lt.1 fun hp0 =>
        h.notMem_below (subset_closure hq₀) hp0 ((hq₀z : q₀.2 = z₀) ▸ hlt p hp hpA) hpA
    rcases le_or_gt z₀ 5 with h5 | h5
    · -- the section is the collar, so there is one sign
      refine h.top_of_oneSigned hφ hw0 hw hA (σ := ε₀) hP hC fun y hy τ hτ => ?_
      have hlow : IsPreconnected (sheet A B rimPoint ∩ Prod.snd ⁻¹' Iic z₀) := by
        refine isPreconnected_inter_left isPreconnected_connectedComponentIn
          (isClosed_Iic.preimage continuous_snd) (D := Prod.snd ⁻¹' Ici z₀)
          (isClosed_Ici.preimage continuous_snd) (fun p _ => le_total p.2 z₀) ?_
        rw [← preimage_inter, Iic_inter_Ici, Icc_self]
        exact hsec.isPreconnected
      have hy0 : z₀ < y.2 := not_le.1 fun hle => by
        rcases Cut.subset_or_subset_of_isClosed hlow (P := {p : ℂ × ℝ | ‖p.1‖ ≤ 1})
          (Q := {p : ℂ × ℝ | 1 + κ ≤ ‖p.1‖}) (isClosed_le (by fun_prop) continuous_const)
          (isClosed_le continuous_const (by fun_prop))
          (disjoint_left.2 fun p (h1 : ‖p.1‖ ≤ 1) (h2 : 1 + κ ≤ ‖p.1‖) => by linarith [h.pos])
          (fun p hp => by
            by_cases h1 : 1 + κ ≤ ‖p.1‖
            · exact Or.inr h1
            · exact Or.inl (h.mem_box (connectedComponentIn_subset _ _ hp.1).1 (not_le.1 h1).le
                ⟨by linarith [(h.sheet_top_subset hp.1).1],
                  (hp.2 : p.2 ≤ z₀).trans h5⟩).le) with hs | hs
        · exact h.not_isTangency_wall (h.mem_box (connectedComponentIn_subset _ _ hy).1
            (by linarith [show ‖y.1‖ ≤ 1 from hs ⟨hy, hle⟩, h.pos])
            ⟨by linarith [(h.sheet_top_subset hy).1], hle.trans h5⟩)
            (h.sheet_top_subset hy).1 (hle.trans h5) hτ
        · have hm : ((1 : ℂ), z₀) ∈ sheet A B rimPoint ∩ Prod.snd ⁻¹' Iic z₀ :=
            ⟨h.collar_subset ⟨by simp, hz0, h5⟩, le_refl z₀⟩
          have h1 : 1 + κ ≤ ‖(1 : ℂ)‖ := hs hm
          simp at h1
          linarith [h.pos]
      have := hsign y hy τ hτ
      nlinarith [this]
    by_cases hεe : ε₀ * e < 0
    · exact (h.false_of_lid hφ hw0 hw hA h5 hsec hsign hno hεe).elim
    by_cases hε₀ : ε₀ = 0
    · exact h.top_of_oneSigned hφ hw0 hw hA (σ := ε₀) hP hC fun y hy τ hτ => by
        have := hsign y hy τ hτ
        simp [hε₀] at this
    have hεe' : 0 < ε₀ * e :=
      (not_lt.1 hεe).lt_of_ne' (mul_ne_zero hε₀ (h.radial_ne_zero hφ))
    refine Or.inr ⟨z₀, ε * ε₀, ?_, fun y hy τ hτ => ?_, Or.inr fun p hp hpA => ?_⟩
    · have e' : sheet A B₂ rimPoint ∩ Prod.snd ⁻¹' {z₀} =
          sheet A B rimPoint ∩ Prod.snd ⁻¹' {z₀} := by
        rw [h.sheet_top]
        refine Subset.antisymm ?_ fun p hp => ⟨Or.inl ⟨hp.1, ?_⟩, hp.2⟩
        · rintro p ⟨hp | hp, hpz⟩
          · exact ⟨hp.1, hpz⟩
          · have := (Canon.Alexander.mem_capBelow_bounds hp).1.2
            rw [(hpz : p.2 = z₀)] at this
            linarith
        · refine (h.sheet_top_subset hp.1).2.resolve_right fun hc => ?_
          have := hc.2.2
          rw [(hp.2 : p.2 = z₀)] at this
          linarith
      rw [e']
      exact hsec
    · rw [h.sheet_top] at hy
      rcases hy with ⟨hyT, hyP⟩ | hy
      · have := hsign y hyT _ (hP y hyP τ hτ)
        linarith
      · obtain ⟨rfl, ht⟩ := hC y hy τ hτ
        have h1 : 0 < -(τ * (ε * e)) * (ε₀ * e) * (z₀ - 1) :=
          mul_pos (mul_pos (neg_pos.2 ht) hεe') (by linarith)
        rw [show -(τ * (ε * e)) * (ε₀ * e) * (z₀ - 1) = e ^ 2 * (ε * ε₀ * (1 - z₀) * τ) by ring]
          at h1
        exact pos_of_mul_pos_right h1 (sq_nonneg _)
    · exact hlt p (h.closure_capped_subset hp hpA).1 hpA
  by_cases hxT : x ∈ sheet A B₂ rimPoint
  · have e' : sheet A B₂ x = sheet A B₂ rimPoint := (connectedComponentIn_eq hxT).symm
    unfold IsOneSigned IsLidded at htop ⊢
    rwa [e']
  rw [h.sheet_top] at hxT
  have hxP : x ∈ P := (h.frontier_eq₂.subset hx).resolve_right fun hc => hxT (Or.inr hc)
  obtain ⟨e', hsub⟩ := h.sheet_other hxP hxA fun hT => hxT (Or.inl ⟨hT, hxP⟩)
  unfold IsOneSigned IsLidded
  rw [e']
  rcases hadm.2 x (h.upper_subset hxP).1 hxA with ⟨σ, hσ⟩ | ⟨z₀, ε₀, hsec, hsign, hlid⟩
  · refine Or.inl ⟨σ * ε, fun y hy τ hτ => ?_⟩
    have := hσ y hy _ (hP y (hsub hy) τ hτ)
    linarith
  · refine Or.inr ⟨z₀, ε₀ * ε, hsec, fun y hy τ hτ => ?_, hlid⟩
    have := hsign y hy _ (hP y (hsub hy) τ hτ)
    linarith

end IsHalf

end HandleCalculus.Gamma4

end
