/-
Small turned boxes in which the seams of a foam are a braid.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LocalMove
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Boxes in which a foam is a braid

Near every point of the plane there is a box, turned by some angle, in which no seam of a foam is
horizontal: there all seams are graphs over the height of the box. The same holds for all foams
nearby.

## Main definitions

* `FoamCat.SpaceFoam.IsClose`, `FoamCat.SpaceFoam.IsNear`: gaps and foams near given ones.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_isBraidedOn`: near every point a foam is a braid.
* `FoamCat.SpaceFoam.IsBraidedOn.exists_forall`: so are the foams nearby.
* `FoamCat.SpaceFoam.IsLeftDirected.exists_isLocalMove`: small changes are local moves.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ}

/-- The functions `h k` and their derivatives are `η`-close to those of `g`. -/
def IsClose (η : ℝ) (g h : ℕ → ℂ → ℝ) : Prop :=
  ∀ k z, dist (h k z) (g k z) < η ∧ dist (fderiv ℝ (h k) z) (fderiv ℝ (g k) z) < η

theorem IsClose.mono {η η' : ℝ} {g h : ℕ → ℂ → ℝ} (hh : IsClose η g h) (hη : η ≤ η') :
    IsClose η' g h := fun k z => ⟨(hh k z).1.trans_le hη, (hh k z).2.trans_le hη⟩

/-- The gaps of the foam `H`, their derivatives and its dots are `η`-close to those of `F`. -/
structure IsNear (η : ℝ) (F H : SpaceFoam ι) : Prop where
  gap : IsClose η F.gap H.gap
  dot : ∀ i, dist (H.dot i) (F.dot i) < η

theorem IsNear.mono {η η' : ℝ} {F H : SpaceFoam ι} (h : IsNear η F H) (hη : η ≤ η') :
    IsNear η' F H :=
  ⟨h.gap.mono hη, fun i => (h.dot i).trans_le hη⟩

theorem IsNear.trans {η η' : ℝ} {F H K : SpaceFoam ι} (h : IsNear η F H) (h' : IsNear η' H K) :
    IsNear (η' + η) F K :=
  ⟨fun k z => ⟨(dist_triangle _ _ _).trans_lt (add_lt_add (h'.gap k z).1 (h.gap k z).1),
    (dist_triangle _ _ _).trans_lt (add_lt_add (h'.gap k z).2 (h.gap k z).2)⟩,
      fun i => (dist_triangle _ _ _).trans_lt (add_lt_add (h'.dot i) (h.dot i))⟩

/-! ### Turned boxes -/

/-- A point of a box in its coordinates. -/
theorem add_mul_mem_box {p c w : ℂ} (hc : c ≠ 0) {a b : ℝ} :
    p + c * w ∈ box p c a b ↔ |w.re| ≤ a ∧ |w.im| ≤ b := by
  rw [box, mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ hc]

/-- The points of a box in its coordinates. -/
theorem exists_add_mul_eq {p c z : ℂ} (hc : c ≠ 0) : ∃ w, z = p + c * w :=
  ⟨(z - p) / c, by rw [mul_div_cancel₀ _ hc, add_sub_cancel]⟩

/-- A box is compact. -/
theorem isCompact_box {p c : ℂ} (hc : c ≠ 0) (a b : ℝ) : IsCompact (box p c a b) := by
  have h : box p c a b = (fun w => p + c * w) '' (Icc (-a) a ×ℂ Icc (-b) b) := by
    ext z
    obtain ⟨w, rfl⟩ := exists_add_mul_eq (p := p) (z := z) hc
    rw [add_mul_mem_box hc, Function.Injective.mem_set_image fun x y h => by
      simpa [hc] using h, Complex.mem_reProdIm, mem_Icc, mem_Icc, abs_le, abs_le]
  rw [h]
  exact (isCompact_Icc.reProdIm isCompact_Icc).image (by fun_prop)

/-- Small boxes lie in any neighbourhood of their centre. -/
theorem exists_box_subset {p c : ℂ} {U : Set ℂ} (hc : ‖c‖ = 1) (hU : U ∈ 𝓝 p) :
    ∃ a > 0, box p c a a ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨δ / 3, by positivity, fun z hz => hball ?_⟩
  obtain ⟨w, rfl⟩ := exists_add_mul_eq (p := p) (z := z) (norm_pos_iff.1 (hc ▸ one_pos))
  obtain ⟨h1, h2⟩ := (add_mul_mem_box (norm_pos_iff.1 (hc ▸ one_pos))).1 hz
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hc, one_mul]
  linarith [Complex.norm_le_abs_re_add_abs_im w]

/-- A box is a neighbourhood of its centre. -/
theorem box_mem_nhds (p c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : box p c a b ∈ 𝓝 p := by
  have h1 : Tendsto (fun z : ℂ => ((z - p) / c).re) (𝓝 p) (𝓝 0) := by
    have h : Continuous fun z : ℂ => ((z - p) / c).re := by fun_prop
    simpa using h.tendsto p
  have h2 : Tendsto (fun z : ℂ => ((z - p) / c).im) (𝓝 p) (𝓝 0) := by
    have h : Continuous fun z : ℂ => ((z - p) / c).im := by fun_prop
    simpa using h.tendsto p
  filter_upwards [h1 (closedBall_mem_nhds 0 ha), h2 (closedBall_mem_nhds 0 hb)] with z h3 h4
  rw [mem_preimage, mem_closedBall_zero_iff, Real.norm_eq_abs] at h3 h4
  exact ⟨h3, h4⟩

/-! ### Existence of boxes -/

variable {F : SpaceFoam ι} {p : ℂ}

/-- Some direction is tangent to none of the seams at a point. -/
theorem IsLeftDirected.exists_direction (hF : F.IsLeftDirected κ N) (p : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k, F.gap k p = 0 → fderiv ℝ (F.gap k) p c ≠ 0 := by
  have hN : ∀ k, F.gap k p = 0 → k < N := fun k hk => by
    by_contra h
    exact one_ne_zero ((hF.outer k (.inr (not_lt.1 h)) p).symm.trans hk)
  have : Finite {k // F.gap k p = 0} := ((finite_lt_nat N).subset hN).to_subtype
  let f : Option {k // F.gap k p = 0} → Module.Dual ℝ ℂ := fun i =>
    i.elim Complex.reLm fun k => (fderiv ℝ (F.gap k) p : ℂ →ₗ[ℝ] ℝ)
  obtain ⟨e, he⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun i => by
    rcases i with _ | ⟨k, hk⟩
    · exact ⟨1, one_ne_zero⟩
    · by_contra hne
      push Not at hne
      exact hF.seam k p hk (ContinuousLinearMap.ext hne)
  have he0 : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => he none (by rw [h0, map_zero])
  refine ⟨‖e‖⁻¹ • e, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he0], fun k hk => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero he0) (he (some ⟨k, hk⟩))

/-- A function whose derivative in the direction `c` does not vanish has different values on the line
through `p`. -/
theorem ne_of_fderiv_ne_zero {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℂ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, fderiv ℝ f (p + c * x) c ≠ 0) :
    f (p + c * a) ≠ f (p + c * b) := fun h => by
  have hx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => f (p + c * x)) (fderiv ℝ f (p + c * x) c) x :=
    fun x => by
      have h1 : HasDerivAt (fun x : ℝ => p + c * x) c x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).const_add p
      exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1
  obtain ⟨x, hx', h0⟩ := exists_deriv_eq_zero hab
    (fun x _ => (hx x).continuousAt.continuousWithinAt) h
  exact hd x hx' ((hx x).deriv ▸ h0)

/-- **Near every point a foam is a braid** in a turned box. -/
theorem IsLeftDirected.exists_isBraidedOn [Finite ι] (hF : F.IsLeftDirected κ N) {U : Set ℂ}
    (hU : U ∈ 𝓝 p) : ∃ (A : Finset ℕ) (c : ℂ) (a b : ℝ), ‖c‖ = 1 ∧ 0 < a ∧ 0 < b ∧
      box p c a b ⊆ U ∧ IsBraidedOn κ F A p c a b := by
  obtain ⟨c, hc, hne⟩ := hF.exists_direction p
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  set A : Finset ℕ := {k ∈ Finset.range N | F.gap k p = 0} with hA
  have hmem : ∀ k, k ∈ A ↔ F.gap k p = 0 := fun k => by
    rw [hA, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hk
    by_contra h
    exact one_ne_zero ((hF.outer k (.inr (not_lt.1 h)) p).symm.trans hk)
  have hval : ∀ k, ContinuousAt (F.gap k) p := fun k => (hF.smooth k).continuous.continuousAt
  have hder : ∀ k v, ContinuousAt (fun z => fderiv ℝ (F.gap k) z v) p := fun k v =>
    (((hF.smooth k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
  have h1 : ∀ᶠ z in 𝓝 p, ∀ k ∈ A, fderiv ℝ (F.gap k) z c ≠ 0 :=
    A.eventually_all.2 fun k hk => (hder k c).eventually_ne (hne k ((hmem k).1 hk))
  have h2 : ∀ᶠ z in 𝓝 p, ∀ k ∈ Finset.range N, k ∉ A → F.gap k z ≠ 0 :=
    (Finset.range N).eventually_all.2 fun k _ => eventually_imp_distrib_left.2 fun hk =>
      (hval k).eventually_ne fun h => hk ((hmem k).2 h)
  have h3 : ∀ᶠ z in 𝓝 p, ∀ k ∈ A, ∀ l ∈ A, k < l →
      (¬∃ m ∉ A, k < m ∧ m < l ∧ 0 < F.gap m p) →
      dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z := by
    refine A.eventually_all.2 fun k hk => A.eventually_all.2 fun l hl =>
      eventually_imp_distrib_left.2 fun hkl => eventually_imp_distrib_left.2 fun hm => ?_
    have h4 := (hF.vertex k l p hkl ((hmem k).1 hk) ((hmem l).1 hl)).resolve_left
      fun ⟨m, h1, h2, h3⟩ => hm ⟨m, fun h => h3.ne' ((hmem m).1 h), h1, h2, h3⟩
    exact ((((hder k 1).mul (hder l Complex.I)).sub ((hder k Complex.I).mul
      (hder l 1))).eventually_ne (sub_ne_zero.2 h4)).mono fun z hz => sub_ne_zero.1 hz
  have h4 : ∀ᶠ z in 𝓝 p, ∀ i, F.dot i = z → F.dot i = p := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : F.dot i = p
    · exact .of_forall fun _ _ => hi
    · exact (isOpen_ne.eventually_mem (Ne.symm hi)).mono fun z hz h => absurd h.symm hz
  obtain ⟨a, ha, hbox⟩ := exists_box_subset hc (inter_mem hU (h1.and (h2.and (h3.and h4))))
  have hside : ∀ᶠ t : ℝ in 𝓝 0, ∀ k ∈ A,
      F.gap k (p + c * ⟨a, t⟩) ≠ 0 ∧ F.gap k (p + c * ⟨-a, t⟩) ≠ 0 := by
    refine A.eventually_all.2 fun k hk => ?_
    have hd : ∀ x : ℝ, |x| ≤ a → fderiv ℝ (F.gap k) (p + c * x) c ≠ 0 := fun x hx =>
      (hbox ((add_mul_mem_box hc0).2 ⟨by simpa using hx, by simpa using ha.le⟩)).2.1 k hk
    have hpos := ne_of_fderiv_ne_zero (hF.smooth k) (p := p) ha fun x hx =>
      hd x (by rw [abs_of_pos hx.1]; exact hx.2.le)
    have hneg := ne_of_fderiv_ne_zero (hF.smooth k) (p := p) (neg_lt_zero.2 ha) fun x hx =>
      hd x (by rw [abs_of_neg hx.2]; linarith [hx.1])
    rw [Complex.ofReal_zero, mul_zero, add_zero, (hmem k).1 hk] at hpos hneg
    have hcont : ∀ x : ℝ, Tendsto (fun t : ℝ => F.gap k (p + c * ⟨x, t⟩)) (𝓝 0)
        (𝓝 (F.gap k (p + c * x))) := fun x => by
      have h3 : Continuous fun t : ℝ => F.gap k (p + c * (x + t * Complex.I)) := by
        have := (hF.smooth k).continuous
        fun_prop
      have h4 := h3.tendsto 0
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.mk_eq_add_mul_I] using h4
    exact ((hcont a).eventually_ne hpos.symm).and
      ((hcont (-a)).eventually_ne (by simpa using hneg))
  obtain ⟨δ, hδ, hside⟩ := Metric.eventually_nhds_iff.1 hside
  refine ⟨A, c, a, min a (δ / 2), hc, ha, lt_min ha (half_pos hδ), ?_⟩
  have hsub : box p c a (min a (δ / 2)) ⊆ box p c a a := fun z hz =>
    ⟨hz.1, hz.2.trans (min_le_left _ _)⟩
  refine ⟨fun z hz => (hbox (hsub hz)).1, fun k hk z hz => (hbox (hsub hz)).2.1 k hk,
    fun k hk z hz hza => ?_, fun k hk z hz h0 => ?_, fun k hk l hl hkl => ?_,
    fun k hk l hl m hm hkl hlm => ?_, fun i hi k hk => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_add_mul_eq (p := p) (z := z) hc0
    have hw := ((add_mul_mem_box hc0).1 hz).2
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc0] at hza
    have h3 := hside (y := w.im) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [hw.trans (min_le_right _ _)]) k hk
    rcases eq_or_eq_neg_of_abs_eq hza with h4 | h4
    · have h5 : w = ⟨a, w.im⟩ := Complex.ext h4 rfl
      rw [h5]
      exact h3.1
    · have h5 : w = ⟨-a, w.im⟩ := Complex.ext h4 rfl
      rw [h5]
      exact h3.2
  · by_cases hkN : k < N
    · exact (hbox (hsub hz)).2.2.1 k (Finset.mem_range.2 hkN) hk h0
    · exact one_ne_zero ((hF.outer k (.inr (not_lt.1 hkN)) z).symm.trans h0)
  · exact or_iff_not_imp_left.2 fun hm z hz => (hbox (hsub hz)).2.2.2.1 k hk l hl hkl hm
  · obtain ⟨i, h1, h2, h3⟩ := hF.corner k l m p hkl hlm ((hmem k).1 hk) ((hmem l).1 hl)
      ((hmem m).1 hm)
    exact ⟨i, fun h => h3.ne' ((hmem i).1 h), h1, h2, h3⟩
  · have hip := (hbox (hsub hi)).2.2.2.2 i rfl
    obtain ⟨-, -, -, -, h1, h2, h3⟩ := hF.dot i (κ i).1 (κ i).2.1 (κ i).2.2 rfl
    rw [hip] at h1 h2 h3
    have hk0 := (hmem k).1 hk
    by_contra! h
    rcases h.1.lt_or_eq with h4 | h4
    · rcases h.2.lt_or_eq with h5 | h5
      · exact (h3 k h4 h5).ne hk0
      · exact h2.ne' (h5 ▸ hk0)
    · exact h1.ne' (h4 ▸ hk0)

/-! ### Foams near a braid -/

/-- An open condition that a continuous map satisfies on a compact set holds near its values. -/
theorem eventually_forall_mem_of_isCompact {X : Type*} [PseudoMetricSpace X] {J : ℂ → X} {B : Set ℂ}
    (hB : IsCompact B) (hJ : Continuous J) {U : Set X} (hU : IsOpen U) (h : ∀ z ∈ B, J z ∈ U) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ z ∈ B, ∀ y, dist y (J z) < η → y ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (hB.image hJ).exists_thickening_subset_open hU (image_subset_iff.2 h)
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη z hz y hy
  exact hsub (mem_thickening_iff.2 ⟨J z, mem_image_of_mem J hz, hy.trans hη.2⟩)

/-- **Foams near a braid are braids** in the same box. -/
theorem IsBraidedOn.exists_forall [Finite ι] (hF : F.IsLeftDirected κ N) {A : Finset ℕ} {c : ℂ}
    {a b : ℝ} (hc : c ≠ 0) (h : IsBraidedOn κ F A p c a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ η > 0, ∀ H : SpaceFoam ι, (∀ k, k = 0 ∨ N ≤ k → ∀ z, H.gap k z = 1) → IsNear η F H →
      IsBraidedOn κ H A p c a b := by
  have hB := isCompact_box (p := p) hc a b
  have hp : p ∈ box p c a b := mem_of_mem_nhds (box_mem_nhds p c ha hb)
  have hval : ∀ k, Continuous (F.gap k) := fun k => (hF.smooth k).continuous
  have hder : ∀ k, Continuous (fderiv ℝ (F.gap k)) := fun k =>
    (hF.smooth k).continuous_fderiv (by simp)
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ A, ∀ z ∈ box p c a b,
      ∀ y, dist y (fderiv ℝ (F.gap k) z) < η → y ∈ {f : ℂ →L[ℝ] ℝ | f c ≠ 0} :=
    A.eventually_all.2 fun k hk => eventually_forall_mem_of_isCompact hB (hder k)
      (isOpen_ne_fun (by fun_prop) continuous_const) (h.seam k hk)
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ A, ∀ z ∈ box p c a b ∩ {z | |((z - p) / c).re| = a},
      ∀ y, dist y (F.gap k z) < η → y ∈ {x : ℝ | x ≠ 0} :=
    A.eventually_all.2 fun k hk => eventually_forall_mem_of_isCompact
      (hB.inter_right (isClosed_eq (by fun_prop) continuous_const)) (hval k) isOpen_ne
      fun z hz => h.side k hk z hz.1 hz.2
  have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range N, k ∉ A → ∀ z ∈ box p c a b,
      ∀ y, dist y (F.gap k z) < η → y ∈ {x : ℝ | x ≠ 0} :=
    (Finset.range N).eventually_all.2 fun k _ => eventually_imp_distrib_left.2 fun hk =>
      eventually_forall_mem_of_isCompact hB (hval k) isOpen_ne (h.free k hk)
  have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range N, 0 < F.gap k p → ∀ z ∈ ({p} : Set ℂ),
      ∀ y, dist y (F.gap k z) < η → y ∈ {x : ℝ | 0 < x} :=
    (Finset.range N).eventually_all.2 fun k _ => eventually_imp_distrib_left.2 fun hk =>
      eventually_forall_mem_of_isCompact isCompact_singleton (hval k) isOpen_Ioi
        fun z hz => by rwa [mem_singleton_iff.1 hz]
  have h5 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ A, ∀ l ∈ A, k < l →
      (¬∃ m ∉ A, k < m ∧ m < l ∧ 0 < F.gap m p) → ∀ z ∈ box p c a b,
      ∀ y, dist y (fderiv ℝ (F.gap k) z, fderiv ℝ (F.gap l) z) < η →
      y ∈ {f : (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ) | f.1 1 * f.2 Complex.I ≠ f.1 Complex.I * f.2 1} := by
    refine A.eventually_all.2 fun k hk => A.eventually_all.2 fun l hl =>
      eventually_imp_distrib_left.2 fun hkl => eventually_imp_distrib_left.2 fun hm => ?_
    exact eventually_forall_mem_of_isCompact hB ((hder k).prodMk (hder l))
      (isOpen_ne_fun (by fun_prop) (by fun_prop)) ((h.touch k hk l hl hkl).resolve_left hm)
  have h6 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, F.dot i ∉ box p c a b →
      ∀ y, dist y (F.dot i) < η → y ∉ box p c a b := by
    refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_
    filter_upwards [eventually_forall_mem_of_isCompact (B := {F.dot i}) isCompact_singleton
      continuous_id hB.isClosed.isOpen_compl fun z hz => by rwa [mem_singleton_iff.1 hz]] with η hη
    exact hη _ rfl
  obtain ⟨η, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hη⟩⟩ :=
    ((((((h1.and h2).and h3).and h4).and h5).and h6).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun H hH hn => ?_⟩
  have hg := fun k z => (hn.gap k z).1
  have hf := fun k z => (hn.gap k z).2
  have hpos : ∀ k, 0 < F.gap k p → 0 < H.gap k p := fun k hk => by
    by_cases hkN : k < N
    · exact h4 k (Finset.mem_range.2 hkN) hk p rfl _ (hg k p)
    · rw [hH k (.inr (not_lt.1 hkN))]
      exact one_pos
  refine ⟨fun k hk z hz => h1 k hk z hz _ (hf k z), fun k hk z hz hza =>
    h2 k hk z ⟨hz, hza⟩ _ (hg k z), fun k hk z hz => ?_, fun k hk l hl hkl => ?_,
    fun k hk l hl m hm hkl hlm => ?_,
    fun i hi => h.dot i (by_contra fun h7 => h6 i h7 _ (hn.dot i) hi)⟩
  · by_cases hkN : k < N
    · exact h3 k (Finset.mem_range.2 hkN) hk z hz _ (hg k z)
    · rw [hH k (.inr (not_lt.1 hkN))]
      exact one_ne_zero
  · by_cases hm : ∃ m ∉ A, k < m ∧ m < l ∧ 0 < F.gap m p
    · obtain ⟨m, h7, h8, h9, h10⟩ := hm
      exact .inl ⟨m, h7, h8, h9, hpos m h10⟩
    · refine .inr fun z hz => h5 k hk l hl hkl hm z hz (_, _) ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hf k z, hf l z⟩
  · obtain ⟨i, h7, h8, h9, h10⟩ := h.corner k hk l hl m hm hkl hlm
    exact ⟨i, h7, h8, h9, hpos i h10⟩

/-- Squares are open. -/
theorem isOpen_square (r : ℝ) : IsOpen {z : ℂ | |z.re| < r ∧ |z.im| < r} :=
  (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)

/-- **Foams near a given one differ by a local move** when they differ in a small disc. -/
theorem IsLeftDirected.exists_isLocalMove [Finite ι] (hF : F.IsLeftDirected κ N)
    (hp : |p.re| < 1 ∧ |p.im| < 1) : ∃ ρ > 0, ∃ η > 0, ∀ H H' : SpaceFoam ι,
      (∀ k, k = 0 ∨ N ≤ k → ∀ z, H.gap k z = 1) → (∀ k, k = 0 ∨ N ≤ k → ∀ z, H'.gap k z = 1) →
      IsNear η F H → IsNear η F H' → (∀ k, ∀ z ∉ closedBall p ρ, H'.gap k z = H.gap k z) →
      (∀ i, H'.dot i = H.dot i ∨ H.dot i ∈ closedBall p ρ ∧ H'.dot i ∈ closedBall p ρ) →
      IsLocalMove κ H H' := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_square 1).mem_nhds hp)
  obtain ⟨A, c, a, b, hc, ha, hb, hbox, hbr⟩ := hF.exists_isBraidedOn (ball_mem_nhds p hr)
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (interior_mem_nhds.2
    (box_mem_nhds p c ha hb))
  obtain ⟨η, hη, hnear⟩ := hbr.exists_forall hF hc0 ha hb
  have hr2 : a ^ 2 + b ^ 2 < r ^ 2 := by
    have h1 : p + c * ⟨a, b⟩ ∈ ball p r := hbox ((add_mul_mem_box hc0).2
      ⟨(abs_of_pos ha).le, (abs_of_pos hb).le⟩)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hc, one_mul] at h1
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq] at h2
  exact ⟨ρ, hρ, η, hη, fun H H' hH hH' hn hn' hg hd => ⟨A, p, c, a, b, r, closedBall p ρ, hc, ha,
    hb, hr, hr2, hball, hnear H hH hn, hnear H' hH' hn', isCompact_closedBall p ρ, hsub, hg, hd⟩⟩

end FoamCat.SpaceFoam
