/-
The index of operators over a manifold whose halves have infinite ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Exchange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutTwice
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Joined ends and indices

A manifold with a long neck consists of two halves, which are parts of manifolds with infinite ends.
The ends have several components `k`.  Together with whole cylinders, of which the ends on both
sides are parts, the halves with their ends consist of the same pieces as the manifold itself.  So
the index of an operator over the manifold is the sum of its indices over the halves, if the
operators over the cylinders are invertible.

## Main definitions

* `FurtherProofs.Orbifold.IsEndFamily`: the infinite ends of a manifold as parts of others.
* `FurtherProofs.Orbifold.LongNeck.HasEnds`: the ends of both halves of a neck.
* `FurtherProofs.Orbifold.LongNeck.HasEnds.jetExchange`,
  `FurtherProofs.Orbifold.LongNeck.HasEnds.lpExchange`: the pieces of sections.

## Main result

* `FurtherProofs.Orbifold.LongNeck.HasEnds.index_add_sum_index`: the sums of the indices are
  equal.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one contDiff_neckLeft
  neckLeft_mul_self_add)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (Exchange abs_deriv_neckLeft_le neckRight_eq neckSlope)

open OrbifoldSpace

private theorem isCompactOperator_sum_comp_sub {K Y Z : Type*} [Fintype K] {X U : K → Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, NormedAddCommGroup (U k)]
    [∀ k, NormedSpace ℝ (U k)] {A : Y →L[ℝ] Z} {S : ∀ k, X k →L[ℝ] Y} {S' : ∀ k, U k →L[ℝ] Z}
    {D : ∀ k, X k →L[ℝ] U k} (h : ∀ k, IsCompactOperator (A ∘L S k - S' k ∘L D k)) :
    IsCompactOperator (A ∘L (∑ k, S k ∘L .proj k) -
      (∑ k, S' k ∘L .proj k) ∘L ContinuousLinearMap.piMap D) := by
  refine (congrArg IsCompactOperator (funext fun x => ?_)).mp
    ((compactOperator (.id ℝ) (∀ k, X k) Z).sum_mem (t := Finset.univ)
      (f := fun k => (A ∘L S k - S' k ∘L D k) ∘L .proj k) fun k _ => (h k).comp_clm (.proj k))
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀}
  [J.Boundaryless] {K : Type*} {C : K → Type*} [∀ k, TopologicalSpace (C k)]
  [∀ k, OrbifoldSpace J (C k)] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {T₀ : ∀ k, MetricFrame J (C k) n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {h h' : ∀ k, C k → ℝ} {c : ∀ k, OpenPartialHomeomorph (C k) L}
  {c' : ∀ k, OpenPartialHomeomorph (C k) R} {σ : K → L → ℝ} {σ' : K → R → ℝ}

/-- The manifold `L` has infinite ends with the time `s`, which are parts of the manifolds `C k`.
The time on one of them is `σ k`, and `h k + r` on `C k`. -/
structure IsEndFamily (T' : MetricFrame I' L n) (s : L → ℝ) (T₀ : ∀ k, MetricFrame J (C k) n)
    (h : ∀ k, C k → ℝ) (c : ∀ k, OpenPartialHomeomorph (C k) L) (σ : K → L → ℝ) (r : ℝ) :
    Prop where
  isNeckHalf (k : K) : (T₀ k).IsNeckHalf T' (c k) (fun p => r - h k p) (fun x => r - σ k x) r
  isNeckTime (k : K) : T'.IsNeckTime fun x => r - σ k x
  isNeckTime_height (k : K) : (T₀ k).IsNeckTime fun p => r - h k p
  eq_of_pos (k : K) (x : L) : 0 < σ k x → s x = σ k x
  nonpos_of_pos (k l : K) (x : L) : k ≠ l → 0 < σ k x → σ l x ≤ 0
  exists_pos (x : L) : 0 < s x → ∃ k, 0 < σ k x

namespace IsEndFamily

open FurtherProofs.InstantonKnot (Exchange abs_deriv_neckLeft_le neckRight_eq neckSlope)

variable (e : IsEndFamily T' s T₀ h c σ r) (k : K)
include e

omit [I'.Boundaryless] [J.Boundaryless] in
theorem mem_source_iff (p : C k) : p ∈ (c k).source ↔ -r < h k p := by
  rw [(e.isNeckHalf k).source_eq]
  show r - h k p < 2 * r ↔ _
  constructor <;> intro hp <;> linarith

omit [I'.Boundaryless] [J.Boundaryless] in
theorem mem_target_iff (x : L) : x ∈ (c k).target ↔ 0 < σ k x := by
  rw [(e.isNeckHalf k).target_eq]
  show r - σ k x < r ↔ _
  constructor <;> intro hp <;> linarith

omit [I'.Boundaryless] [J.Boundaryless] in
theorem time_apply {p : C k} (hp : -r < h k p) : σ k (c k p) = h k p + r := by
  have := (e.isNeckHalf k).apply_eq p (by linarith)
  linarith

omit [I'.Boundaryless] [J.Boundaryless] in
/-- The cut-off between an end and the manifold `C k`. -/
theorem isSharedCutoff (hr : 0 < r) : (T₀ k).IsSharedCutoff T' (c k) (neckSlope / r)
    (fun p => neckLeft (-(h k p / r))) fun x => neckLeft (1 - σ k x / r) := by
  have h1 := (e.isNeckHalf k).isSharedCutoff (e.isNeckTime_height k) (e.isNeckTime k) hr
    contDiff_neckLeft (fun _ => Real.abs_cos_le_one _) one_half_lt_one (fun _ => neckLeft_eq_zero)
    abs_deriv_neckLeft_le
  have h2 (p : C k) : (r - h k p) / r - 1 = -(h k p / r) := by field_simp; ring
  have h3 (x : L) : (r - σ k x) / r = 1 - σ k x / r := by field_simp
  simpa only [h2, h3] using h1

omit [I'.Boundaryless] [J.Boundaryless] in
/-- Off the ends the time is not positive. -/
theorem nonpos (x : L) (hx : s x ≤ 0) : σ k x ≤ 0 := by
  by_contra h1
  have := e.eq_of_pos k x (not_le.1 h1)
  linarith

omit [I'.Boundaryless] [J.Boundaryless] in
/-- The point of `C k` which is a given point of an end. -/
theorem exists_eq (x : L) (hx : 0 < s x) :
    ∃ l p, p ∈ (c l).source ∧ c l p = x ∧ h l p = s x - r ∧ ∀ k, k ≠ l → σ k x ≤ 0 := by
  obtain ⟨l, hl⟩ := e.exists_pos x hx
  have h1 := (e.mem_target_iff l x).2 hl
  refine ⟨l, _, (c l).map_target h1, (c l).right_inv h1, ?_, fun k hk =>
    e.nonpos_of_pos l k x hk.symm hl⟩
  have h2 := e.time_apply l ((e.mem_source_iff l _).1 ((c l).map_target h1))
  rw [(c l).right_inv h1, ← e.eq_of_pos l x hl] at h2
  linarith

variable (hr : 0 < r)
include hr

omit [I'.Boundaryless] [J.Boundaryless] in
/-- The product of the cut-offs from the left half over an end. -/
theorem neckLeft_mul_eq (p : C k) : neckLeft (-(h k p / r)) * neckLeft (s (c k p) / r - 1) =
    neckLeft (-(h k p / r)) * neckLeft (h k p / r) := by
  rcases le_or_gt (h k p) (-r) with hp | hp
  · have h1 : h k p / r ≤ -1 := by rwa [div_le_iff₀ hr, neg_one_mul]
    rw [neckLeft_eq_zero (by linarith), zero_mul, zero_mul]
  · rw [e.eq_of_pos k _ (by rw [e.time_apply k hp]; linarith), e.time_apply k hp, add_div,
      div_self hr.ne', add_sub_cancel_right]

omit [I'.Boundaryless] [J.Boundaryless] in
/-- The squares of the cut-offs have the sum one. -/
theorem sum_sq [Fintype K] (x : L) :
    neckLeft (s x / r - 1) ^ 2 + ∑ k, neckLeft (1 - σ k x / r) ^ 2 = 1 := by
  have h0 (k : K) (hk : σ k x ≤ 0) : neckLeft (1 - σ k x / r) ^ 2 = 0 := by
    have := div_nonpos_of_nonpos_of_nonneg hk hr.le
    rw [neckLeft_eq_zero (by linarith), sq, zero_mul]
  rcases le_or_gt (s x) 0 with hx | hx
  · have := div_nonpos_of_nonpos_of_nonneg hx hr.le
    rw [neckLeft_eq_one (by linarith), Finset.sum_eq_zero fun k _ => h0 k (e.nonpos k x hx)]
    norm_num
  · obtain ⟨l, hl⟩ := e.exists_pos x hx
    rw [Finset.sum_eq_single l (fun k _ hk => h0 k (e.nonpos_of_pos l k x hk.symm hl))
      fun h1 => absurd (Finset.mem_univ l) h1, e.eq_of_pos l x hl]
    have h1 := neckLeft_mul_self_add (σ l x / r - 1)
    rwa [neckRight_eq, ← sq, ← sq, neg_sub] at h1

end IsEndFamily

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- The time at the points of the left half. -/
theorem LongNeck.apply_left_symm (X : LongNeck T' s T'' s' T r) {y : M} (hy : X.time y < r) :
    y ∈ X.left.target ∧ s (X.left.symm y) = X.time y + r := by
  have hl : y ∈ X.left.target := by rwa [X.isNeckHalf_left.target_eq]
  refine ⟨hl, ?_⟩
  have h4 := X.left.map_target hl
  rw [X.isNeckHalf_left.source_eq] at h4
  have h5 := X.isNeckHalf_left.apply_eq _ h4
  rw [X.left.right_inv hl] at h5
  linarith

/-- The infinite ends of both halves of the neck `X` are parts of the manifolds `C k`, in opposite
directions, which overlap as in the neck. -/
structure LongNeck.HasEnds (X : LongNeck T' s T'' s' T r) (T₀ : ∀ k, MetricFrame J (C k) n)
    (h h' : ∀ k, C k → ℝ) (c : ∀ k, OpenPartialHomeomorph (C k) L)
    (c' : ∀ k, OpenPartialHomeomorph (C k) R) (σ : K → L → ℝ) (σ' : K → R → ℝ) : Prop where
  left : IsEndFamily T' s T₀ h c σ r
  right : IsEndFamily T'' s' T₀ h' c' σ' r
  height_eq (k : K) (p : C k) : h' k p = -h k p
  apply_eq (k : K) (p : C k) : |h k p| < r → X.left (c k p) = X.right (c' k p)

namespace LongNeck.HasEnds

open FurtherProofs.InstantonKnot (Exchange abs_deriv_neckLeft_le neckRight_eq neckSlope)

variable {X : LongNeck T' s T'' s' T r} (e : X.HasEnds T₀ h h' c c' σ σ')
include e

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] [J.Boundaryless] in
theorem swap : X.swap.HasEnds T₀ h' h c' c σ' σ where
  left := e.right
  right := e.left
  height_eq k p := by rw [e.height_eq, neg_neg]
  apply_eq k p hp := by
    rw [e.height_eq, abs_neg] at hp
    exact (e.apply_eq k p hp).symm

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] [J.Boundaryless] in
/-- The cut-off on an end vanishes before the neck. -/
theorem neckLeft_symm_eq_zero (k : K) {y : M} (hy : X.time y ≤ -r) :
    neckLeft (1 - σ k (X.left.symm y) / r) = 0 := by
  have hr := X.pos
  have h1 := e.left.nonpos k (X.left.symm y) (by
    rw [(X.apply_left_symm (hy.trans_lt (by linarith))).2]
    linarith)
  have := div_nonpos_of_nonpos_of_nonneg h1 hr.le
  exact neckLeft_eq_zero (by linarith)

omit [I.Boundaryless] [I''.Boundaryless] [I'.Boundaryless] [J.Boundaryless] in
/-- The parts of an end in both halves agree. -/
theorem apply_symm_eq (k : K) (p : C k) (hp : |h k p| < r) :
    X.left.symm (X.right (c' k p)) = c k p := by
  rw [← e.apply_eq k p hp, X.left.left_inv]
  rw [X.isNeckHalf_left.source_eq]
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  have h3 := e.left.time_apply k h1
  show s (c k p) < 2 * r
  rw [e.left.eq_of_pos k _ (by linarith)]
  linarith

omit [I.Boundaryless] [I''.Boundaryless] [I'.Boundaryless] [J.Boundaryless] in
/-- The parts of the ends in the neck. -/
theorem exists_eq_left {y : M} (hy : |X.time y| < r) : ∃ l p, h l p = X.time y ∧
    (c l) p = X.left.symm y ∧ (c' l) p = X.right.symm y ∧ p ∈ (c l).source ∧ p ∈ (c' l).source := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  obtain ⟨hl, h3⟩ := X.apply_left_symm h2
  obtain ⟨l, p, hp, hpx, hh, -⟩ := e.left.exists_eq (X.left.symm y) (by linarith)
  have hh' : h l p = X.time y := by linarith
  have h6 : p ∈ (c' l).source := (e.right.mem_source_iff l p).2 (by rw [e.height_eq]; linarith)
  refine ⟨l, p, hh', hpx, ?_, hp, h6⟩
  have h7 := e.apply_eq l p (by rwa [hh'])
  rw [hpx, X.left.right_inv hl] at h7
  rw [h7, X.right.left_inv]
  rw [X.isNeckHalf_right.source_eq]
  have h8 := e.right.time_apply l ((e.right.mem_source_iff l p).1 h6)
  rw [e.height_eq] at h8
  show s' (c' l p) < 2 * r
  rw [e.right.eq_of_pos l _ (by linarith)]
  linarith

omit [I.Boundaryless] [I''.Boundaryless] in
/-- The middle of the neck is compact. -/
theorem isCompact_neck [Finite K] {a : ℝ} (ha : a < r) (hC : ∀ k, IsCompact {p | |h k p| ≤ a}) :
    IsCompact {y | |X.time y| ≤ a} := by
  refine IsCompact.of_isClosed_subset (isCompact_iUnion fun k => (hC k).image_of_continuousOn
    (f := fun p => X.left (c k p)) (X.left.continuousOn.comp ((c k).continuousOn.mono fun p hp =>
      (e.left.mem_source_iff k p).2 ?_) fun p hp => ?_))
        (isClosed_le X.isNeckTime.contMDiff.continuous.abs continuous_const) fun y hy => ?_
  · linarith [(abs_le.1 (show |h k p| ≤ a from hp)).1]
  · obtain ⟨h1, h2⟩ := abs_le.1 (show |h k p| ≤ a from hp)
    have h3 := e.left.time_apply k (p := p) (by linarith)
    rw [X.isNeckHalf_left.source_eq]
    show s (c k p) < 2 * r
    rw [e.left.eq_of_pos k _ (by linarith)]
    linarith
  · obtain ⟨l, p, hp, hpl, -⟩ := e.exists_eq_left (hy.trans_lt ha)
    refine mem_iUnion.2 ⟨l, p, show |h l p| ≤ a by rwa [hp], ?_⟩
    show X.left (c l p) = y
    rw [hpl, X.left.right_inv (X.apply_left_symm ((abs_le.1 hy).2.trans_lt ha)).1]

end LongNeck.HasEnds

section Lp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [MeasurableSpace E₀] [BorelSpace E₀] [∀ k, MeasurableSpace (C k)] [∀ k, BorelSpace (C k)]
  [∀ k, SigmaCompactSpace (C k)] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace IsEndFamily

open FurtherProofs.InstantonKnot (Exchange abs_deriv_neckLeft_le neckRight_eq neckSlope)

variable (e : IsEndFamily T' s T₀ h c σ r) (hr : 0 < r)

omit [SigmaCompactSpace L] [∀ (k : K), SigmaCompactSpace (C k)] in
/-- Different ends have nothing in common. -/
theorem cutLp_symm_cutLp_of_ne {k l : K} (hkl : k ≠ l) (f : Lp W 2 (T₀ l).volume) :
    (e.isSharedCutoff k hr).cutLp W ((e.isSharedCutoff l hr).symm.cutLp W f) = 0 := by
  refine MetricFrame.IsSharedCutoff.cutLp_cutLp_eq_zero _ _ (fun p => ?_) f
  by_cases hp : p ∈ (c k).source
  · have h1 := e.nonpos_of_pos k l _ hkl ((e.mem_target_iff k _).1 ((c k).map_source hp))
    rw [neckLeft_eq_zero (t := 1 - σ l (c k p) / r), mul_zero]
    have := div_nonpos_of_nonpos_of_nonneg h1 hr.le
    linarith
  · rw [(e.isSharedCutoff k hr).eq_zero hp, zero_mul]

end IsEndFamily

namespace LongNeck.HasEnds

open FurtherProofs.InstantonKnot (Exchange abs_deriv_neckLeft_le neckRight_eq neckSlope)

variable {X : LongNeck T' s T'' s' T r} (e : X.HasEnds T₀ h h' c c' σ σ') (k : K)

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [SigmaCompactSpace M] in
/-- Both ways from the manifold to `C k` agree. -/
theorem cutLp_cutLp (f : Lp W 2 T.volume) :
    (e.left.isSharedCutoff k X.pos).cutLp W (X.isSharedCutoff.cutLp W f) =
      (e.right.isSharedCutoff k X.pos).cutLp W (X.swap.isSharedCutoff.cutLp W f) := by
  refine Lp.ext ?_
  filter_upwards [X.isSharedCutoff.coeFn_cutLp_cutLp (e.left.isSharedCutoff k X.pos) f,
    X.swap.isSharedCutoff.coeFn_cutLp_cutLp (e.right.isSharedCutoff k X.pos) f] with p h1 h2
  rw [h1, h2, e.left.neckLeft_mul_eq k X.pos, e.right.neckLeft_mul_eq k X.pos, e.height_eq,
    neg_div, neg_neg, mul_comm]
  rcases lt_or_ge |h k p| r with hp | hp
  · exact congrArg (fun x => (_ : ℝ) • f x) (e.apply_eq k p hp)
  · have h3 : neckLeft (h k p / r) * neckLeft (-(h k p / r)) = 0 := by
      rcases le_abs'.1 hp with hp | hp
      · have : h k p / r ≤ -1 := by rwa [div_le_iff₀ X.pos, neg_one_mul]
        rw [neckLeft_eq_zero (t := -(h k p / r)) (by linarith), mul_zero]
      · have : 1 ≤ h k p / r := by rwa [le_div_iff₀ X.pos, one_mul]
        rw [neckLeft_eq_zero (by linarith), zero_mul]
    rw [h3, zero_smul, zero_smul]

omit [SigmaCompactSpace M] [SigmaCompactSpace L] [SigmaCompactSpace R]
  [∀ k, SigmaCompactSpace (C k)] in
/-- Both ways from `C k` to the manifold agree. -/
theorem cutLp_symm_cutLp_symm (f : Lp W 2 (T₀ k).volume) :
    X.isSharedCutoff.symm.cutLp W ((e.left.isSharedCutoff k X.pos).symm.cutLp W f) =
      X.swap.isSharedCutoff.symm.cutLp W ((e.right.isSharedCutoff k X.pos).symm.cutLp W f) := by
  have h0 {a : ℝ} (ha : a ≤ 0) : neckLeft (1 - a / r) = 0 := by
    have := div_nonpos_of_nonpos_of_nonneg ha X.pos.le
    exact neckLeft_eq_zero (by linarith)
  refine Lp.ext ?_
  filter_upwards [(e.left.isSharedCutoff k X.pos).symm.coeFn_cutLp_cutLp X.isSharedCutoff.symm f,
    (e.right.isSharedCutoff k X.pos).symm.coeFn_cutLp_cutLp X.swap.isSharedCutoff.symm f]
    with y h1 h2
  rw [h1, h2]
  rcases lt_or_ge |X.time y| r with hy | hy
  · obtain ⟨l, p, hp, hpl, hpr, hs, hs'⟩ := e.exists_eq_left hy
    show (_ * neckLeft (1 - σ k (X.left.symm y) / r)) • f ((c k).symm (X.left.symm y)) =
      (neckLeft (-X.time y / r) * neckLeft (1 - σ' k (X.right.symm y) / r)) •
        f ((c' k).symm (X.right.symm y))
    rw [← hpl, ← hpr]
    rcases eq_or_ne k l with rfl | hk
    · rw [(c k).left_inv hs, (c' k).left_inv hs', e.left.time_apply k ((e.left.mem_source_iff k p).1
        hs), e.right.time_apply k ((e.right.mem_source_iff k p).1 hs'), e.height_eq, hp, add_div,
        add_div, div_self X.pos.ne', mul_comm]
      congr 3 <;> ring
    · rw [h0 (e.left.nonpos_of_pos l k _ hk.symm ((e.left.mem_target_iff l _).1
        ((c l).map_source hs))), h0 (e.right.nonpos_of_pos l k _ hk.symm
          ((e.right.mem_target_iff l _).1 ((c' l).map_source hs'))), mul_zero, mul_zero, zero_smul,
            zero_smul]
  · rcases le_abs'.1 hy with hy | hy
    · have h3 := e.neckLeft_symm_eq_zero k hy
      have h4 : 1 ≤ -X.time y / r := by rwa [le_div_iff₀ X.pos, one_mul, le_neg]
      have h5 : neckLeft (X.swap.time y / r) = 0 := neckLeft_eq_zero (t := -X.time y / r)
        (by linarith)
      rw [h3, h5, mul_zero, zero_mul, zero_smul, zero_smul]
    · have h3 := e.swap.neckLeft_symm_eq_zero k (y := y) (neg_le_neg hy)
      have h4 : 1 ≤ X.time y / r := by rwa [le_div_iff₀ X.pos, one_mul]
      rw [neckLeft_eq_zero (t := X.time y / r) (by linarith), zero_mul, zero_smul]
      refine Eq.symm ?_
      rw [← zero_smul ℝ (f ((c' k).symm (X.right.symm y))), ← mul_zero (neckLeft (-X.time y / r)),
        ← h3]
      rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [SigmaCompactSpace L] in
/-- Both ways from the left half to the right one agree. -/
theorem cutLp_cutLp_symm [Fintype K] (g : Lp W 2 T'.volume) :
    X.swap.isSharedCutoff.cutLp W (X.isSharedCutoff.symm.cutLp W g) =
      ∑ k, (e.right.isSharedCutoff k X.pos).symm.cutLp W
        ((e.left.isSharedCutoff k X.pos).cutLp W g) := by
  have h0 {a : ℝ} (ha : a ≤ 0) : neckLeft (1 - a / r) = 0 := by
    have := div_nonpos_of_nonpos_of_nonneg ha X.pos.le
    exact neckLeft_eq_zero (by linarith)
  refine Lp.ext ?_
  filter_upwards [X.isSharedCutoff.symm.coeFn_cutLp_cutLp X.swap.isSharedCutoff g,
    Lp.coeFn_finsetSum Finset.univ fun k => (e.right.isSharedCutoff k X.pos).symm.cutLp W
        ((e.left.isSharedCutoff k X.pos).cutLp W g),
    ae_all_iff.2 fun k => (e.left.isSharedCutoff k X.pos).coeFn_cutLp_cutLp
      (e.right.isSharedCutoff k X.pos).symm g] with z h1 h2 h3
  have hr := X.pos
  rw [h1, h2, Finset.sum_apply, Finset.sum_congr rfl fun k _ => h3 k]
  rcases le_or_gt (s' z) 0 with hz | hz
  · rw [Finset.sum_eq_zero fun k _ => by rw [h0 (e.right.nonpos k z hz), zero_mul, zero_smul]]
    have h4 := X.isNeckHalf_right.apply_eq z (by linarith)
    have h5 : 1 ≤ X.time (X.right z) / r := by rw [le_div_iff₀ hr]; linarith
    show (_ * neckLeft (X.time (X.right z) / r)) • _ = _
    rw [neckLeft_eq_zero (t := X.time (X.right z) / r) (by linarith), mul_zero, zero_smul]
  · obtain ⟨l, p, hp, rfl, hh, hl⟩ := e.right.exists_eq z hz
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [h0 (hl k hk), zero_mul, zero_smul])
      fun h4 => absurd (Finset.mem_univ l) h4, (c' l).left_inv hp]
    have h5 := e.right.time_apply l ((e.right.mem_source_iff l p).1 hp)
    rw [e.height_eq] at hh h5
    have h6 : s' (c' l p) / r - 1 = -(h l p / r) := by
      field_simp
      linarith
    have h7 : 1 - σ' l (c' l p) / r = h l p / r := by
      rw [h5]
      field_simp
      ring
    show (neckLeft (s' (c' l p) / r - 1) * neckLeft (X.time (X.right (c' l p)) / r)) •
      g (X.left.symm (X.right (c' l p))) = _
    rw [h6, h7]
    rcases lt_or_ge (-r) (h l p) with h8 | h8
    · have h9 := X.isNeckHalf_right.apply_eq (c' l p) (by linarith)
      have h10 : X.time (X.right (c' l p)) = h l p := by linarith
      rw [h10, e.apply_symm_eq l p (abs_lt.2 ⟨h8, by linarith⟩), mul_comm]
    · have : h l p / r ≤ -1 := by rwa [div_le_iff₀ hr, neg_one_mul]
      rw [neckLeft_eq_zero (t := -(h l p / r)) (by linarith), zero_mul, mul_zero, zero_smul,
        zero_smul]

variable [Fintype K]

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] in
/-- Functions on the manifolds `C k` are glued from the parts in both halves. -/
theorem cutLp_sum_add (f : ∀ k, Lp W 2 (T₀ k).volume) :
    (e.right.isSharedCutoff k X.pos).cutLp W
        (∑ l, (e.right.isSharedCutoff l X.pos).symm.cutLp W (f l)) +
      (e.left.isSharedCutoff k X.pos).cutLp W
        (∑ l, (e.left.isSharedCutoff l X.pos).symm.cutLp W (f l)) = f k := by
  rw [map_sum, map_sum, Finset.sum_eq_single k (fun l _ hl =>
    e.right.cutLp_symm_cutLp_of_ne X.pos hl.symm _) fun h => absurd (Finset.mem_univ k) h,
    Finset.sum_eq_single k (fun l _ hl => e.left.cutLp_symm_cutLp_of_ne X.pos hl.symm _)
      fun h => absurd (Finset.mem_univ k) h]
  refine (e.right.isSharedCutoff k X.pos).symm.cutLp_symm_cutLp_add
    (e.left.isSharedCutoff k X.pos).symm (fun p => ?_) (f k)
  rw [e.height_eq, neg_div, neg_neg]
  have h1 := neckLeft_mul_self_add (h k p / r)
  rwa [neckRight_eq, ← sq, ← sq] at h1

omit [I''.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace L]
  [∀ (k : K), SigmaCompactSpace (C k)] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [SigmaCompactSpace R] in
/-- Functions on the left half are glued from the parts in the manifold and in its ends. -/
theorem cutLp_cutLp_symm_add (g : Lp W 2 T'.volume) :
    X.isSharedCutoff.cutLp W (X.isSharedCutoff.symm.cutLp W g) +
      ∑ k, (e.left.isSharedCutoff k X.pos).symm.cutLp W
        ((e.left.isSharedCutoff k X.pos).cutLp W g) = g := by
  have h0 : X.isSharedCutoff.cutLp W (X.isSharedCutoff.symm.cutLp W g) =ᵐ[T'.volume]
    fun x => neckLeft (s x / r - 1) ^ 2 • g x := X.isSharedCutoff.symm.coeFn_cutLp_symm_cutLp g
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (X.isSharedCutoff.cutLp W (X.isSharedCutoff.symm.cutLp W g))
    (∑ k, (e.left.isSharedCutoff k X.pos).symm.cutLp W
      ((e.left.isSharedCutoff k X.pos).cutLp W g)), h0,
    Lp.coeFn_finsetSum Finset.univ fun k => (e.left.isSharedCutoff k X.pos).symm.cutLp W
        ((e.left.isSharedCutoff k X.pos).cutLp W g),
    ae_all_iff.2 fun k => (e.left.isSharedCutoff k X.pos).coeFn_cutLp_symm_cutLp g]
    with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Finset.sum_apply, Finset.sum_congr rfl fun k _ => h4 k,
    ← Finset.sum_smul, ← add_smul, e.left.sum_sq X.pos, one_smul]

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [SigmaCompactSpace M] in
variable (W) in
/-- The laws for the pieces of square integrable functions. -/
private theorem arePieces_cutLp : InstantonKnot.ArePieces (X.isSharedCutoff.cutLp W)
    (X.isSharedCutoff.symm.cutLp W) (X.swap.isSharedCutoff.cutLp W)
    (X.swap.isSharedCutoff.symm.cutLp W) (fun k => (e.right.isSharedCutoff k X.pos).symm.cutLp W)
    (fun k => (e.right.isSharedCutoff k X.pos).cutLp W)
    (fun k => (e.left.isSharedCutoff k X.pos).symm.cutLp W)
    fun k => (e.left.isSharedCutoff k X.pos).cutLp W where
  add₁ := X.isSharedCutoff.cutLp_symm_cutLp_add X.swap.isSharedCutoff X.neckLeft_sq_add
  add₂ k := e.cutLp_sum_add k
  add₃ := e.cutLp_cutLp_symm_add
  add₄ := e.swap.cutLp_cutLp_symm_add
  comm₁₂ := e.cutLp_cutLp
  comm₂₁ := e.cutLp_symm_cutLp_symm
  comm₃₄ := e.cutLp_cutLp_symm
  comm₄₃ := e.swap.cutLp_cutLp_symm

variable (W) in
/-- **The pieces of square integrable functions.** -/
def lpExchange : Exchange ℝ (Lp W 2 T.volume) (∀ k, Lp W 2 (T₀ k).volume) (Lp W 2 T'.volume)
    (Lp W 2 T''.volume) := (e.arePieces_cutLp W).exchange

variable [T2Space M] [T2Space L] [T2Space R] [∀ k, T2Space (C k)] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {F'' : MetricBundle T'' V} {F₀ : ∀ k, MetricBundle (T₀ k) V}

/-- **The pieces of sections** of class `L²_1`. -/
def jetExchange (hl : F'.IsIdentification F X.left) (hr : F''.IsIdentification F X.right)
    (hc : ∀ k, (F₀ k).IsIdentification F' (c k)) (hc' : ∀ k, (F₀ k).IsIdentification F'' (c' k)) :
    Exchange ℝ F.jets (∀ k, (F₀ k).jets) F'.jets F''.jets :=
  ((e.arePieces_cutLp V).of_injective F.injective_jetValue (fun k => (F₀ k).injective_jetValue)
    F'.injective_jetValue F''.injective_jetValue (X.isSharedCutoff.jetValue_cutJets hl)
    (X.isSharedCutoff.symm.jetValue_cutJets hl.symm) (X.swap.isSharedCutoff.jetValue_cutJets hr)
    (X.swap.isSharedCutoff.symm.jetValue_cutJets hr.symm)
    (fun k => (e.right.isSharedCutoff k X.pos).symm.jetValue_cutJets (hc' k).symm)
    (fun k => (e.right.isSharedCutoff k X.pos).jetValue_cutJets (hc' k))
    (fun k => (e.left.isSharedCutoff k X.pos).symm.jetValue_cutJets (hc k).symm)
    fun k => (e.left.isSharedCutoff k X.pos).jetValue_cutJets (hc k)).exchange

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [SigmaCompactSpace M] in
/-- **The indices** of operators over a manifold and over its halves, whose ends are joined. -/
theorem index_add_sum_index [CompleteSpace W] (hl : F'.IsIdentification F X.left)
    (hr : F''.IsIdentification F X.right) (hc : ∀ k, (F₀ k).IsIdentification F' (c k))
    (hc' : ∀ k, (F₀ k).IsIdentification F'' (c' k)) {D : F.jets →L[ℝ] Lp W 2 T.volume}
    {D' : F'.jets →L[ℝ] Lp W 2 T'.volume} {D'' : F''.jets →L[ℝ] Lp W 2 T''.volume}
    {D₀ : ∀ k, (F₀ k).jets →L[ℝ] Lp W 2 (T₀ k).volume} (hD : IsFredholm D) (hD' : IsFredholm D')
    (hD'' : IsFredholm D'') (hD₀ : ∀ k, IsFredholm (D₀ k))
    (h1 : IsCompactOperator (D' ∘L X.isSharedCutoff.cutJets hl - X.isSharedCutoff.cutLp W ∘L D))
    (h2 : IsCompactOperator (D'' ∘L X.swap.isSharedCutoff.cutJets hr -
      X.swap.isSharedCutoff.cutLp W ∘L D))
    (h3 : ∀ k, IsCompactOperator (D' ∘L (e.left.isSharedCutoff k X.pos).symm.cutJets (hc k).symm -
      (e.left.isSharedCutoff k X.pos).symm.cutLp W ∘L D₀ k))
    (h4 : ∀ k, IsCompactOperator (D'' ∘L
      (e.right.isSharedCutoff k X.pos).symm.cutJets (hc' k).symm -
        (e.right.isSharedCutoff k X.pos).symm.cutLp W ∘L D₀ k)) :
    D.toLinearMap.index + ∑ k, (D₀ k).toLinearMap.index =
      D'.toLinearMap.index + D''.toLinearMap.index := by
  obtain ⟨h5, h6⟩ := FloerAnalysis.isFredholm_piMap D₀ hD₀
  rw [← h6]
  refine (e.jetExchange hl hr hc hc').index_add_index (e.lpExchange W) hD h5 hD' hD'' h1 h2 ?_ ?_
  · exact isCompactOperator_sum_comp_sub h3
  · exact isCompactOperator_sum_comp_sub h4

end LongNeck.HasEnds

end Lp

end FurtherProofs.Orbifold
