/-
Longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MovedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# Longer necks

A manifold with a neck of length `2 r` is given.  Its metric is changed in a part of the neck, and
the neck becomes longer by `a`.

* `FurtherProofs.InstantonKnot.LongNeck.longer X S a`: the metric for which the neck `X` is longer
  by `a`.
* `FurtherProofs.InstantonKnot.LongNeck.lengthen`: the longer neck.
* `FurtherProofs.InstantonKnot.LongNeck.isSmoothFamily_longer`: the metrics depend smoothly on the
  length.
-/

open scoped ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- The time on a part of the manifold, up to the sign, has a gradient of length at most one. -/
private theorem MetricFrame.IsIdentification.sum_sq_le {j : OpenPartialHomeomorph L M}
    (h : T'.IsIdentification T j) (hs : T'.IsNeckTime s) {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    {δ c : ℝ} (hδ : δ * δ = 1) (hj : ∀ x ∈ j.source, τ (j x) = δ * s x + c) {y : M}
    (hy : y ∈ j.target) : ∑ i, frameDeriv T.frame i τ y ^ 2 ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)
  have h1 := congrFun (congrFun (h.gradientSq_eq hτ hs.contMDiff hδ hx
    (eventually_of_mem (j.open_source.mem_nhds hx) hj)) i) i
  rwa [MetricFrame.gradientSq, Matrix.vecMulVec_apply, MetricFrame.gradientSq,
    Matrix.vecMulVec_apply, ← pow_two, ← pow_two] at h1

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (S : Slab r) (a : ℝ)

/-- **The metric for which the neck is longer by `a`.**  It is changed in the slab `S`. -/
def longer : T.Stretch :=
  X.isNeckTime.slowed (p := fun t => (S.left a).slowness (t + r))
    ((S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const))
      fun _ => (S.left a).slowness_pos _

/-- The metric on the left half. -/
theorem longer_left {x : L} (hx : x ∈ X.left.source) : (X.longer S a).toFun (X.left x) =
    (X.isNeckTime_left.slowed (S.left a).contDiff_slowness (S.left a).slowness_pos).toFun x := by
  have h := X.isNeckHalf_left
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
    h.apply_eq x (h.source_eq.subset hx), sub_add_cancel,
    h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff X.isNeckTime_left.contMDiff
      (δ := 1) (c := -r) (one_mul 1) hx]
  filter_upwards [X.left.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h.apply_eq y (h.source_eq.subset hy), one_mul, sub_eq_add_neg]

/-- The metric on the right half. -/
theorem longer_right {a : ℝ} (ha : 0 ≤ a) {x : R} (hx : x ∈ X.right.source) :
    (X.longer S a).toFun (X.right x) = (X.isNeckTime_right.slowed (S.right ha).contDiff_slowness
      (S.right ha).slowness_pos).toFun x := by
  have h := X.isNeckHalf_right
  have h1 (y : R) (hy : y ∈ X.right.source) : X.time (X.right y) = r - s' y := by
    linarith [h.apply_eq y (h.source_eq.subset hy)]
  have h2 : (S.right ha).slowness (s' x) = (S.left a).slowness (2 * r - s' x) := by
    have h3 := (((S.left a).hasDerivAt (2 * r - s' x)).comp (s' x)
      ((hasDerivAt_id (s' x)).const_sub (2 * r))).const_sub (2 * r + a)
    refine congrArg (·⁻¹) (h3.deriv.trans ?_)
    ring
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun, h2,
    h1 x hx, h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff
      X.isNeckTime_right.contMDiff (δ := -1) (c := r) (by norm_num) hx,
    show r - s' x + r = 2 * r - s' x by ring]
  filter_upwards [X.right.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h1 y hy]
  ring

/-- Off the slab the metric does not change. -/
theorem longer_eq_one {a : ℝ} (ha : 0 ≤ a) {y : M} (hy : X.time y + r ∉ Ioo S.lower S.upper) :
    (X.longer S a).toFun y = 1 :=
  MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (S.slowness_eq_one ha hy)

theorem longer_zero : X.longer S 0 = 1 := by
  refine MetricFrame.Stretch.ext (funext fun y => ?_)
  refine MetricFrame.IsNeckTime.slowed_eq_one _ _ _ ?_
  rw [TimeChange.slowness, show (S.left 0).toFun = id from funext S.flow_zero, deriv_id, inv_one]

/-- **The metrics depend smoothly on the length** of the neck. -/
theorem isSmoothFamily_longer : MetricFrame.IsSmoothFamily (X.longer S) := by
  refine X.isNeckTime.isSmoothFamily_slowed (p := fun a t => (S.left a).slowness (t + r)) ?_
    (fun a => (S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const)) fun a t =>
      (S.left a).slowness_pos _
  refine ContDiff.inv ?_ fun q => ((S.left q.1).deriv_pos _).ne'
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (S.flow q.1) (q.2 + r) :=
    ContDiff.fderiv (f := fun q t => S.flow q.1 t) (S.contDiff_flow.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) (contDiff_snd.add contDiff_const)
        (by simp)
  exact h1.clm_apply contDiff_const

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {K : Type*} {Φ : K → T'.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {B : ∀ k, MetricBundle (Φ k).frame V} {X}
  (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target))
  (hs : IsEndTime Φ s) (κ : TimeChange) {G : T.Stretch}
  (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x)

/-- One half of a longer neck. -/
def longerHalf : OpenPartialHomeomorph L M :=
  (hs.moved hΦ κ).toOpenPartialHomeomorph.symm.trans X.left

include hG in
theorem isIdentification_longerHalf (hF : F'.IsIdentification F X.left)
    (hB : ∀ k, (B k).cylinder.IsIdentification F' (Φ k).map) :
    F'.IsIdentification (F.stretch G) (X.longerHalf hΦ hs κ) :=
  (hs.isIdentification_moved hΦ κ hB).symm.trans (hF.stretch hG)

theorem longerHalf_apply (x : L) : X.longerHalf hΦ hs κ x = X.left (moveEnds Φ κ.symm x) := rfl

theorem longerHalf_moveEnds (x : L) : X.longerHalf hΦ hs κ (moveEnds Φ κ x) = X.left x :=
  congrArg X.left (moveEnds_symm hΦ κ x)

theorem mem_source_longerHalf {x : L} :
    x ∈ (X.longerHalf hΦ hs κ).source ↔ s x < κ.toFun (2 * r) := by
  have h1 : x ∈ (X.longerHalf hΦ hs κ).source ↔ moveEnds Φ κ.symm x ∈ X.left.source := by
    rw [longerHalf, OpenPartialHomeomorph.trans_source]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [h1, X.isNeckHalf_left.source_eq]
  show s _ < _ ↔ _
  rw [apply_moveEnds hΦ κ.symm hs, ← κ.strictMono.lt_iff_lt]
  show κ.toFun (κ.invFun _) < _ ↔ _
  rw [κ.right_inv]

theorem target_longerHalf : (X.longerHalf hΦ hs κ).target = X.left.target := by
  rw [longerHalf, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

/-- The half as a part of a Riemannian manifold. -/
private theorem isNeckHalf_longerHalf (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x) {τ : M → ℝ} {ℓ : ℝ}
    (hℓ : κ.toFun (2 * r) = 2 * ℓ) (hτ : ∀ y, τ y = κ.toFun (X.time y + r) - ℓ) :
    T'.IsNeckHalf (T.stretch G) (X.longerHalf hΦ hs κ) s τ ℓ where
  toIsIdentification := (isIdentification_longerHalf hΦ hs κ hG
    (X.isNeckHalf_left.toIsIdentification.trivial (V := ℝ))
      (B := fun k => MetricBundle.trivial (Φ k).frame ℝ) fun k => by
        rw [MetricBundle.cylinder_trivial]
        exact (Φ k).isIdentification.trivial).toIsIdentification
  source_eq := by
    ext x
    rw [mem_source_longerHalf, hℓ]
    rfl
  target_eq := by
    ext y
    rw [target_longerHalf, X.isNeckHalf_left.target_eq]
    show X.time y < r ↔ τ y < ℓ
    rw [hτ, sub_lt_iff_lt_add, ← two_mul, ← hℓ, κ.strictMono.lt_iff_lt]
    constructor <;> intro h <;> linarith
  apply_eq x hx := by
    have h1 : s (moveEnds Φ κ.symm x) = κ.invFun (s x) := apply_moveEnds hΦ κ.symm hs x
    have h2 : κ.invFun (s x) < 2 * r := by
      rwa [← κ.strictMono.lt_iff_lt, κ.right_inv, hℓ]
    rw [longerHalf_apply, hτ, X.isNeckHalf_left.apply_eq _ (h1.trans_lt h2), sub_add_cancel, h1,
      κ.right_inv]

end Half

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {K K' : Type*}
  {Φ : K → T'.End J} {Φ' : K' → T''.End J'} {X} {a}
  (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)) (hs : IsEndTime Φ s)
  (hΦ' : Pairwise (Function.onFun Disjoint fun k => (Φ' k).map.target)) (hs' : IsEndTime Φ' s')
  (ha : 0 ≤ a)

include ha in
/-- The left half of the longer neck. -/
private theorem isNeckHalf_longer_left : T'.IsNeckHalf (T.stretch (X.longer S a))
    (X.longerHalf hΦ hs (S.left a)) s (fun y => S.flow a (X.time y + r) - (r + a / 2))
      (r + a / 2) :=
  isNeckHalf_longerHalf _ _ _ (fun _ => X.longer_left S a) (by
    rw [Slab.left_toFun, S.flow_of_ge ha S.le]
    ring) fun y => rfl

/-- The right half of the longer neck. -/
private theorem isNeckHalf_longer_right : T''.IsNeckHalf (T.stretch (X.longer S a))
    (X.swap.longerHalf hΦ' hs' (S.right ha)) s'
      (fun y => -(S.flow a (X.time y + r) - (r + a / 2))) (r + a / 2) :=
  isNeckHalf_longerHalf (X := X.swap) _ _ _ (fun _ => X.longer_right S ha) (by
    rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
    ring) fun y => by
      rw [Slab.right_toFun, swap_time, show 2 * r - (-X.time y + r) = X.time y + r by ring]
      ring

include hΦ hs hΦ' hs' ha in
/-- The time on the longer neck. -/
private theorem isNeckTime_longer : (T.stretch (X.longer S a)).IsNeckTime fun y =>
    S.flow a (X.time y + r) - (r + a / 2) := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ fun y => S.flow a (X.time y + r) - (r + a / 2) :=
    ((S.left a).contDiff_toFun.contMDiff.comp (X.isNeckTime.contMDiff.add contMDiff_const)).sub
      contMDiff_const
  have h1 := isNeckHalf_longer_left (X := X) S hΦ hs ha
  have h2 := isNeckHalf_longer_right (X := X) S hΦ' hs' ha
  refine ⟨h0, fun y => ?_⟩
  rcases lt_or_ge (S.flow a (X.time y + r) - (r + a / 2)) (r + a / 2) with hy | hy
  · exact h1.toIsIdentification.sum_sq_le X.isNeckTime_left h0 (one_mul 1) (c := -(r + a / 2))
      (fun x hx => by rw [h1.apply_eq x (h1.source_eq.subset hx), one_mul, sub_eq_add_neg])
        (h1.target_eq.superset hy)
  · refine h2.toIsIdentification.sum_sq_le X.isNeckTime_right h0 (δ := -1) (c := r + a / 2)
      (by norm_num) (fun x hx => ?_) (h2.target_eq.superset ?_)
    · linarith [h2.apply_eq x (h2.source_eq.subset hx)]
    · show -(S.flow a (X.time y + r) - (r + a / 2)) < r + a / 2
      linarith [X.pos]

variable (X) in
/-- **The longer neck.** -/
def lengthen : LongNeck T' s T'' s' (T.stretch (X.longer S a)) (r + a / 2) where
  left := X.longerHalf hΦ hs (S.left a)
  right := X.swap.longerHalf hΦ' hs' (S.right ha)
  time y := S.flow a (X.time y + r) - (r + a / 2)
  pos := by linarith [X.pos]
  isNeckTime := isNeckTime_longer S hΦ hs hΦ' hs' ha
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right
  isNeckHalf_left := isNeckHalf_longer_left S hΦ hs ha
  isNeckHalf_right := isNeckHalf_longer_right S hΦ' hs' ha

/-- Two ends which are joined in the neck are joined in the longer neck. -/
theorem lengthen_left_map {k : K} {k' : K'} {y : (Φ k).Slice} {z : (Φ' k').Slice}
    (h : ∀ t ∈ Ioo 3 (2 * r + 3), X.left ((Φ k).map ((Φ k).sign * t, y)) =
      X.right ((Φ' k').map ((Φ' k').sign * (2 * r + 6 - t), z))) {t : ℝ}
    (ht : t ∈ Ioo 3 (2 * (r + a / 2) + 3)) :
    (X.lengthen S hΦ hs hΦ' hs' ha).left ((Φ k).map ((Φ k).sign * t, y)) =
      (X.lengthen S hΦ hs hΦ' hs' ha).right
        ((Φ' k').map ((Φ' k').sign * (2 * (r + a / 2) + 6 - t), z)) := by
  have h0 : S.flow (-a) (t - 3) < 2 * r := by
    rw [← (S.left a).strictMono.lt_iff_lt]
    simp only [Slab.left_toFun]
    rw [S.flow_flow_neg, S.flow_of_ge ha S.le]
    linarith [ht.2]
  have h1 : 0 < S.flow (-a) (t - 3) :=
    (S.left a).symm.lt_toFun (c := 0) (t := t - 3) le_rfl (by linarith [ht.1])
  have h2 := moveEnds_map hΦ (S.left a).symm k
    (((Φ k).mem_source_sign_mul y).2 (show 0 < t by linarith [ht.1]))
  have h3 := moveEnds_map hΦ' (S.right ha).symm k'
    (((Φ' k').mem_source_sign_mul z).2 (show 0 < 2 * (r + a / 2) + 6 - t by linarith [ht.2]))
  refine (congrArg X.left (h2.trans (congrArg _ ?_))).trans ((h (S.flow (-a) (t - 3) + 3)
    ⟨by linarith, by linarith⟩).trans (congrArg X.right (h3.trans (congrArg _ ?_))).symm)
  · refine Prod.ext ?_ rfl
    show (Φ k).sign * (S.flow (-a) ((Φ k).sign * ((Φ k).sign * t) - 3) + 3) = _
    rw [(Φ k).sign_mul]
  · refine Prod.ext ?_ rfl
    show (Φ' k').sign * (2 * r - S.flow (-a) (2 * r + a -
      ((Φ' k').sign * ((Φ' k').sign * (2 * (r + a / 2) + 6 - t)) - 3)) + 3) = _
    rw [(Φ' k').sign_mul, show 2 * r + a - (2 * (r + a / 2) + 6 - t - 3) = t - 3 by ring]
    ring

end Ends

end LongNeck

end FurtherProofs.InstantonKnot
