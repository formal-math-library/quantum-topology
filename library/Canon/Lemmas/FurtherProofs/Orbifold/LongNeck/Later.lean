/-
Long necks whose time starts later.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic

/-!
# A later start of long necks

If the times on the halves of a long neck start later, the neck is shorter, and the halves are
smaller.

## Main definitions

* `FurtherProofs.Orbifold.IsLaterTime a s₀ s`: the time `s` starts later than `s₀`.
* `FurtherProofs.Orbifold.LongNeck.later`: the shorter neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- The time `s` starts by `a` later than `s₀`. -/
structure IsLaterTime {L : Type*} (a : ℝ) (s₀ s : L → ℝ) : Prop where
  eq_sub (x : L) : a ≤ s₀ x → s x = s₀ x - a
  nonpos (x : L) : s₀ x ≤ a → s x ≤ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s s₀ : L → ℝ}
  {s' s₀' : R → ℝ} {σ : M → ℝ} {r a : ℝ}

/-- The time on a part, up to the sign, is a time on the whole. -/
private theorem isNeckTime_aux {j : OpenPartialHomeomorph L M} (hj : T'.IsIdentification T j)
    (hs : T'.IsNeckTime s) {δ c : ℝ} (hδ : δ ^ 2 = 1) (hσ : ∀ x ∈ j.source, σ (j x) = δ * s x + c)
    {x : L} (hx : x ∈ j.source) :
    IsSmoothFunctionAt I σ (j x) ∧ ∑ i, T.frameDeriv i σ (j x) ^ 2 ≤ 1 := by
  have h1 : σ =ᶠ[𝓝 (j x)] fun y => δ * s (j.symm y) + c := by
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
    rw [← hσ _ (j.map_target hy), j.right_inv hy]
  have h2 : IsSmoothFunctionAt I σ (j x) := by
    have h3 : IsSmoothFunction I' fun z => δ * s z + c :=
      (contMDiff_const.mul hs.contMDiff).add contMDiff_const
    refine IsSmoothFunctionAt.congr_of_eventuallyEq ((hj.symm.isSmoothFunctionAt_comp_iff
      (j.map_source hx)).2 (h3.isSmoothFunctionAt _)) h1
  refine ⟨h2, (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)⟩
  have h3 : σ ∘ j =ᶠ[𝓝 x] fun z => δ * s z + c := by
    filter_upwards [j.open_source.mem_nhds hx] with z hz using hσ z hz
  have h4 : HasDerivAt (fun t => δ * t + c) δ (s x) := by
    simpa using ((hasDerivAt_id (s x)).const_mul δ).add_const c
  rw [← hj.frameDeriv_comp hx i h2.isDiffFunctionAt, T'.frameDeriv_congr i h3]
  have h5 := T'.frameDeriv_comp_real i h4.differentiableAt (hs.contMDiff.isDiffFunctionAt _)
  rw [h4.deriv] at h5
  refine (congrArg (· ^ 2) h5).trans ?_
  rw [mul_pow, hδ, one_mul]

namespace LongNeck

variable (X : LongNeck T' s₀ T'' s₀' T (r + a))

/-- The time on the shorter neck. -/
private def laterTime (s : L → ℝ) (s' : R → ℝ) (y : M) : ℝ :=
  if X.time y ≤ 0 then s (X.left.symm y) - r else r - s' (X.right.symm y)

private theorem exists_left {y : M} (hy : X.time y < r + a) :
    ∃ x ∈ X.left.source, X.left x = y ∧ X.time y = s₀ x - (r + a) := by
  have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq ▸ hy
  have h2 := X.left.map_target h1
  have h3 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.le h2)
  rw [X.left.right_inv h1] at h3
  exact ⟨_, h2, X.left.right_inv h1, h3⟩

variable (hr : 0 < r) (ha : 0 ≤ a) (h : IsLaterTime a s₀ s) (h' : IsLaterTime a s₀' s')
include hr ha h h'

/-- The left half of the shorter neck. -/
private theorem isNeckHalf_aux (hs : Continuous s)
    (h1 : ∀ x ∈ X.left.source, s x < 2 * r → σ (X.left x) = s x - r)
    (h2 : ∀ x ∈ X.right.source, s' x < 2 * r → σ (X.right x) = r - s' x) :
    T'.IsNeckHalf T (X.left.restrOpen {x | s x < 2 * r} (isOpen_lt hs continuous_const)) s σ
      r := by
  have hX := X.isNeckHalf_left
  have hs₀ {x : L} (hx : s x < 2 * r) : x ∈ X.left.source := by
    rw [hX.source_eq]
    by_contra! h3
    have h3 : 2 * (r + a) ≤ s₀ x := not_lt.1 h3
    linarith [h.eq_sub x (by linarith)]
  refine ⟨hX.toIsIdentification.restrOpen _, inter_eq_right.2 fun x hx => hs₀ hx, ?_,
    fun x hx => h1 x (hs₀ hx) hx⟩
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h3 := h1 _ (X.left.map_target hy.1) hy.2
    have h4 : s (X.left.symm y) < 2 * r := hy.2
    rw [X.left.right_inv hy.1] at h3
    show σ y < r
    linarith
  · have hy : σ y < r := hy
    have h3 : X.time y < r := by
      by_contra! h3
      obtain ⟨x, hx, rfl, h4⟩ := X.swap.exists_left (y := y) (show -X.time y < r + a by linarith)
      have h4 : -X.time (X.right x) = s₀' x - (r + a) := h4
      have h5 : X.time (X.right x) = X.time (X.swap.left x) := rfl
      have h5 := h'.nonpos x (by linarith)
      have h6 := h2 x hx (by linarith)
      have h6 : σ (X.swap.left x) = _ := h6
      linarith
    obtain ⟨x, hx, rfl, h4⟩ := X.exists_left (y := y) (by linarith)
    refine ⟨X.left.map_source hx, ?_⟩
    rw [mem_preimage, X.left.left_inv hx]
    show s x < _
    rcases le_total (s₀ x) a with h5 | h5
    · linarith [h.nonpos x h5]
    · linarith [h.eq_sub x h5]

private theorem laterTime_left {x : L} (hx : x ∈ X.left.source) (hx' : s x < 2 * r) :
    X.laterTime s s' (X.left x) = s x - r := by
  have h1 := X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)
  rw [laterTime, X.left.left_inv hx]
  split_ifs with h2
  · rfl
  · obtain ⟨z, hz, hz', h3⟩ := X.swap.exists_left (y := X.left x)
      (show -X.time (X.left x) < r + a by linarith)
    have h3 : -X.time (X.left x) = s₀' z - (r + a) := h3
    have h4 := h.eq_sub x (by linarith)
    rw [← hz']
    show r - s' (X.right.symm (X.right z)) = _
    rw [X.right.left_inv hz, h'.eq_sub z (by linarith), h4]
    linarith

private theorem laterTime_right {x : R} (hx : x ∈ X.right.source) (hx' : s' x < 2 * r) :
    X.laterTime s s' (X.right x) = r - s' x := by
  have h1 := X.isNeckHalf_right.apply_eq x (X.isNeckHalf_right.source_eq.le hx)
  rw [laterTime, X.right.left_inv hx]
  split_ifs with h2
  · obtain ⟨z, hz, hz', h3⟩ := X.exists_left (y := X.right x) (by linarith)
    have h4 := h'.eq_sub x (by linarith)
    rw [← hz', X.left.left_inv hz, h.eq_sub z (by linarith), h4]
    linarith
  · rfl

/-- **The shorter neck.** -/
@[simps left right]
def later (hs : T'.IsNeckTime s) (hs' : T''.IsNeckTime s') : LongNeck T' s T'' s' T r :=
  have hl := X.isNeckHalf_aux hr ha h h' hs.contMDiff.continuous (σ := X.laterTime s s')
    (fun _ => X.laterTime_left hr ha h h') fun _ => X.laterTime_right hr ha h h'
  have hl' := X.swap.isNeckHalf_aux hr ha h' h hs'.contMDiff.continuous
    (σ := fun y => -X.laterTime s s' y)
    (fun _ hx hx' => (congrArg Neg.neg (X.laterTime_right hr ha h h' hx hx')).trans (neg_sub _ _))
      fun _ hx hx' => (congrArg Neg.neg (X.laterTime_left hr ha h h' hx hx')).trans (neg_sub _ _)
  have h1 (y : M) : IsSmoothFunctionAt I (X.laterTime s s') y ∧
      ∑ i, T.frameDeriv i (X.laterTime s s') y ^ 2 ≤ 1 := by
    rcases lt_or_ge (X.laterTime s s' y) r with h2 | h2
    · have h3 := hl.target_eq.ge h2
      have h4 := isNeckTime_aux hl.toIsIdentification hs (one_pow 2) (c := -r)
        (fun x hx => (hl.apply_eq x hx.2).trans (by ring)) (OpenPartialHomeomorph.map_target _ h3)
      rwa [OpenPartialHomeomorph.right_inv _ h3] at h4
    · have h3 := hl'.target_eq.ge (show -X.laterTime s s' y < r by linarith)
      have h4 := isNeckTime_aux hl'.toIsIdentification hs' (neg_one_sq) (c := r)
        (fun x hx => (neg_eq_iff_eq_neg.1 (hl'.apply_eq x hx.2)).trans (by ring))
          (OpenPartialHomeomorph.map_target _ h3)
      rwa [OpenPartialHomeomorph.right_inv _ h3] at h4
  { left := X.left.restrOpen {x | s x < 2 * r} (isOpen_lt hs.contMDiff.continuous
      continuous_const)
    right := X.right.restrOpen {x | s' x < 2 * r} (isOpen_lt hs'.contMDiff.continuous
      continuous_const)
    time := X.laterTime s s'
    pos := hr
    isNeckTime := ⟨isSmoothFunction_iff.2 fun y => (h1 y).1, fun y => (h1 y).2⟩
    isNeckTime_left := hs
    isNeckTime_right := hs'
    isNeckHalf_left := hl
    isNeckHalf_right := hl' }

end LongNeck

end FurtherProofs.Orbifold
