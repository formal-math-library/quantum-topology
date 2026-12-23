/-
Metrics and perturbations which are joined in a long neck, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Later

/-!
# Joined data over orbifolds

On an orbifold with a long neck a metric and a perturbation may be given on the halves.  Near the
middle of the neck they belong to both halves.  So at connections they are determined by the metrics
and the perturbations on the halves.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.IsHalfAt`: the data on the left half, up to a last part of it.
* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt`: data which are joined from two.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt.coincidesAt`: **joined data are determined by the
  halves**.
* `FurtherProofs.Orbifold.LongNeck.IsGluedProblem.isJoinedAt`: problems which are glued in a
  shorter neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]
  [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r a c : ℝ}
  {Λ Λ₁ Λ' Λ₁' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁']
  [NormedSpace ℝ Λ₁'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- Data which agree at connections in the frames of another metric. -/
theorem Family.CoincidesAt.of_stretch [I.Boundaryless] [T2Space M]
    {P : Family F Λ} {l : Λ} {Q : Family F Λ₁} {m : Λ₁} {G : T.Stretch} {K : Set M}
    {hK : IsCompact K} {hG : ∀ x ∉ K, G.toFun x = 1}
    (h : (P.stretch hK hG).CoincidesAt l (Q.stretch hK hG) m) : P.CoincidesAt l Q m := by
  refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A hA => ?_⟩
  · have h1 : (P.metric l).toFun x * (G.toFun x)⁻¹ = (Q.metric m).toFun x * (G.toFun x)⁻¹ :=
      congrArg (fun G' => G'.toFun x) h.1
    have h2 := (G.det_pos x).ne'.isUnit
    rw [← Matrix.nonsing_inv_mul_cancel_right _ ((P.metric l).toFun x) h2, h1,
      Matrix.nonsing_inv_mul_cancel_right _ _ h2]
  · rw [← P.term_stretch hK hG, ← Q.term_stretch hK hG]
    exact h.2 _ ((F.isConnection_components G).2 hA)

namespace LongNeck

/-- On the left half, up to its last part of the length `c`, the family `P` for the parameter `l` is
the family `P'` for the parameter `l'`.  Before the time `c` the term may depend on the whole
connection up to this time. -/
structure IsHalfAt (X : LongNeck T' s T'' s' T r) (c : ℝ) (P : Family F Λ) (l : Λ)
    (P' : Family F' Λ') (l' : Λ') : Prop where
  metric_eq {x : L} : s x < 2 * r - c → (P.metric l).toFun (X.left x) = (P'.metric l').toFun x
  term_eq {A : M → FormSpace} {A' : L → FormSpace} {x : L} : F.IsConnection A →
    F'.IsConnection A' → s x < 2 * r - c →
      (∀ y, max c (s y) = max c (s x) → A (X.left y) = A' y) →
        P.term l A (X.left x) = P'.term l' A' x

variable {X : LongNeck T' s T'' s' T r} {P : Family F Λ} {l : Λ} {Q : Family F Λ₁} {m : Λ₁}
  {P' : Family F' Λ'} {l' : Λ'} {Q' : Family F' Λ₁'} {m' : Λ₁'}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₁]
  [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] in
/-- A connection is carried to the manifold on the left, up to a time on the left half. -/
theorem exists_isConnection [I₁.Boundaryless] [I.Boundaryless] [T2Space L]
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {A : M → FormSpace}
    (hA : F.IsConnection A) (hc : c < 2 * r) :
    ∃ A', F'.IsConnection A' ∧ ∀ x, s x ≤ c → A (X.left x) = A' x := by
  obtain ⟨A', hA', h⟩ := QuaternionBundle.exists_isConnection_comp hX hA
    (isClosed_le X.isNeckTime_left.contMDiff.continuous (continuous_const (y := c)))
    fun x (hx : s x ≤ c) => X.isNeckHalf_left.source_eq.ge (hx.trans_lt hc)
  exact ⟨A', hA', fun x hx => (h x hx).self_of_nhds.symm⟩

namespace IsHalfAt

variable (h : X.IsHalfAt c P l P' l')
include h

theorem mono {d : ℝ} (hd : c ≤ d) : X.IsHalfAt d P l P' l' := by
  refine ⟨fun hx => h.metric_eq (by linarith), fun hA hA' hx hAA' =>
    h.term_eq hA hA' (by linarith) fun y hy => hAA' y ?_⟩
  rw [← max_eq_left hd, max_assoc, hy, max_assoc]

theorem congr (h' : P'.CoincidesAt l' Q' m') : X.IsHalfAt c P l Q' m' :=
  ⟨fun hx => (h.metric_eq hx).trans (by rw [h'.1]), fun hA hA' hx hAA' =>
    (h.term_eq hA hA' hx hAA').trans (congrFun (h'.2 _ hA') _)⟩

theorem congr_whole (h' : P.CoincidesAt l Q m) : X.IsHalfAt c Q m P' l' :=
  ⟨fun hx => h'.1 ▸ h.metric_eq hx, fun hA hA' hx hAA' =>
    (congrFun (h'.2 _ hA) _).symm.trans (h.term_eq hA hA' hx hAA')⟩

/-- The data up to the middle of the neck are those of the left half. -/
private theorem eq_of_time_nonpos [I₁.Boundaryless] [I.Boundaryless] [T2Space L]
    (h' : X.IsHalfAt c Q m P' l')
    (hc : c < r) (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {y : M}
    (hy : X.time y ≤ 0) : (P.metric l).toFun y = (Q.metric m).toFun y ∧
      ∀ A, F.IsConnection A → P.term l A y = Q.term m A y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y := by
    have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.superset (hy.trans_lt X.pos)
    exact ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
  have hxr : s x ≤ r := by
    rw [X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)] at hy
    linarith
  have hx' : s x < 2 * r - c := by linarith
  refine ⟨(h.metric_eq hx').trans (h'.metric_eq hx').symm, fun A hA => ?_⟩
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith [X.pos])
  have h1 (z : L) (hz : max c (s z) = max c (s x)) : A (X.left z) = A' z :=
    hAA' z ((le_max_right _ _).trans (hz.trans_le (max_le hc.le hxr)))
  exact (h.term_eq hA hA' hx' h1).trans (h'.term_eq hA hA' hx' h1).symm

end IsHalfAt

/-- The left half of a shorter neck. -/
private theorem IsHalfProblem.isHalfAt [I.Boundaryless] [I₁.Boundaryless] {s₀ : L → ℝ}
    {s₀' : R → ℝ} {Y : LongNeck T' s₀ T'' s₀' T (r + a)} (hX : ∀ x, X.left x = Y.left x)
    (h : IsLaterTime a s₀ s) {Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (hP : X.IsHalfProblem (P.problem c) (P'.problem c') π ϖ) (l : Λ) :
    Y.IsHalfAt a P l P' (π l) := by
  have h1 {x : L} (hx : s₀ x < 2 * (r + a) - a) : s x < 2 * r := by
    rcases le_total a (s₀ x) with h2 | h2
    · linarith [h.eq_sub x h2]
    · linarith [h.nonpos x h2, X.pos]
  have h2 (x : L) : max 0 (s x) = max a (s₀ x) - a := by
    rcases le_total a (s₀ x) with h3 | h3
    · rw [h.eq_sub x h3, max_eq_right h3, max_eq_right (sub_nonneg.2 h3)]
    · rw [max_eq_left (h.nonpos x h3), max_eq_left h3, sub_self]
  refine ⟨fun hx => hX _ ▸ hP.metric_eq l (h1 hx), fun hA hA' hx hAA' => hX _ ▸
    hP.term_eq l hA hA' (h1 hx) fun y hy => hX _ ▸ hAA' y ?_⟩
  rw [h2, h2] at hy
  exact sub_left_injective hy

variable [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  {P'' : Family F'' Λ''} {l'' : Λ''}

/-- The family `P` for the parameter `l` is **joined** in the neck `X` from the families `P'` and
`P''` for the parameters `l'` and `l''`. -/
def IsJoinedAt (X : LongNeck T' s T'' s' T r) (P : Family F Λ) (l : Λ) (P' : Family F' Λ') (l' : Λ')
    (P'' : Family F'' Λ'') (l'' : Λ'') : Prop :=
  ∃ c, 0 ≤ c ∧ c < r ∧ X.IsHalfAt c P l P' l' ∧ X.swap.IsHalfAt c P l P'' l''

namespace IsJoinedAt

variable (h : X.IsJoinedAt P l P' l' P'' l'')
include h

theorem swap : X.swap.IsJoinedAt P l P'' l'' P' l' := by
  obtain ⟨c, hc, hcr, h1, h2⟩ := h
  exact ⟨c, hc, hcr, h2, X.swap_swap.symm ▸ h1⟩

/-- Data which agree at connections are joined in the same way. -/
theorem congr_left (h' : P'.CoincidesAt l' Q' m') : X.IsJoinedAt P l Q' m' P'' l'' := by
  obtain ⟨c, hc, hcr, h1, h2⟩ := h
  exact ⟨c, hc, hcr, h1.congr h', h2⟩

/-- **Joined data are determined by the halves**, at connections. -/
theorem coincidesAt [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [T2Space L] [T2Space R]
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (h' : X.IsJoinedAt Q m P' l' P'' l'') : P.CoincidesAt l Q m := by
  obtain ⟨c, -, hc, h1, h2⟩ := h
  obtain ⟨c', -, hc', h1', h2'⟩ := h'
  have key (y : M) : (P.metric l).toFun y = (Q.metric m).toFun y ∧
      ∀ A, F.IsConnection A → P.term l A y = Q.term m A y := by
    rcases le_total (X.time y) 0 with hy | hy
    · exact (h1.mono (le_max_left _ _)).eq_of_time_nonpos (h1'.mono (le_max_right _ _))
        (max_lt hc hc') hX hy
    · exact (h2.mono (le_max_left _ _)).eq_of_time_nonpos (h2'.mono (le_max_right _ _))
        (max_lt hc hc') hX' (neg_nonpos.2 hy)
  exact ⟨MetricFrame.Stretch.ext (funext fun y => (key y).1),
    fun A hA => funext fun y => (key y).2 A hA⟩

end IsJoinedAt

section Shorter

variable [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] {s₀ : L → ℝ} {s₀' : R → ℝ}
  {Y : LongNeck T' s₀ T'' s₀' T (r + a)} {ha : 0 ≤ a} {hr : 0 < r} {h : IsLaterTime a s₀ s}
  {h' : IsLaterTime a s₀' s'} {hs : T'.IsNeckTime s} {hs' : T''.IsNeckTime s'} {Φ' Φ'' : Type*}
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {P : Family F (Λ' × Λ'')} {c : Λ' × Λ'' → (M → FormSpace) → Φ' × Φ''}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  (hP : (Y.later hr ha h h' hs hs').IsGluedProblem (P.problem c) (P'.problem c') (P''.problem c''))
include hP

/-- **Problems which are glued in a shorter neck** have the given halves in the whole one. -/
theorem IsGluedProblem.isHalfAt :
    Y.IsHalfAt a P (l', l'') P' l' ∧ Y.swap.IsHalfAt a P (l', l'') P'' l'' :=
  ⟨hP.left.isHalfAt (fun _ => rfl) h (l', l''),
    hP.right.isHalfAt (Y := Y.swap) (fun _ => rfl) h' (l', l'')⟩

/-- **Problems which are glued in a shorter neck** are joined in the whole one. -/
theorem IsGluedProblem.isJoinedAt : Y.IsJoinedAt P (l', l'') P' l' P'' l'' :=
  ⟨a, ha, lt_add_of_pos_left a hr, hP.isHalfAt⟩

end Shorter

end LongNeck

end FurtherProofs.Orbifold
