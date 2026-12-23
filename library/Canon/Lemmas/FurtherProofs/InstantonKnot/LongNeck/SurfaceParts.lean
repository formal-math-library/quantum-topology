/-
The parts of a surface which crosses a long neck.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Parts of surfaces which cross long necks

Let a surface in a closed four-manifold cross a long neck.  It is the sum of a part in both halves,
up to a given time on the neck, and of parts in windows of the neck.

## Main definitions

* `FurtherProofs.InstantonKnot.windowCut t`: a function with support near zero, whose translates
  by the integers have the sum one.
* `FurtherProofs.InstantonKnot.LongNeck.window X D t`: the windows of the neck.

## Main results

* `FurtherProofs.InstantonKnot.IsEndTime.image_piece`: the windows as pieces of an end.
* `FurtherProofs.InstantonKnot.LongNeck.surfaceForm_eq_add_sum`: the form of the surface is the
  sum of the forms of its parts.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- A function with support near zero, whose translates by the integers have the sum one. -/
def windowCut (t : ℝ) : ℝ :=
  halfCut (t - 3 / 4) - halfCut (t + 1 / 4)

theorem contDiff_windowCut : ContDiff ℝ ∞ windowCut :=
  (PropertyP.contDiff_halfCut.comp (contDiff_id.sub contDiff_const)).sub
    (PropertyP.contDiff_halfCut.comp (contDiff_id.add contDiff_const))

theorem tsupport_windowCut_subset : tsupport windowCut ⊆ Icc (3 / 4) (9 / 4) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra! h
  refine ht ?_
  rcases not_and_or.1 h with h | h
  · rw [windowCut, PropertyP.halfCut_eq_one (by linarith), PropertyP.halfCut_eq_one (by linarith),
      sub_self]
  · rw [windowCut, PropertyP.halfCut_eq_zero (by linarith),
      PropertyP.halfCut_eq_zero (by linarith), sub_self]

/-- The sum of some of the translates. -/
theorem sum_windowCut {m n : ℕ} (h : m ≤ n) (t : ℝ) :
    ∑ l ∈ Finset.Ico m n, windowCut (t - l) =
      halfCut (t - n + 1 / 4) - halfCut (t - m + 1 / 4) := by
  rw [← Finset.sum_Ico_sub (fun l : ℕ => halfCut (t - l + 1 / 4)) h]
  refine Finset.sum_congr rfl fun l _ => congrArg (halfCut · - _) ?_
  push_cast
  ring

/-- Few integers are near to one number. -/
theorem encard_le_of_abs_sub_le {D : ℕ} {S : Set ℕ} (u : ℝ) (h : ∀ l ∈ S, |u - l| ≤ D) :
    S.encard ≤ (2 * D + 1 : ℕ) := by
  have h : S ⊆ Finset.Icc ⌈u - D⌉₊ (⌈u - D⌉₊ + 2 * D) := fun l hl => by
    obtain ⟨h1, h2⟩ := abs_le.1 (h l hl)
    rw [Finset.coe_Icc, mem_Icc]
    refine ⟨Nat.ceil_le.2 (by linarith), ?_⟩
    exact_mod_cast (show (l : ℝ) ≤ ⌈u - D⌉₊ + 2 * D by linarith [Nat.le_ceil (u - D)])
  refine (encard_mono h).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  exact Nat.cast_le.2 (by omega)

private theorem halfCut_sub (t : ℝ) : halfCut (5 / 2 - t) = 1 - halfCut t := by
  rw [halfCut, halfCut, ← Real.smoothTransition_one_sub]
  exact congrArg _ (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

namespace LongNeck

/-- The points on the neck whose time differs from `t` by at most `D`. -/
def window (X : LongNeck T' s T'' s' T r) (D t : ℝ) : Set M :=
  {x | |r + 3 + X.time x - t| ≤ D}

theorem isClosed_window (X : LongNeck T' s T'' s' T r) (D t : ℝ) : IsClosed (X.window D t) :=
  isClosed_le (((continuous_const.add X.isNeckTime.contMDiff.continuous).sub
    continuous_const).abs) continuous_const

/-- The windows, seen from the other side. -/
theorem swap_window (X : LongNeck T' s T'' s' T r) (D t : ℝ) :
    X.swap.window D (2 * r + 6 - t) = X.window D t := by
  ext x
  show |r + 3 + X.swap.time x - (2 * r + 6 - t)| ≤ D ↔ |r + 3 + X.time x - t| ≤ D
  rw [swap_time, ← abs_neg]
  ring_nf

section Piece

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F' : QuaternionBundle T'} {η κ : Type*} [Subsingleton η]
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {ε : κ → ℝ} {σ : ℝ}
  {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}

/-- **The windows of the neck** as pieces of an end. -/
theorem _root_.FurtherProofs.InstantonKnot.IsEndTime.image_piece
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (X : LongNeck T' s T'' s' T r) (k : η)
    {D t : ℝ} (ht : D + 3 < t) (ht' : t + D < 2 * r + 3) :
    X.left '' W.piece (.inl k) (Icc (t - D) (t + D)) = X.window D t := by
  have h0 : Icc (t - D) (t + D) ⊆ Ioi 0 := fun u hu => show 0 < u by linarith [hu.1]
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (Ends.mem_piece_iff h0).1 hx
    replace hp : σ * p.1 ∈ Icc (t - D) (t + D) := hp
    have h1 := hs.apply_map k p (((W.endAt (.inl k)).mem_source_map p).2 (h0 hp))
    change s ((W.endAt (.inl k)).map p) = PropertyP.lateTime (σ * p.1 - 1) at h1
    rw [PropertyP.lateTime_of_ge (by linarith [hp.1])] at h1
    show |r + 3 + X.time (X.left ((W.endAt (.inl k)).map p)) - t| ≤ D
    rw [X.isNeckHalf_left.apply_eq _ (by linarith [hp.2]), h1, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  · intro hx
    obtain ⟨h1, h2⟩ := abs_le.1 (show |r + 3 + X.time x - t| ≤ D from hx)
    have h3 : x ∈ X.left.target := X.isNeckHalf_left.target_eq.ge (show X.time x < r by linarith)
    have h4 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.le (X.left.map_target h3))
    rw [X.left.right_inv h3] at h4
    have h5 : X.left.symm x ∈ ⋃ k, (W.toEnd (.inl k)).toEnd.map.target := by
      by_contra h
      linarith [hs.eq_neg_one _ h]
    obtain ⟨k', h5⟩ := mem_iUnion.1 h5
    obtain rfl := Subsingleton.elim k' k
    obtain ⟨p, hp, hpx⟩ : ∃ p ∈ (W.endAt (.inl k')).map.source,
        (W.endAt (.inl k')).map p = X.left.symm x := ⟨_, (W.endAt (.inl k')).map.map_target h5,
      (W.endAt (.inl k')).map.right_inv h5⟩
    have h6 : s (X.left.symm x) = PropertyP.lateTime (σ * p.1 - 1) := hpx ▸ hs.apply_map k' p hp
    have h7 : 2 ≤ σ * p.1 - 1 := by
      by_contra! h
      linarith [PropertyP.lateTime_nonpos h.le]
    rw [PropertyP.lateTime_of_ge h7] at h6
    refine ⟨_, (Ends.mem_piece_iff h0).2 ⟨p, ?_, hpx⟩, X.left.right_inv h3⟩
    show σ * p.1 ∈ Icc (t - D) (t + D)
    constructor <;> linarith

end Piece

end LongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The forms of finitely many surfaces. -/
theorem QuaternionBundle.ConnectionField.surfaceForm_sum {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O : Set M}
    (θ : F.ConnectionField 𝒟 O) {ι : Type*} (Z : Finset ι)
    (β : ι → M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    θ.surfaceForm (∑ l ∈ Z, β l) = ∑ l ∈ Z, θ.surfaceForm (β l) :=
  map_sum (AddMonoidHom.mk' θ.surfaceForm θ.surfaceForm_add) β Z

/-- **The form of a surface which crosses a long neck** is the sum of the forms of its parts in the
halves and in the windows of the neck. -/
theorem LongNeck.surfaceForm_eq_add_sum (X : LongNeck T' s T'' s' T r) {F : QuaternionBundle T}
    {𝒟 : Set (M → FormSpace)} {O : Set M} (θ : F.ConnectionField 𝒟 O) {m n : ℕ} (hmn : m ≤ n)
    (h : (m + n : ℝ) = 2 * r) (c : ℝ) :
    θ.surfaceForm (fun _ => surfaceBivector c) =
      θ.surfaceForm (fun x => surfaceBivector (c * X.sideCut (m - 5 / 4) x)) +
        ∑ l ∈ Finset.Ico m n, θ.surfaceForm fun x =>
          surfaceBivector (c * windowCut (r + 3 + X.time x - (l + 2))) := by
  rw [← θ.surfaceForm_sum, ← θ.surfaceForm_add]
  refine congrArg θ.surfaceForm (funext fun x => ?_)
  have h1 : X.sideCut (m - 5 / 4) x +
      ∑ l ∈ Finset.Ico m n, windowCut (r + 3 + X.time x - (l + 2)) = 1 := by
    have h2 := sum_windowCut hmn (r + 1 + X.time x)
    have h3 := halfCut_sub (r + 1 + X.time x - n + 1 / 4)
    have h4 : r + X.swap.time x - (m - 5 / 4) = 5 / 2 - (r + 1 + X.time x - n + 1 / 4) := by
      rw [swap_time]
      linarith
    have h5 (l : ℕ) : r + 3 + X.time x - (l + 2) = r + 1 + X.time x - l := by ring
    simp only [sideCut, h4, h3, h5, h2]
    ring_nf
  ext i j
  simp only [surfaceBivector_apply, PiLp.add_apply, Finset.sum_apply, WithLp.ofLp_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, h1, mul_one]

end FurtherProofs.InstantonKnot
