/-
The integrals of forms which hardly see the neck of a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CalmNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SurfaceBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Tail

/-!
# Integrals of forms which hardly see a long neck

Let a closed four-manifold have a long neck, and let a form see the neck only through the distances
of the tangent vectors from multiples of the velocity.  If the solution has much energy on the neck,
then one tangent vector is near to such a multiple.  Else all tangent vectors are small in the
middle of the neck.  So the integral of the form is small if it has a factor in the middle of the
neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_lintegral_value_le`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A q : M → FormSpace} {U V : ℕ → Set M} {Z Z' : Finset ℕ} {B : ℝ≥0} {k n : ℕ}
  {Ω : SectionForm M FormSpace k}

/-- The sizes of tangent vectors which are small in some of the windows. -/
private theorem fadingNorm_add_windowNorm_le (hV : ∀ l, MeasurableSet (V l))
    (hn : ∀ x, {l | x ∈ V l}.encard ≤ n) {ρ : ℝ≥0} (hρ : 0 < ρ) {W : Set M}
    (hW : ∀ l ∈ Z', V l ⊆ W) {v : M → FormSpace}
    (h : eLpNorm v 2 (T.volume.restrict W) ≤ ρ * eLpNorm v 2 T.volume) :
    T.fadingNorm U v + (windowNorm T.volume V Z (fun l x => v x + (0 : ℕ → ℝ) l • q x) +
      ρ⁻¹ * windowNorm T.volume V Z' fun l x => v x + (0 : ℕ → ℝ) l • q x) ≤
        (2 * n + 3) * eLpNorm v 2 T.volume := by
  have hn (Z : Finset ℕ) (x : M) : {l | l ∈ Z ∧ x ∈ V l}.encard ≤ n :=
    (encard_mono fun l hl => hl.2).trans (hn x)
  simp only [Pi.zero_apply, zero_smul, add_zero]
  have h1 : windowNorm T.volume V Z (fun _ => v) ≤ n * eLpNorm v 2 T.volume :=
    (windowNorm_const_le (fun l _ => hV l) (hn Z) v fun _ _ => subset_univ _).trans_eq
      (by rw [Measure.restrict_univ])
  have h2 : ρ⁻¹ * windowNorm T.volume V Z' (fun _ => v) ≤ n * eLpNorm v 2 T.volume := by
    refine (mul_le_mul_right ((windowNorm_const_le (fun l _ => hV l) (hn Z') v hW).trans
      (mul_le_mul_right h _)) _).trans_eq ?_
    rw [mul_left_comm, ← mul_assoc ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul, inv_mul_cancel₀ hρ.ne',
      ENNReal.coe_one, one_mul]
  calc _ ≤ eLpNorm v 2 T.volume + (n * eLpNorm v 2 T.volume + n * eLpNorm v 2 T.volume) :=
        add_le_add (T.fadingNorm_le_eLpNorm U v) (add_le_add h1 h2)
    _ = (2 * n + 1) * eLpNorm v 2 T.volume := by ring
    _ ≤ _ := mul_le_mul_left (add_le_add_right (by norm_num) _) _

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  (hΩ : ∀ (φ : (M → FormSpace) → ℕ → ℝ) (ρ : ℝ≥0), 0 < ρ → ρ ≤ 1 → P.IsBoundedAt A (fun a =>
    T.fadingNorm U a + (windowNorm T.volume V Z (fun l x => a x + φ a l • q x) + ρ⁻¹ * windowNorm
    T.volume V Z' fun l x => a x + φ a l • q x)) (B * ρ) Ω) (hV : ∀ l, MeasurableSet (V l))
  (hn : ∀ x, {l | x ∈ V l}.encard ≤ n) {b : Fin k → Unit × F.imaginaryForms.smoothSections}
  (hb : P.problem.IsFrameAt ((), A) b)
include hΩ hV hn hb

/-- The value of a form if all tangent vectors are small in some of the windows. -/
private theorem enorm_le_of_calm {ρ : ℝ≥0} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {W : Set M}
    (hW : ∀ l ∈ Z', V l ⊆ W) (h : ∀ w ∈ P.problem.tangentSpace ((), A),
      eLpNorm (fun x => toForm (w.2.1 x)) 2 (T.volume.restrict W) ≤
        ρ * eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume) :
    ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ B * ρ * (2 * n + 3) ^ k :=
  ((hΩ 0 ρ hρ hρ1).enorm_le (fun w hw => fadingNorm_add_windowNorm_le hV hn hρ hW (h w hw))
    hb).1.trans_eq (by push_cast; rfl)

/-- The value of a form if one unit tangent vector is small. -/
private theorem enorm_le_of_near (hZ : Z' ⊆ Z) {w : Unit × F.imaginaryForms.smoothSections}
    (hw : w ∈ P.problem.tangentSpace ((), A))
    (hw1 : eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1) {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (h : T.fadingNorm U (fun x => toForm (w.2.1 x)) ≤ δ) {f : ℕ → ℝ}
    (h' : windowNorm T.volume V Z (fun l x => toForm (w.2.1 x) + f l • q x) ≤ δ) :
    ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ B * ((2 * n + 3) ^ (k - 1) * (3 * δ)) := by
  classical
  let φ (v : M → FormSpace) : ℕ → ℝ := if v = fun x => toForm (w.2.1 x) then f else 0
  have h1 : T.fadingNorm U (fun x => toForm (w.2.1 x)) + (windowNorm T.volume V Z (fun l x =>
      toForm (w.2.1 x) + φ (fun x => toForm (w.2.1 x)) l • q x) + ((1 : ℝ≥0)⁻¹ : ℝ≥0) *
        windowNorm T.volume V Z' fun l x =>
          toForm (w.2.1 x) + φ (fun x => toForm (w.2.1 x)) l • q x) ≤ 3 * δ := by
    rw [show φ (fun x => toForm (w.2.1 x)) = f from if_pos rfl, inv_one, ENNReal.coe_one, one_mul]
    refine (add_le_add h (add_le_add h' ((windowNorm_mono hZ (fun l _ => hV l)
      fun _ _ _ _ => le_rfl).trans h'))).trans_eq (by ring)
  have h2 := ((hΩ φ 1 one_pos le_rfl).enorm_le (C := 2 * n + 3) (fun v hv => ?_) hb).2 w hw hw1
  · rw [mul_one] at h2
    exact h2.trans (mul_le_mul_right (mul_le_mul_right h1 _) _)
  by_cases hvw : (fun x => toForm (v.2.1 x)) = fun x => toForm (w.2.1 x)
  · rw [hvw, hw1, mul_one]
    exact h1.trans ((mul_le_of_le_one_right' hδ).trans le_add_self)
  · rw [show φ (fun x => toForm (v.2.1 x)) = 0 from if_neg hvw]
    exact fadingNorm_add_windowNorm_le hV hn one_pos (fun _ _ => subset_univ _) (by simp)

end Value

/-- A number which is exponentially small in all large distances `d` with a property. -/
private theorem le_exp_of_antitone {v ε : ℝ≥0∞} {p : ℕ → Prop} (hp : ∀ {d d'}, d' ≤ d → p d → p d')
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) {d₀ : ℕ}
    (hε : ENNReal.ofReal (Real.exp (-(δ / 4) * d₀)) ≤ ε)
    (h : ∀ d ≥ d₀, p (2 * d) → v ≤ ENNReal.ofReal (C * Real.exp (-δ * d)))
    (h' : ¬p (2 * d₀) → v ≤ ε * ENNReal.ofReal (Real.exp (-δ * d₀))) {d : ℕ} (hd : d = 0 ∨ p d) :
    v ≤ ε * ENNReal.ofReal ((C * Real.exp δ + 1) * Real.exp (-(δ / 4) * d)) := by
  have h1 (t : ℝ) : 0 ≤ C * Real.exp δ * Real.exp t := by positivity
  by_cases h0 : p (2 * d₀)
  · set D := max d (2 * d₀)
    have h2 := h (D / 2) (by omega) (hp (Nat.mul_div_le D 2)
      (hd.elim (fun hd => by simpa [D, hd] using h0) fun hd => max_rec (fun _ => hd) fun _ => h0))
    have h3 : (D : ℝ) ≤ 2 * (D / 2 : ℕ) + 1 := by exact_mod_cast (show D ≤ 2 * (D / 2) + 1 by omega)
    have h4 : (d : ℝ) ≤ D := Nat.cast_le.2 (le_max_left _ _)
    have h5 : (2 * d₀ : ℝ) ≤ D := by exact_mod_cast le_max_right d (2 * d₀)
    have h6 : Real.exp (-δ * (D / 2 : ℕ)) ≤
        Real.exp (-(δ / 4) * d₀) * (Real.exp δ * Real.exp (-(δ / 4) * d)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [d₀.cast_nonneg (α := ℝ)]
    refine h2.trans (le_trans ?_ (mul_le_mul_left hε _))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h6 hC).trans ?_)
    linarith [mul_nonneg (Real.exp_nonneg (-(δ / 4) * d₀)) (Real.exp_nonneg (-(δ / 4) * d))]
  · have h2 : (d : ℝ) ≤ 2 * d₀ := by
      rcases hd with rfl | hd
      · simp
      · by_contra! h1
        exact h0 (hp (by exact_mod_cast h1.le) hd)
    refine (h' h0).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    calc Real.exp (-δ * d₀)
      _ ≤ Real.exp (-(δ / 4) * d) := Real.exp_le_exp.2 (by nlinarith [d₀.cast_nonneg (α := ℝ)])
      _ ≤ _ := by linarith [h1 (-(δ / 4) * d)]

namespace LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} [Subsingleton η] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section One

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {P : Perturbation F} {A : M → FormSpace} {B : L → FormSpace}
  {B' : R → FormSpace}

/-- A unit tangent vector near the velocity in a window of the neck. -/
private theorem HasNearVelocity.exists_window {σ : ℝ}
    {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (hA : F.IsConnection A)
    (hB : X.HasHalves F' F'' A B B') {k : η} {j d q : ℕ} {a ρ : ℝ}
    (h : X.HasNearVelocity W P A B (.inl k) j d q a ρ) (ha : 0 < a) (hρ : ρ ≤ a / 2)
    (hj : d + 3 < j) (hj' : (j + d : ℝ) < 2 * r + 2) {D n : ℕ} (hD : D ≤ q) {t : ℕ → ℝ}
    {Z : Finset ℕ} (ht : ∀ l ∈ Z, D + 3 < t l ∧ t l + D ≤ 2 * r + 2)
    (hn : ∀ u, {l | l ∈ Z ∧ u ∈ Icc (t l - D) (t l + D)}.encard ≤ n) :
    ∃ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 ∧
      eLpNorm (fun x => toForm (w.2.1 x)) 2
        (T.volume.restrict (X.window (d + 1 / 2) (j + 1 / 2))ᶜ) ≤ ENNReal.ofReal (ρ / (a / 2)) ∧
      ∃ f : ℕ → ℝ, windowNorm T.volume (fun l => X.window D (t l)) Z
        (fun l x => toForm (w.2.1 x) + f l • F.curvatureForm A x 0) ≤
          2 * n * ENNReal.ofReal (ρ / (a / 2)) := by
  have h0 := d.cast_nonneg (α := ℝ)
  replace hj : (d + 3 : ℝ) < j := by exact_mod_cast hj
  have h1 (l : ℕ) (hl : l ∈ Z) (x : L)
      (hx : x ∈ W.piece (.inl k) (Icc (t l - D) (t l + D))) : s x ≤ 2 * r - 1 := by
    obtain ⟨p, hp, rfl⟩ := (Ends.mem_piece_iff fun u hu => show (0 : ℝ) < u by
      linarith [hu.1, (ht l hl).1]).1 hx
    replace hp : σ * p.1 ∈ Icc (t l - D) (t l + D) := hp
    exact hs.apply_inl_le (by linarith) k (by linarith [hp.1, (ht l hl).1])
      (by linarith [hp.2, (ht l hl).2])
  obtain ⟨w, hw, hw1, hw2, f, hf⟩ := h.exists_windowNorm_le hX hA ha hρ hD (fun l hl x hx =>
    ⟨X.isNeckHalf_left.source_eq.ge ((h1 l hl x hx).trans_lt (by linarith [X.pos])),
      hB.eventuallyEq_left x (h1 l hl x hx)⟩) hn
  have h2 : X.left '' W.piece (.inl k) (Icc (j - d) (j + 1 + d)) =
      X.window (d + 1 / 2) (j + 1 / 2) := by
    rw [← hs.image_piece X k (by linarith) (by linarith)]
    congr! 3 <;> ring
  refine ⟨w, hw, hw1, h2 ▸ hw2, f, le_of_eq_of_le (congrArg (· ^ _) (Finset.sum_congr rfl
    fun l hl => ?_)) hf⟩
  beta_reduce
  rw [hs.image_piece X k (ht l hl).1 (by linarith [(ht l hl).2])]

omit [Subsingleton η] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L]
  [FiniteDimensional ℝ E₂] [BoundarylessManifold I M] in
/-- Sections which are small outside of a window of the neck far from both cores. -/
private theorem fadingNorm_cores_le {σ σ' : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') {j d : ℕ} (hj : 2 * d ≤ j)
    (hj' : (j + 2 * d : ℝ) ≤ 2 * r) {a : M → FormSpace} {ρ : ℝ≥0∞}
    (h : eLpNorm a 2 (T.volume.restrict (X.window (d + 1 / 2) (j + 1 / 2))ᶜ) ≤ ρ) :
    T.fadingNorm (fun n => X.left '' (X.left.source ∩ {x | W'.time x ≤ n}) ∪
      X.right '' (X.right.source ∩ {x | W''.time x ≤ n})) a ≤
        max ρ (ENNReal.ofReal (Real.exp (-(d - 4))) * eLpNorm a 2 T.volume) := by
  refine T.fadingNorm_le fun n hn => (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx hx' =>
    ?_) le_rfl)).trans h
  replace hj : (2 * d : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨h1, h2⟩ := abs_le.1 (show |r + 3 + X.time x - (j + 1 / 2)| ≤ d + 1 / 2 from hx')
  have hn0 := n.cast_nonneg (α := ℝ)
  rcases hx with ⟨y, ⟨hy1, hy2⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩
  · have h3 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.le hy1)
    have h4 := hs.lt_of_lt (c := n + 1) (by linarith)
      (show W'.time y < n + 1 + 3 by linarith [show W'.time y ≤ n from hy2])
    linarith
  · have h3 := X.isNeckHalf_right.apply_eq _ (X.isNeckHalf_right.source_eq.le hy1)
    have h4 := hs'.lt_of_lt (c := n + 1) (by linarith)
      (show W''.time y < n + 1 + 3 by linarith [show W''.time y ≤ n from hy2])
    linarith

/-- A unit tangent vector which is small near the cores and near to multiples of the velocity on the
neck. -/
private theorem JoinsEnds.exists_tangent [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
    [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R]
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} (hX : X.JoinsEnds F W' W'')
    (hA : F.IsConnection A) (hB : X.HasHalves F' F'' A B B') {k : η} {j d q : ℕ} {a ρ : ℝ}
    (h : X.HasNearVelocity W' P A B (.inl k) j d q a ρ ∨
      X.swap.HasNearVelocity W'' P A B' (.inl k) j d q a ρ) (ha : 0 < a) (hρ : ρ ≤ a / 2)
    (hd : 3 < d) (hj : 2 * d ≤ j) (hj' : (j + 2 * d : ℝ) ≤ 2 * r) {D : ℕ} (hD : D ≤ q)
    {Z : Finset ℕ} (hZ : ∀ l ∈ Z, D + 2 ≤ l ∧ (l + D : ℝ) < 2 * r) :
    ∃ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 ∧
      T.fadingNorm (fun n => X.left '' (X.left.source ∩ {x | W'.time x ≤ n}) ∪
        X.right '' (X.right.source ∩ {x | W''.time x ≤ n})) (fun x => toForm (w.2.1 x)) ≤
          max (ENNReal.ofReal (ρ / (a / 2))) (ENNReal.ofReal (Real.exp (-(d - 4)))) ∧
      ∃ f : ℕ → ℝ, windowNorm T.volume (fun l => X.window D (l + 2)) Z
        (fun l x => toForm (w.2.1 x) + f l • F.curvatureForm A x 0) ≤
          2 * (2 * D + 1 : ℕ) * ENNReal.ofReal (ρ / (a / 2)) := by
  have hd' : (3 : ℝ) < d := by exact_mod_cast hd
  have hZ' (l) (hl : l ∈ Z) : (D + 2 : ℝ) ≤ l := by exact_mod_cast (hZ l hl).1
  rcases h with h | h
  · obtain ⟨w, hw, hw1, hw2, f, hf⟩ := h.exists_window (t := fun l => l + 2)
      hX.isIdentification_left hX.isEndTime_left hA hB ha hρ (by omega) (by linarith) hD
      (fun l hl => ⟨by linarith [hZ' l hl], by linarith [(hZ l hl).2]⟩) fun u =>
        encard_le_of_abs_sub_le (u - 2) fun l hl =>
          abs_le.2 ⟨by linarith [hl.2.1], by linarith [hl.2.2]⟩
    refine ⟨w, hw, hw1, ?_, f, hf⟩
    have h1 := fadingNorm_cores_le hX.isEndTime_left hX.isEndTime_right hj hj' hw2
    rwa [hw1, mul_one] at h1
  · obtain ⟨w, hw, hw1, hw2, f, hf⟩ := h.exists_window (t := fun l => 2 * r + 6 - (l + 2))
      hX.isIdentification_right hX.isEndTime_right hA hB.swap ha hρ (by omega) (by linarith) hD
      (fun l hl => ⟨by linarith [(hZ l hl).2], by linarith [hZ' l hl]⟩) fun u =>
        encard_le_of_abs_sub_le (2 * r + 4 - u) fun l hl =>
          abs_le.2 ⟨by linarith [hl.2.2], by linarith [hl.2.1]⟩
    refine ⟨w, hw, hw1, ?_, f, ?_⟩
    · have h1 := fadingNorm_cores_le (X := X.swap) hX.isEndTime_right hX.isEndTime_left hj hj' hw2
      rw [hw1, mul_one] at h1
      simp_rw [union_comm (X.left '' _)]
      exact h1
    · simp_rw [swap_window] at hf
      exact hf

end One

section Stretching

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [T2Space L]
  [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [T2Space R] [SigmaCompactSpace R]
  [MeasurableSpace R] [BorelSpace R] [J.Boundaryless] [IsEmpty κ] [IsEmpty κ'] {ι : Type*}
  {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} (k : η)
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit) (fun i => (P i).family (Unit ×
    Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
include k h

/-- The values of forms which hardly see the neck are exponentially small in the distance of windows
with much energy from both cores. -/
private theorem IsStretching.exists_enorm_le [∀ k, ConnectedSpace (K k).Slice]
    (hK : ∀ k, (K k).term.IsRegular) {S : ∀ i, Set (M i → FormSpace)}
    (hS : ∀ i, ∀ A ∈ S i, (F i).theory.IsField A)
    (hL : ∀ i, ∀ A ∈ S i, ∃ L, (P i).problem.IsLinearization ((), A) L)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) (D q : ℕ)
    (B : ℝ≥0) :
    ∃ e₀ : ℝ≥0∞, 0 < e₀ ∧ ∀ e ≤ e₀, 0 < e → ∃ δ > 0, ∃ C : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ᶠ i in l, ∀ A ∈ S i, ∀ Ω : SectionForm (M i) FormSpace q,
        (X i).HasVelocityBound W' W'' (P i) A D m B Ω →
          ∀ b, (P i).problem.IsFrameAt ((), A) b → ∀ j : ℕ, (j = 0 ∨
            (X i).HasLoudWindow (F i) W' e j A ∨ (X i).swap.HasLoudWindow (F i) W'' e j A) →
              ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤
                ε * ENNReal.ofReal (C * Real.exp (-δ * j)) := by
  have hcN (k : κ) : ConnectedSpace (N k).Slice := isEmptyElim k
  have hcN' (k : κ') : ConnectedSpace (N' k).Slice := isEmptyElim k
  have hN (k : κ) : (N k).term.IsRegular := isEmptyElim k
  have hN' (k : κ') : (N' k).term.IsRegular := isEmptyElim k
  obtain ⟨e₀, he₀, hc⟩ := h.exists_eLpNorm_neck_le hK hN (fun i A hA => (hS i A hA).1) hS'
  refine ⟨e₀, he₀, fun e he he0 => ?_⟩
  obtain ⟨c, hc0, hce⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he0
  obtain ⟨a, ha, hae⟩ : ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a ^ 2 ≤ e := by
    refine ⟨√c, Real.sqrt_pos.2 (by exact_mod_cast hc0), ?_⟩
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact hce.le
  obtain ⟨δ₀, hδ₀, C₀, D₀, hv⟩ := h.exists_hasNearVelocity_of_loud hK hN hN' hS hL hS' hS'' D
  set n := 2 * D + 1
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  set C₁ : ℝ := 2 * n * (C₀ / (a / 2)) + Real.exp 4
  have hC₁ : 0 < C₁ := by positivity
  have h0 {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
      Tendsto (fun d : ℕ => C * Real.exp (-δ * d)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.2 hδ))).const_mul C
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((h0 hδ C₁).eventually_le_const one_pos)
  set C₂ : ℝ := B * (2 * n + 3) ^ (q - 1) * 3 * C₁
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨δ / 4, by positivity, ⟨C₂ * Real.exp δ + 1, by positivity⟩, fun ε hε => ?_⟩
  obtain ⟨d₀, hdε, hd₀⟩ := (((ENNReal.tendsto_ofReal (h0 (show 0 < δ / 4 by positivity)
    1)).eventually_le_const (by simpa using hε)).and
      (eventually_ge_atTop (max (max D₀ D₁) 4))).exists
  simp only [max_le_iff] at hd₀
  rw [one_mul] at hdε
  obtain ⟨ρ, hρ, hρε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := B * (2 * n + 3) ^ q)
    (b := ε * ENNReal.ofReal (Real.exp (-δ * d₀))) (by finiteness)
      (mul_ne_zero hε.ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hρ1 : 0 < min ρ 1 := lt_min hρ one_pos
  obtain ⟨D₂, hc⟩ := hc (2 * d₀) (min ρ 1 : ℝ≥0) (by exact_mod_cast hρ1)
  refine ⟨D + 2 + D₂, fun m hm => ?_⟩
  filter_upwards [hv, hc, h.tendsto.eventually_gt_atTop m] with i hv hc hri A hA Ω hΩ b hb j hj
  have hX := h.joinsEnds i
  have hV (l : ℕ) := ((X i).isClosed_window D (l + 2)).measurableSet
  have hn (x : M i) : {l : ℕ | x ∈ (X i).window D (l + 2)}.encard ≤ n :=
    encard_le_of_abs_sub_le (r i + 1 + (X i).time x) fun l hl => by
      convert (show |r i + 3 + (X i).time x - (l + 2)| ≤ D from hl) using 2
      ring
  have hr := Nat.floor_le (show 0 ≤ 2 * r i by linarith [(X i).pos])
  refine le_exp_of_antitone (p := fun j => (X i).HasLoudWindow (F i) W' e j A ∨
    (X i).swap.HasLoudWindow (F i) W'' e j A) (fun h => Or.imp (·.mono le_rfl h) (·.mono le_rfl h))
      hC₂ hδ hdε (fun d hd hloud => ?_) (fun hloud => ?_) hj
  · obtain ⟨B₁, B₂, hB⟩ := exists_hasHalves (X := X i) hX.isIdentification_left
      hX.isIdentification_right (hS i A hA).1
    obtain ⟨h1, h2⟩ := hv A hA B₁ B₂ hB a d (by omega)
    obtain ⟨k', j, hj, hj', h3⟩ : ∃ (k' : η) (j : ℕ), 2 * d ≤ j ∧ (j + 2 * d : ℝ) ≤ 2 * r i ∧
        ((X i).HasNearVelocity W' (P i) A B₁ (.inl k') j d D a (C₀ * Real.exp (-δ₀ * d)) ∨
          (X i).swap.HasNearVelocity W'' (P i) A B₂ (.inl k') j d D a
            (C₀ * Real.exp (-δ₀ * d))) := by
      rcases hloud with hloud | hloud
      · obtain ⟨k' | k', j, hj, hj', h3⟩ := h1 (hloud.mono hae le_rfl)
        · exact ⟨k', j, hj, hj' ⟨k', rfl⟩, .inl h3⟩
        · exact isEmptyElim k'
      · obtain ⟨k' | k', j, hj, hj', h3⟩ := h2 (hloud.mono hae le_rfl)
        · exact ⟨k', j, hj, hj' ⟨k', rfl⟩, .inr h3⟩
        · exact isEmptyElim k'
    have h4 : 2 * n * (C₀ * Real.exp (-δ₀ * d) / (a / 2)) + Real.exp (-(d - 4)) ≤
        C₁ * Real.exp (-δ * d) := by
      have h5 : Real.exp (-δ₀ * d) ≤ Real.exp (-δ * d) := Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) d.cast_nonneg)
      have h6 : Real.exp (-(d - 4)) ≤ Real.exp 4 * Real.exp (-δ * d) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by
          linarith [mul_le_mul_of_nonneg_right (min_le_right δ₀ 1) (d.cast_nonneg (α := ℝ))])
      calc _ ≤ 2 * n * (C₀ * Real.exp (-δ * d) / (a / 2)) + Real.exp 4 * Real.exp (-δ * d) := by
            gcongr
        _ = _ := by ring
    have h5 : 0 ≤ C₀ * Real.exp (-δ₀ * d) / (a / 2) := by positivity
    have h6 := hD₁ d (by omega)
    have h7 : C₀ * Real.exp (-δ₀ * d) / (a / 2) ≤ 2 * n * (C₀ * Real.exp (-δ₀ * d) / (a / 2)) :=
      le_mul_of_one_le_left h5 (by simp only [n]; push_cast; linarith [D.cast_nonneg (α := ℝ)])
    have h8 := Real.exp_nonneg (-(d - 4))
    obtain ⟨w, hw, hw1, hw2, f, hf⟩ := hX.exists_tangent (hS i A hA).1 hB h3 ha
      ((div_le_one (half_pos ha)).1 (by linarith)) (by omega) hj hj' le_rfl
      (Z := Finset.Ico (D + 2) (⌊2 * r i⌋₊ - (D + 2))) fun l hl => ⟨(Finset.mem_Ico.1 hl).1,
        lt_of_lt_of_le (by exact_mod_cast (by have := (Finset.mem_Ico.1 hl).2; omega)) hr⟩
    refine (enorm_le_of_near hΩ hV hn hb (Finset.Ico_subset_Ico (by omega) (by omega)) hw hw1
      (ENNReal.ofReal_le_one.2 h6) (hw2.trans (max_le (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith)))) (hf.trans ?_)).trans_eq ?_
    · refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right h8).trans h4))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    · rw [show C₂ * Real.exp (-δ * d) = (B * (2 * n + 3) ^ (q - 1) * 3 : ℝ≥0) *
        (C₁ * Real.exp (-δ * d)) by push_cast; ring, ENNReal.ofReal_mul NNReal.zero_le_coe,
        ENNReal.ofReal_coe_nnreal]
      push_cast
      ring
  · have h1 : ¬(X i).HasLoudWindow (F i) W' e₀ (2 * d₀) A := fun h =>
      hloud (.inl (h.mono he le_rfl))
    obtain ⟨L, hL⟩ := hL i A hA
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    refine (enorm_le_of_calm hΩ hV hn hb hρ1 (min_le_right ρ 1)
      (W := (X i).left '' W'.piece (.inl k) (Icc D₂ (2 * r i - D₂))) (fun l hl => ?_)
        fun w hw => ?_).trans ?_
    · obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hl
      have h4 : (l + m + 1 : ℝ) ≤ 2 * r i := le_trans (by exact_mod_cast (by omega)) hr
      have h5 : (D + 2 + D₂ : ℝ) ≤ m := by exact_mod_cast hm
      have h6 : (m : ℝ) ≤ l := by exact_mod_cast h2
      rw [← hX.isEndTime_left.image_piece (X i) k (by linarith) (by linarith)]
      exact image_mono fun x hx => ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · refine (hc A hA h1 _ (isConnection_toForm (MetricBundle.isJet_smoothJet w.2).isSmooth)
        (fun x => Perturbation.deformation_add_deriv_eq_zero hL (hS i A hA).1 (hS i A hA).2
          ((F i).imaginaryForms.isEmbedded hC) hw x) k).trans_eq ?_
      rw [ENNReal.ofReal_coe_nnreal]
    · refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_right (ENNReal.coe_le_coe.2
        (min_le_left ρ 1)) (B * (2 * n + 3) ^ q))) ((mul_comm _ _).trans_le hρε.le)
      ring

/-- **The integrals of forms which hardly see a long neck** are small if the weight of its middle
part may be large. -/
theorem IsStretching.exists_lintegral_value_le
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {d : ℕ} (hd : d ≤ 7)
    (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d)
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) d) {x : ∀ k, (N k).CriticalClass}
    {y : ∀ k, (N' k).CriticalClass} (D : ℕ) (B : ℝ≥0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ i in l, ∀ Ω : SectionForm (M i) FormSpace d,
      (∀ A, ((), A) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) d) →
          (X i).HasVelocityBound W' W'' (P i) A D m B Ω) →
      ∀ {U : Set (M i → FormSpace)} (o : ((P i).family Unit).Signs U),
        ∫⁻ q, ‖(P i).problem.value o.sgn (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter,
          q.exists_mk_eq.choose.field)‖ₑ
            ∂(P i).problem.volume ((W i).ofDimension (P i).problem (Sum.rec x y) d) d ≤ δ := by
  have hcK (k) : ConnectedSpace (K k).Slice := (hP'.isMorse (.inl k)).connectedSpace
  have hcN (k : κ) : ConnectedSpace (N k).Slice := isEmptyElim k
  have hcN' (k : κ') : ConnectedSpace (N' k).Slice := isEmptyElim k
  have hK (k) : (K k).term.IsRegular := (hP'.isMorse (.inl k)).isRegular
  have hN (k : κ) : (N k).term.IsRegular := isEmptyElim k
  have hN' (k : κ') : (N' k).term.IsRegular := isEmptyElim k
  let S (i : ι) : Set (M i → FormSpace) := {A | 1 < r i ∧ ((), A) ∈
    (P i).problem.solutions ((W i).ofDimension (P i).problem (Sum.rec x y) d)}
  obtain ⟨hS', hS''⟩ := h.hasLimitsBefore hL hR hE hE₁ hE₂ hE' hP' hP'' (Int.natCast_nonneg _)
    (by exact_mod_cast hd) (S := S) fun i A hA => ⟨hA.1, _, hA.2⟩
  have hxy : ∀ᶠ i in l, ∀ A, ((), A) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem (Sum.rec x y) d) → A ∈ S i :=
    (h.tendsto.eventually_gt_atTop 1).mono fun i hi A hA => ⟨hi, hA⟩
  have hF (i A) (hA : A ∈ S i) : (F i).theory.IsField A := hA.2.1.isField
  obtain ⟨ρ, V, hρ, hV⟩ := h.exists_volume_ball_le hK hN hN' hE hP le_rfl (fun i A hA =>
    Perturbation.isSolution_of_problem hA.2.1) hxy hS' hS''
  obtain ⟨e₁, he₁, h1⟩ := h.exists_lintegral_far_le hK hN hN' (fun i A hA => (hF i A hA).1) hS' hS''
    (hxy.mono fun i hi z => hi _ z.2) hρ hV
  obtain ⟨e₂, he₂, h2⟩ := h.exists_enorm_le k hK hF (fun i A hA => ⟨_, hA.2.2.2.choose_spec.1⟩) hS'
    hS'' D d B
  have he := lt_min he₁ he₂
  obtain ⟨G, m, q, h1⟩ := h1 _ (min_le_left _ _) he
  obtain ⟨δ', hδ', C, h2⟩ := h2 _ (min_le_right _ _) he
  obtain ⟨ε, hε, hεδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (placesTail_ne_top hδ' (G * C) m q 0) hδ.ne'
  obtain ⟨m₀, h2⟩ := h2 ε (by exact_mod_cast hε)
  refine ⟨m₀, fun m' hm' => ?_⟩
  filter_upwards [h1, h2 m' hm', hxy, hP] with i h1 h2 hxy hP Ω hΩ U o
  obtain ⟨C₀, hC₀⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  have hC₀ := (F i).imaginaryForms.isEmbedded hC₀
  rw [← setLIntegral_univ]
  refine (lintegral_mono_set fun q _ => .inl rfl).trans
    ((h1 _ ε C δ' (fun q j hj => ?_) 0).trans hεδ.le)
  have hA := hxy _ q.exists_mk_eq.choose.2
  have hreg := hP.isRegularPoint le_rfl q.exists_mk_eq.choose
  exact (Perturbation.enorm_value_le hreg (hF i _ hA) hC₀ o _).trans
    (h2 _ hA _ (hΩ _ hA.2) _ (hreg.isFrameAt (hF i _ hA) hC₀) j hj)

end Stretching

end LongNeck

end FurtherProofs.InstantonKnot
