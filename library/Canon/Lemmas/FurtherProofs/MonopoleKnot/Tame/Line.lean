/-
The derivatives of a smooth map of pairs along the paths on the whole line.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Slicewise

/-!
# Smooth maps of pairs on the line

Let `z₀` be a smooth path of pairs, and `z` one with compact support in the time.  The difference of
a smooth map of pairs along `z₀ + z` and along `z₀` has compact support in the time.  It is a smooth
function of `z` on families of paths, and so are its derivatives of all orders.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsSmoothMap.onLine hq z₀ h z`: the difference and its derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothMap.unitPiece_onLine`: the derivatives near unit intervals.
* `FurtherProofs.MonopoleKnot.contDiff_onLine`: families of paths.
* `FurtherProofs.MonopoleKnot.hasDerivAt_onLine`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- A bump function vanishes far out. -/
private theorem bump_eq_zero (b : ContDiffBump (0 : ℝ)) {t : ℝ} (ht : ⌈b.rOut⌉₊ ≤ |t|) : b t = 0 :=
  b.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (Nat.le_ceil _).trans ht)

/-- The product of a smooth path of pairs with a bump function of the time. -/
def cutPath (b : ContDiffBump (0 : ℝ)) : smoothPaths Y →ₗ[ℝ] linePaths Y where
  toFun z := ⟨fun t => b t • z.1 t, isSmoothFamily_smul z.2 b.contDiff, ⌈b.rOut⌉₊, fun t ht =>
    (congrArg (· • z.1 t) (bump_eq_zero b ht)).trans (zero_smul _ _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' c z := Subtype.ext (funext fun t => smul_comm (b t) c (z.1 t))

/-- Paths are equal to their products with bump functions which are one on a large interval. -/
theorem exists_cutPath_eq (N : ℕ) : ∃ b : ContDiffBump (0 : ℝ), ∀ z : linePaths Y,
    (∀ t : ℝ, N ≤ |t| → z.1 t = 0) → cutPath b ⟨z.1, z.2.1⟩ = z := by
  refine ⟨⟨N + 1, N + 2, by positivity, by linarith⟩, fun z hz => Subtype.ext (funext fun t => ?_)⟩
  by_cases ht : N ≤ |t|
  · exact (congrArg _ (hz t ht)).trans ((smul_zero _).trans (hz t ht).symm)
  · refine (congrArg (· • z.1 t) (ContDiffBump.one_of_mem_closedBall _ ?_)).trans (one_smul _ _)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    linarith [not_le.1 ht]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Derivatives along zero vanish. -/
theorem fieldDerivative_zero_direction {m : ℕ} (x : MonopoleFloer.Field Y) :
    fieldDerivative q (fun _ : Fin (m + 1) => 0) x = 0 := by
  simp only [fieldDerivative_succ, smul_zero, add_zero, deriv_const]
  rfl

variable [IsManifold (𝓡 3) ∞ Y]

variable {m : ℕ} {h : Fin m → linePaths Y} {z : linePaths Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The difference of two derivatives vanishes where the paths do. -/
private theorem slicewiseDerivative_sub_eq_zero (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (z₀ : smoothPaths Y) {t : ℝ} (hz : z.1 t = 0) (hh : ∀ i, (h i).1 t = 0) :
    (slicewiseDerivative q (fun i => (h i).1) (z₀.1 + z.1) -
      slicewiseDerivative q (fun _ : Fin m => 0) z₀.1) t = 0 := by
  simp [slicewiseDerivative, hh, hz]

/-- The derivative of order `m` of the map `q (z₀ + z) - q z₀` of paths `z`. -/
def IsSmoothMap.onLine (hq : IsSmoothMap q) (z₀ : smoothPaths Y) {m : ℕ} (h : Fin m → linePaths Y)
    (z : linePaths Y) : linePaths Y :=
  ⟨slicewiseDerivative q (fun i => (h i).1) (z₀.1 + z.1) -
      slicewiseDerivative q (fun _ : Fin m => 0) z₀.1,
    (smoothPaths Y).sub_mem (isSmoothFamily_fieldDerivative hq (fun i => (h i).2.1)
      (isSmoothFamily_add z₀.2 z.2.1)) (isSmoothFamily_fieldDerivative hq
        (fun _ => (smoothPaths Y).zero_mem) z₀.2), by
    obtain ⟨N, hN⟩ := z.2.2
    choose M hM using fun i => (h i).2.2
    refine ⟨max N (Finset.univ.sup M), fun t ht => ?_⟩
    rw [Nat.cast_max, max_le_iff] at ht
    exact slicewiseDerivative_sub_eq_zero q z₀ (hN t ht.1) fun i =>
      hM i t ((Nat.cast_le.2 (Finset.le_sup (f := M) (Finset.mem_univ i))).trans ht.2)⟩

/-- Smooth families of paths go to smooth families. -/
theorem IsSmoothMap.isSmoothFamily_onLine (hq : IsSmoothMap q) (z₀ : smoothPaths Y)
    (h : Fin m → linePaths Y) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {z : P → linePaths Y}
    (hz : IsSmoothFamily fun p : P × ℝ => (z p.1).1 p.2) :
    IsSmoothFamily fun p : P × ℝ => (hq.onLine z₀ h (z p.1)).1 p.2 := by
  have h1 := isSmoothFamily_fieldDerivative hq (P := P × ℝ)
    (fun i => isSmoothFamily_comp (h i).2.1 contDiff_snd)
    (isSmoothFamily_add (isSmoothFamily_comp z₀.2 contDiff_snd) hz)
  have h2 := isSmoothFamily_smul (isSmoothFamily_fieldDerivative hq (P := P × ℝ) (m := m)
    (h := fun _ _ => 0) (fun _ => ⟨contMDiff_const, contMDiff_const⟩)
    (isSmoothFamily_comp z₀.2 contDiff_snd)) (contDiff_const (c := (-1 : ℝ)))
  simpa [sub_eq_add_neg, slicewiseDerivative, onLine] using isSmoothFamily_add h1 h2

/-- On the unit intervals the derivatives are those on `[0, 1] × Y`. -/
theorem IsSmoothMap.unitPiece_onLine (hq : IsSmoothMap q) (z₀ : smoothPaths Y)
    (h : Fin (m + 1) → linePaths Y) (z : linePaths Y) (n : ℤ) :
    unitPiece n (hq.onLine z₀ h z) =
      hq.onPaths (fun i => unitPiece n (h i)) (shiftPath n z₀ + unitPiece n z) :=
  Subtype.ext (funext fun _ => (congrArg _ (fieldDerivative_zero_direction _)).trans (sub_zero _))

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {V X Z : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

include he in
/-- A linear map that is bounded for the norm on the line is continuous on the families of the paths
which are cut off. -/
theorem isContinuousOnFamilies_comp_cutPath {T : linePaths Y →ₗ[ℝ] Z} {C : ℝ}
    (hT : ∀ w, ‖T w‖ ≤ C * lineNorm e k w.1) (b : ContDiffBump (0 : ℝ)) :
    IsContinuousOnFamilies (T ∘ₗ cutPath b) := by
  refine isContinuousOnFamilies_of_le (N := fun z => C * lineNorm e k fun t => b t • z t) ?_
    (fun n w hw => continuous_const.mul (continuous_lineNorm he
      (isSmoothFamily_smul hw (b.contDiff.comp contDiff_snd)) (fun p t ht =>
        (congrArg (· • w p t) (bump_eq_zero b ht)).trans (zero_smul _ _)) k))
    fun z => hT (cutPath b z)
  simp only [Pi.zero_apply, smul_zero]
  exact (congrArg (C * ·) (lineNorm_zero he k)).trans (mul_zero C)

section Families

variable (he) {T : linePaths Y →ₗ[ℝ] Z} {C : ℝ} (hT : ∀ w, ‖T w‖ ≤ C * lineNorm e k w.1) {N : ℕ}

include he hT

/-- Smooth families of paths on the line are smooth functions of the parameters. -/
theorem contDiff_apply_line {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {w : P → linePaths Y}
    (hw : IsSmoothFamily fun p : P × ℝ => (w p.1).1 p.2)
    (hN : ∀ p (t : ℝ), N ≤ |t| → (w p).1 t = 0) : ContDiff ℝ ∞ fun p => T (w p) := by
  obtain ⟨b, hb⟩ := exists_cutPath_eq (Y := Y) N
  have h := contDiff_apply_family (isContinuousOnFamilies_comp_cutPath (he := he) hT b)
    (w := fun p => ⟨(w p).1, (w p).2.1⟩) hw
  simpa only [LinearMap.comp_apply, hb _ (hN _)] using h

/-- The derivative in the parameter of a smooth family of paths on the line. -/
theorem hasDerivAt_apply_line {w : ℝ → linePaths Y}
    (hw : IsSmoothFamily fun p : ℝ × ℝ => (w p.1).1 p.2)
    (hN : ∀ p (t : ℝ), N ≤ |t| → (w p).1 t = 0) {w' : linePaths Y}
    (hN' : ∀ t : ℝ, N ≤ |t| → w'.1 t = 0)
    (hw' : ∀ t, w'.1 t = (fun y => deriv (fun s => ((w s).1 t).1 y) 0,
      fun y => deriv (fun s => ((w s).1 t).2 y) 0)) : HasDerivAt (fun s => T (w s)) (T w') 0 := by
  obtain ⟨b, hb⟩ := exists_cutPath_eq (Y := Y) N
  have h := hasDerivAt_apply_family (isContinuousOnFamilies_comp_cutPath (he := he) hT b)
    (w := fun p => ⟨(w p).1, (w p).2.1⟩) hw (w' := ⟨w'.1, w'.2.1⟩) hw'
  simpa only [LinearMap.comp_apply, hb _ (hN _), hb _ hN'] using h

/-- The map and its derivatives are smooth on finite-dimensional families. -/
theorem contDiff_onLine (hq : IsSmoothMap q) (z₀ : smoothPaths Y) (h : Fin m → linePaths Y) {n : ℕ}
    (a : linePaths Y) (b : Fin n → linePaths Y) :
    ContDiff ℝ ∞ fun s : Fin n → ℝ => T (hq.onLine z₀ h (a + ∑ k, s k • b k)) := by
  obtain ⟨N, hN⟩ := a.2.2
  choose M hM using fun i => (b i).2.2
  choose L hL using fun i => (h i).2.2
  have hs : ∀ (s : Fin n → ℝ) t, (a + ∑ k, s k • b k).1 t = a.1 t + ∑ k, s k • (b k).1 t :=
    fun s t => by simp
  have h1 : IsSmoothFamily fun p : (Fin n → ℝ) × ℝ => (a + ∑ k, p.1 k • b k).1 p.2 := by
    simp only [hs]
    exact isSmoothFamily_add (isSmoothFamily_comp a.2.1 contDiff_snd) (isSmoothFamily_sum
      Finset.univ fun k : Fin n => isSmoothFamily_smul (isSmoothFamily_comp (b k).2.1 contDiff_snd)
        ((contDiff_apply ℝ ℝ k).comp contDiff_fst : ContDiff ℝ ∞ fun p : (Fin n → ℝ) × ℝ => p.1 k))
  refine contDiff_apply_line he hT (N := max N (max (Finset.univ.sup M) (Finset.univ.sup L)))
    (hq.isSmoothFamily_onLine z₀ h (z := fun s : Fin n → ℝ => a + ∑ k, s k • b k) h1)
      fun s t ht => ?_
  rw [Nat.cast_max, Nat.cast_max, max_le_iff, max_le_iff] at ht
  refine slicewiseDerivative_sub_eq_zero q z₀ ?_ fun i =>
    hL i t ((Nat.cast_le.2 (Finset.le_sup (f := L) (Finset.mem_univ i))).trans ht.2.2)
  rw [hs, hN t ht.1, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [hM i t ((Nat.cast_le.2 (Finset.le_sup (f := M) (Finset.mem_univ i))).trans ht.2.1), smul_zero]

/-- Each derivative is the derivative along lines of the one before. -/
theorem hasDerivAt_onLine (hq : IsSmoothMap q) (z₀ : smoothPaths Y) (h : Fin m → linePaths Y)
    (z b : linePaths Y) : HasDerivAt (fun s : ℝ => T (hq.onLine z₀ h (z + s • b)))
      (T (hq.onLine z₀ (Fin.cons b h : Fin (m + 1) → linePaths Y) z)) 0 := by
  obtain ⟨N, hN⟩ := z.2.2
  obtain ⟨M, hM⟩ := b.2.2
  choose L hL using fun i => (h i).2.2
  have h1 : IsSmoothFamily fun p : ℝ × ℝ => (z + p.1 • b).1 p.2 :=
    isSmoothFamily_add (isSmoothFamily_comp z.2.1 contDiff_snd)
      (isSmoothFamily_smul (isSmoothFamily_comp b.2.1 contDiff_snd) contDiff_fst)
  refine hasDerivAt_apply_line he hT (N := max N (max M (Finset.univ.sup L)))
    (hq.isSmoothFamily_onLine z₀ h (z := fun s : ℝ => z + s • b) h1) (fun s t ht => ?_)
      (fun t ht => ?_) fun t => ?_
  · rw [Nat.cast_max, Nat.cast_max, max_le_iff, max_le_iff] at ht
    refine slicewiseDerivative_sub_eq_zero q z₀ ?_ fun i =>
      hL i t ((Nat.cast_le.2 (Finset.le_sup (f := L) (Finset.mem_univ i))).trans ht.2.2)
    show z.1 t + s • b.1 t = 0
    rw [hN t ht.1, hM t ht.2.1, smul_zero, add_zero]
  · rw [Nat.cast_max, Nat.cast_max, max_le_iff, max_le_iff] at ht
    refine slicewiseDerivative_sub_eq_zero q z₀ (hN t ht.1) (Fin.cases (hM t ht.2.1) fun i => ?_)
    exact hL i t ((Nat.cast_le.2 (Finset.le_sup (f := L) (Finset.mem_univ i))).trans ht.2.2)
  · have h2 : ∀ s : ℝ, z₀.1 t + z.1 t + s • b.1 t = z₀.1 t + (z + s • b).1 t := fun s =>
      add_assoc _ _ _
    refine ((congrArg _ (fieldDerivative_zero_direction _)).trans (sub_zero _)).trans
      (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
    · refine Eq.trans ?_
        (deriv_sub_const ((fieldDerivative q (fun _ : Fin m => 0) (z₀.1 t)).1 y)).symm
      exact congrArg (fun f : ℝ → Fin 3 → ℝ => deriv f 0) (funext fun s => congrArg
        (fun x => (fieldDerivative q (fun i => (h i).1 t) x).1 y) (h2 s))
    · refine Eq.trans ?_
        (deriv_sub_const ((fieldDerivative q (fun _ : Fin m => 0) (z₀.1 t)).2 y)).symm
      exact congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext fun s => congrArg
        (fun x => (fieldDerivative q (fun i => (h i).1 t) x).2 y) (h2 s))

end Families

end FurtherProofs.MonopoleKnot
