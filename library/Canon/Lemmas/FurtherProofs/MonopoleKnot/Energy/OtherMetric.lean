/-
The energy of the connections of a spin-c structure for a family of Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Algebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Density
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SpinorBound

/-!
# The energy for other metrics

The charge of a connection does not depend on the Riemannian metric.  So on compact sets the energy
for one metric is bounded by the charge and the self-dual part of the curvature for another metric.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.curvature_stretch`: the curvature for another metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_energyDensity_le`: the energy.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

/-- The sum of the squares of the components of a two-form. -/
private theorem sum_sq_eq {f : Fin 4 → Fin 4 → ℝ} (hf : ∀ i j, f i j = -f j i) :
    ∑ i, ∑ j, f i j ^ 2 =
      2 * ∑ i : Fin 3, (f 0 i.succ ^ 2 + f (i + 1).succ (i + 2).succ ^ 2) := by
  have h0 (i) : f i i = 0 := by linarith [hf i i]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, h0, hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 1 3, hf 3 2]
  ring

/-- The sum of the squares of the components of a two-form in another frame. -/
private theorem sum_rotated_sq_le (R : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, rotated R f i j ^ 2 ≤ (∑ i, ∑ j, R i j ^ 2) ^ 2 * ∑ i, ∑ j, f i j ^ 2 := by
  have h (i j) : rotated R f i j ^ 2 ≤ (∑ k, R i k ^ 2) * (∑ l, R j l ^ 2) *
      ∑ k, ∑ l, f k l ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
      (fun p => R i p.1 * R j p.2) fun p => f p.1 p.2
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.sum_mul_sum] at h1
    exact h1
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sq (∑ i, ∑ j, R i j ^ 2)]

/-- The square of a two-form in another frame. -/
private theorem sum_mul_rotated (R : Matrix (Fin 4) (Fin 4) ℝ) {f : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ i j, f i j = -f j i) :
    ∑ i : Fin 3, rotated R f 0 i.succ * rotated R f (i + 1).succ (i + 2).succ =
      R.det * ∑ i : Fin 3, f 0 i.succ * f (i + 1).succ (i + 2).succ := by
  simp [rotated_eq_sum_minor R hf, minor, Fin.sum_univ_succ, Matrix.det_succ_row_zero,
    Fin.succAbove]
  ring

/-- A two-form is bounded by its square and its self-dual part in another frame. -/
private theorem sum_sq_le_selfDual {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : 0 < R.det) {N : ℝ}
    (h1 : ∑ i, ∑ j, R⁻¹ i j ^ 2 ≤ N) (h2 : R.det ≤ N) (h3 : R.det⁻¹ ≤ N) {f : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ i j, f i j = -f j i) :
    ∑ i : Fin 3, (f 0 i.succ ^ 2 + f (i + 1).succ (i + 2).succ ^ 2) ≤ N ^ 3 * (N ^ 3 *
      ∑ i, selfDual (rotated R f) i ^ 2 -
        2 * ∑ i : Fin 3, f 0 i.succ * f (i + 1).succ (i + 2).succ) := by
  set g := rotated R f with hg
  set q := ∑ i : Fin 3, f 0 i.succ * f (i + 1).succ (i + 2).succ
  have hN : 1 ≤ N := by
    have h4 := mul_inv_cancel₀ hR.ne'
    have h5 := inv_pos.2 hR
    nlinarith
  have hg' : ∀ i j, g i j = -g j i := fun i j => by
    simp only [hg, rotated, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hf l k]; ring
  have h4 : f = rotated R⁻¹ g := by
    rw [hg, rotated_rotated, Matrix.nonsing_inv_mul _ hR.ne'.isUnit, rotated_one]
  have h5 := sum_rotated_sq_le R⁻¹ g
  rw [← h4, sum_sq_eq hf, sum_sq_eq hg'] at h5
  have h6 : ∑ i : Fin 3, (g 0 i.succ ^ 2 + g (i + 1).succ (i + 2).succ ^ 2) =
      ∑ i, selfDual g i ^ 2 - 2 * (R.det * q) := by
    rw [← sum_mul_rotated R hf, ← hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [selfDual]; ring
  set s := ∑ i, selfDual g i ^ 2
  set e := ∑ i : Fin 3, (g 0 i.succ ^ 2 + g (i + 1).succ (i + 2).succ ^ 2)
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => by positivity
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have h7 : R.det⁻¹ * e = R.det⁻¹ * s - 2 * q := by
    rw [h6]
    field_simp
  calc _ ≤ N ^ 2 * e := by
        have h8 : (∑ i, ∑ j, R⁻¹ i j ^ 2) ^ 2 * e ≤ N ^ 2 * e := by gcongr
        linarith
    _ = N ^ 2 * (R.det * (R.det⁻¹ * e)) := by rw [mul_inv_cancel_left₀ hR.ne']
    _ ≤ N ^ 2 * (N * (R.det⁻¹ * e)) := by gcongr
    _ = N ^ 3 * (R.det⁻¹ * s - 2 * q) := by rw [h7]; ring
    _ ≤ N ^ 3 * (N ^ 3 * s - 2 * q) := by
        gcongr
        exact h3.trans (le_self_pow₀ hN (by simp))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ → T.Stretch}

/-- The metrics of a smooth family and their inverses are bounded on compact sets. -/
private theorem exists_stretch_le (hG : MetricFrame.IsSmoothFamily G) {K : Set Λ}
    (hK : IsCompact K) {L : Set M} (hL : IsCompact L) : ∃ N : ℝ, ∀ l ∈ K, ∀ x ∈ L,
      ∑ i, ∑ j, ((G l).toFun x)⁻¹ i j ^ 2 ≤ N ∧ ((G l).toFun x).det ≤ N ∧
        ((G l).toFun x).det⁻¹ ≤ N := by
  have h1 (z₀ : Λ × M) : ContinuousAt (fun z : Λ × M => (G z.1).turned (T.index z₀.2) z.2) z₀ :=
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ((hG _ a b).contMDiffAt
      (prod_mem_nhds Filter.univ_mem ((T.isOpen_source _).mem_nhds
        (T.mem_source_index _)))).continuousAt
  have h2 : Continuous fun z : Λ × M => ((G z.1).toFun z.2).det :=
    continuous_iff_continuousAt.2 fun z₀ => (continuous_id.matrix_det.continuousAt.comp
      (h1 z₀)).congr (.of_forall fun z => (G z.1).det_turned _ z.2)
  have h3 : Continuous fun z : Λ × M => ((G z.1).toFun z.2).det⁻¹ :=
    h2.inv₀ fun z => ((G z.1).det_pos z.2).ne'
  have h4 : Continuous fun z : Λ × M => ∑ i, ∑ j, ((G z.1).toFun z.2)⁻¹ i j ^ 2 :=
    continuous_iff_continuousAt.2 fun z₀ => by
      set k := T.index z₀.2
      have h5 := continuous_id.matrix_adjugate.continuousAt.comp (h1 z₀)
      have h6 (z : Λ × M) : ∑ i, ∑ j, ((G z.1).toFun z.2)⁻¹ i j ^ 2 = ∑ i, ∑ j,
          (((G z.1).toFun z.2).det⁻¹ * ((G z.1).turned k z.2).adjugate i j) ^ 2 := by
        have hd := Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k z.2)
        have h6 := sum_norm_rotated_sq hd.1 (((G z.1).toFun z.2)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ)
        simp only [Real.norm_eq_abs, sq_abs] at h6
        have h7 : (T.turn k z.2)⁻¹ = (T.turn k z.2)ᵀ :=
          Matrix.inv_eq_right_inv (T.turn_mul_transpose k z.2)
        have h8 : ((G z.1).toFun z.2).det⁻¹ • ((G z.1).turned k z.2).adjugate =
            T.turn k z.2 * ((G z.1).toFun z.2)⁻¹ * (T.turn k z.2)ᵀ := by
          rw [← (G z.1).det_turned k, ← Ring.inverse_eq_inv', ← Matrix.inv_def,
            MetricFrame.Stretch.turned, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← h7,
            Matrix.nonsing_inv_nonsing_inv _ (by rw [hd.2]; exact isUnit_one), h7, Matrix.mul_assoc]
        refine h6.symm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (· ^ 2) (Eq.trans ?_ (congrFun (congrFun h8 i) j).symm))
        simp only [rotated, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      refine ContinuousAt.congr ?_ (.of_forall fun z => (h6 z).symm)
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (h3.continuousAt.mul (continuousAt_pi.1 (continuousAt_pi.1 h5 a) b)).pow 2
  obtain ⟨N, hN⟩ := (hK.prod hL).bddAbove_image ((h4.add h2).add h3).continuousOn
  refine ⟨N, fun l hl x hx => ?_⟩
  have h5 := hN (mem_image_of_mem _ (show (l, x) ∈ K ×ˢ L from ⟨hl, hx⟩))
  have h6 : 0 ≤ ∑ i, ∑ j, ((G l).toFun x)⁻¹ i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h7 := (G l).det_pos x
  have h8 := inv_pos.2 h7
  change _ + _ + _ ≤ N at h5
  exact ⟨by linarith, by linarith, by linarith⟩

end

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  (S : SpincBundle T) {a : M → PiLp 2 fun _ : Fin 4 => ℝ}

/-- **The curvature for another metric.** -/
theorem curvature_stretch (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (G : T.Stretch)
    (i j : Fin 4) (x : M) : (S.stretch G).curvature (G.components a) i j x =
      rotated (G.toFun x) (fun i j => S.curvature a i j x) i j := by
  have ha' : (MetricBundle.trivial (T.stretch G) ℝ).forms.IsSmooth (G.components a) :=
    ((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha
  have h1 := (S.stretch G).curvature_lineForm ha' i j x
  have h2 : lineForm (G.components a) = G.components (lineForm a) := by
    funext y
    ext1 k
    change -(∑ j, G.toFun y k j • a y j) • _ = ∑ j, G.toFun y k j • -(a y j) • _
    simp only [neg_smul, smul_neg, Finset.sum_neg_distrib, Finset.sum_smul, smul_assoc]
  rw [S.algebra_stretch, h2,
    S.algebra.curvature_stretch G ((S.isConnection_lineForm ha).1.isSmoothAt x)] at h1
  have h3 : (Complex.I : ℍ[ℝ]) ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imI h
  simp only [rotated, S.curvature_lineForm ha, neg_smul, smul_neg, smul_smul,
    Finset.sum_neg_distrib, neg_inj, ← Finset.sum_smul] at h1
  exact (smul_left_injective ℝ h3 h1).symm

/-- **The energy** is bounded by the charge and the equations for another metric. -/
theorem exists_energyDensity_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set Λ} (hK : IsCompact K)
    {L : Set M} (hL : IsCompact L) : ∃ c > 0, ∀ l ∈ K, ∀ x ∈ L, ∀ v, S.pairs.IsSmooth v →
      S.energyDensity (fun x => (v x).fst) x ≤ c * (c *
        (‖S.theory.equation (G l) v x‖ ^ 2 + ‖(v x).snd‖ ^ 4) +
          2 * S.chargeDensity (fun x => (v x).fst) x) := by
  obtain ⟨N, hN⟩ := exists_stretch_le hG hK hL
  refine ⟨2 * max N 1 ^ 3, by positivity, fun l hl x hx v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN l hl x hx
  have hN' := le_max_left N 1
  have h4 := sum_sq_le_selfDual ((G l).det_pos x) (h1.trans hN') (h2.trans hN') (h3.trans hN')
    fun i j => S.curvature_swap (a := fun x => (v x).fst) i j x
  set n := max N 1 ^ 3
  have hn : 0 < n := by positivity
  set s := ∑ i, selfDual (rotated ((G l).toFun x) fun i j =>
    S.curvature (fun x => (v x).fst) i j x) i ^ 2
  set m := ‖S.theory.equation (G l) v x‖ ^ 2 + ‖(v x).snd‖ ^ 4
  set q := S.chargeDensity (fun x => (v x).fst) x with hq
  have h5 : s ≤ 2 * m := by
    have h6 (i : Fin 3) : (S.theory.equation (G l) v x).fst i.succ =
        selfDual (rotated ((G l).toFun x) fun i j => S.curvature (fun x => (v x).fst) i j x) i +
          spinorSquare (v x).snd i := by
      refine congrArg (fun f => selfDual f i + _) (funext fun j => funext fun k => ?_)
      exact S.curvature_stretch (MetricBundle.isSmooth_prod.1 hv).1 (G l) j k x
    have h7 : ∑ i : Fin 3, (S.theory.equation (G l) v x).fst i.succ ^ 2 ≤
        ‖S.theory.equation (G l) v x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
      simp only [Real.norm_eq_abs, sq_abs]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
    calc s ≤ ∑ i, (2 * (S.theory.equation (G l) v x).fst i.succ ^ 2 +
          2 * spinorSquare (v x).snd i ^ 2) := Finset.sum_le_sum fun i _ => by
            rw [h6]
            nlinarith [sq_nonneg (selfDual (rotated ((G l).toFun x) fun i j =>
              S.curvature (fun x => (v x).fst) i j x) i + 2 * spinorSquare (v x).snd i)]
      _ ≤ 2 * m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_spinorSquare_sq]
        have h8 : 0 ≤ ‖(v x).snd‖ ^ 4 := by positivity
        linarith
  have h6 : S.energyDensity (fun x => (v x).fst) x ≤ n * (n * s + 2 * q) := by
    rw [hq, chargeDensity, mul_neg, ← sub_eq_add_neg]
    exact h4
  have h7 : 0 ≤ S.energyDensity (fun x => (v x).fst) x := Finset.sum_nonneg fun _ _ => by positivity
  have h8 := (mul_nonneg_iff_of_pos_left hn).1 (h7.trans h6)
  calc _ ≤ n * (n * s + 2 * q) := h6
    _ ≤ 2 * n * (n * s + 2 * q) := by nlinarith
    _ ≤ 2 * n * (2 * n * m + 2 * q) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h5 hn.le]) (by positivity)

end SpincBundle

end FurtherProofs.MonopoleKnot
