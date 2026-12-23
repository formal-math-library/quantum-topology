/-
A ray that escapes in a surface of finite area ends in a cusp.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Counting
import Canon.Lemmas.Kleinian.FiniteArea.NearIdentity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Escape to a cusp

Let a discrete subgroup of `SL(2, ℝ)` have a set of finite area meeting all its orbits and let no
point of the orbit of `i` lie higher than `i`.  Then the vertical ray above `i` leaves every
neighbourhood of the orbit as fast as possible, so balls about its points at unit steps have
disjoint orbits and ever more elements move them little.  Such elements at consecutive points
commute, and the abelian group they generate contains a translation.

## Main results

* `Kleinian.FiniteArea.le_dist_imAxis`: a point not higher than `i` is far from high points.
* `Kleinian.FiniteArea.exists_translation_of_im_le_one`: the group contains a translation.
-/

open Matrix Filter Topology UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups ENNReal

noncomputable section

namespace Kleinian.FiniteArea

/-- The height of the image of `i`. -/
theorem im_smul_I (g : SL(2, ℝ)) : (g • I).im = 1 / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
  have h : (g • I).im = ((g : GL (Fin 2) ℝ) • I).im := rfl
  rw [h, UpperHalfPlane.im_smul_eq_div_normSq]
  simp [denom, Complex.normSq_apply]
  ring

/-- The displacement of `i`, in entries. -/
theorem cosh_dist_smul_I (g : SL(2, ℝ)) :
    Real.cosh (dist I (g • I)) = (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) / 2 := by
  rw [cosh_dist_smul, fixQuadratic]
  simp [Complex.normSq_apply]
  linarith [det_eq_one g]

/-- An element moving `i` at most `1/2` has entries at most `2`. -/
theorem entriesLE_two_of_dist_le {g : SL(2, ℝ)} (h : dist I (g • I) ≤ 1 / 2) :
    EntriesLE g.val 2 := by
  have h1 := cosh_dist_smul_I g
  have h2 : Real.cosh (dist I (g • I)) ≤ 2 := by
    refine (Real.cosh_le_cosh.2 (?_ : |dist I (g • I)| ≤ |(1 / 2 : ℝ)|)).trans ?_
    · rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · have h3 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      have h4 : Real.exp (-(1 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      rw [Real.cosh_eq]
      linarith [Real.exp_one_lt_d9]
  refine fun i j => abs_le_of_sq_le_sq ?_ (by norm_num)
  fin_cases i <;> fin_cases j <;> simp <;>
    nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1), sq_nonneg (g 1 0), sq_nonneg (g 1 1)]

/-- A point not higher than `i` is at least `t` away from `i e ^ t`. -/
theorem le_dist_imAxis {w : ℍ} (hw : w.im ≤ 1) {t : ℝ} (ht : 0 ≤ t) : t ≤ dist w (imAxis t) := by
  suffices h : Real.cosh t ≤ Real.cosh (dist w (imAxis t)) by
    have := Real.cosh_le_cosh.1 h
    rwa [abs_of_nonneg ht, abs_of_nonneg dist_nonneg] at this
  rw [UpperHalfPlane.cosh_dist', re_imAxis, im_imAxis, Real.cosh_eq, Real.exp_neg]
  have hs : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hy := w.im_pos
  field_simp
  nlinarith [sq_nonneg w.re, mul_nonneg (sub_nonneg.2 hw)
    (sub_nonneg.2 (hw.trans (hs.trans (le_self_pow₀ hs two_ne_zero))))]

/-- A conjugate of a discrete subgroup is discrete. -/
theorem discreteTopology_comap_conj (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (a : SL(2, ℝ)) :
    DiscreteTopology (Γ.comap (MulAut.conj a).toMonoidHom) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun x : Γ.comap (MulAut.conj a).toMonoidHom => (⟨a * x.1 * a⁻¹, x.2⟩ : Γ)) ?_ ?_
  · exact Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul
      continuous_const) _
  · exact fun x y h => Subtype.ext <| mul_left_cancel (mul_right_cancel (Subtype.ext_iff.1 h))

/-- The centraliser of an element other than `±1` is commutative. -/
theorem commute_of_commute {g x y : SL(2, ℝ)} (h1 : g ≠ 1) (h2 : g ≠ -1) (hx : Commute g x)
    (hy : Commute g y) : Commute x y := by
  set f : SL(2, ℝ) →* SL(2, ℂ) := SpecialLinearGroup.map (algebraMap ℝ ℂ)
  have hf : Function.Injective f := fun u v h => by
    have e : ∀ i j, u i j = v i j := fun i j => Complex.ofReal_injective
      (congrArg (fun m : SL(2, ℂ) => m i j) h)
    exact sl_ext (e 0 0) (e 0 1) (e 1 0) (e 1 1)
  have hneg : f (-1) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f]
  have h := (Hyperbolic.commute_of_commute_of_ne (fun h => h1 (hf (h.trans f.map_one.symm)))
    (fun h => h2 (hf (h.trans hneg.symm))) (hx.map f) (hy.map f)).eq
  rw [← map_mul, ← map_mul] at h
  exact hf h

/-- Among many elements with bounded entries two differ by an element near the identity. -/
theorem exists_ne_entriesLE_sub_one {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ S : Finset SL(2, ℝ), (∀ h ∈ S, EntriesLE h.val 2) → K < S.card →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ EntriesLE ((x⁻¹ * y).val - 1) ε := by
  classical
  set δ := ε / 4 with hδ
  set N : ℤ := ⌈2 / δ⌉ + 1 with hN
  refine ⟨(Fintype.piFinset fun _ : Fin 2 =>
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-N) N).card, fun S hS hcard => ?_⟩
  have hδ0 : 0 < δ := by positivity
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun (h : SL(2, ℝ)) i j => ⌊h i j / δ⌋) fun h hh => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i j
      have h1 : |h i j / δ| ≤ 2 / δ := by
        rw [abs_div, abs_of_pos hδ0]
        exact div_le_div_of_nonneg_right (hS h hh i j) hδ0.le
      have h2 := Int.le_ceil (2 / δ)
      rw [abs_le] at h1
      refine ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast [hN] <;> linarith
  refine ⟨x, hx, y, hy, hne, ?_⟩
  have hd : EntriesLE (y.val - x.val) δ := fun i j => by
    have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (congrFun hxy i) j)
    rw [← sub_div, abs_div, abs_of_pos hδ0, div_lt_one hδ0, abs_sub_comm] at h
    exact h.le
  have e : (x⁻¹ * y).val - 1 = (x⁻¹).val * (y.val - x.val) := by
    have h1 : (x⁻¹).val * x.val = 1 := congrArg Subtype.val (inv_mul_cancel x)
    rw [mul_sub, h1]
    rfl
  rw [e]
  exact fun i j => (entriesLE_mul (entriesLE_inv (hS x hx)) hd i j).trans (by linarith)

/-- The diagonal element taking `i` to `i e ^ t`. -/
def axisShift (t : ℝ) : SL(2, ℝ) :=
  slDilation (Real.exp (t / 2)) (Real.exp_pos _).ne'

/-- The image of `i`. -/
theorem axisShift_smul_I (t : ℝ) : axisShift t • I = imAxis t := by
  have h : (I : ℍ) = imAxis 0 := UpperHalfPlane.ext (Complex.ext (by simp) (by simp [imAxis]))
  rw [h, axisShift, slDilation_smul_imAxis, zero_add, Real.log_pow, Real.log_exp]
  congr 1
  push_cast
  ring

/-- Conjugation by the shift, in entries. -/
theorem inv_axisShift_mul_apply (u : SL(2, ℝ)) (t : ℝ) :
    ((axisShift t)⁻¹ * u * axisShift t) 0 0 = u 0 0 ∧
    ((axisShift t)⁻¹ * u * axisShift t) 0 1 = u 0 1 * Real.exp (-t) ∧
    ((axisShift t)⁻¹ * u * axisShift t) 1 0 = u 1 0 * Real.exp t ∧
    ((axisShift t)⁻¹ * u * axisShift t) 1 1 = u 1 1 := by
  have h : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hA : (axisShift t).val = !![Real.exp (t / 2), 0; 0, (Real.exp (t / 2))⁻¹] := rfl
  rw [Real.exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hA, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
    field_simp

/-- **An escaping ray ends in a cusp.** -/
theorem exists_translation_of_im_le_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] {D : Set ℍ}
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hmeet : ∀ z, ∃ γ ∈ Γ, γ • z ∈ D)
    (him : ∀ γ ∈ Γ, (γ • I).im ≤ 1) :
    ∃ g ∈ Γ, g 1 0 = 0 ∧ g 0 0 = g 1 1 ∧ g 0 1 ≠ 0 := by
  classical
  have := Gluing.countable_subgroup_of_discrete Γ
  set p : ℕ → ℍ := fun n => imAxis n with hp
  -- balls about the points of the ray have disjoint orbits
  have hle : ∀ n m : ℕ, ∀ γ ∈ Γ, ∀ x ∈ Metric.ball (p n) (1 / 4),
      γ • x ∈ Metric.ball (p m) (1 / 4) → m ≤ n := by
    intro n m γ hγ x hx hγx
    rw [Metric.mem_ball] at hx hγx
    have h1 : dist (γ • I) (γ • p n) = n := by
      have hI : (I : ℍ) = imAxis 0 :=
        UpperHalfPlane.ext (Complex.ext (by simp) (by simp [imAxis]))
      rw [dist_smul, hp, hI, isometry_imAxis.dist_eq, Real.dist_eq]
      simp
    have h2 : (m : ℝ) < n + 1 / 2 := by
      have := le_dist_imAxis (him γ hγ) (Nat.cast_nonneg (α := ℝ) m)
      have h3 : dist (γ • p n) (γ • x) < 1 / 4 := by rwa [dist_smul, dist_comm]
      linarith [dist_triangle (γ • I) (γ • p n) (p m), dist_triangle (γ • p n) (γ • x) (p m)]
    by_contra hcon
    have : ((n : ℝ) + 1) ≤ m := by exact_mod_cast not_le.1 hcon
    linarith
  -- so more and more elements move them little
  set S : ℕ → Finset SL(2, ℝ) := fun n => (Gluing.finite_setOf_dist_le Γ (p n) (1 / 2)).toFinset
    with hS
  obtain ⟨K, hK⟩ := exists_ne_entriesLE_sub_one (ε := 1 / 3000) (by norm_num)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, K < (S n).card := by
    by_contra hcon
    push Not at hcon
    have hinf : {n | (S n).card ≤ K}.Infinite := by
      refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
      obtain ⟨n, hn, hn'⟩ := hcon (b + 1)
      exact absurd (hb hn') (by omega)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt
      (Gluing.volume_ball_pos I (by norm_num : (0 : ℝ) < 1 / 4)).ne'
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hfin)
    obtain ⟨T, hT, hTcard⟩ := hinf.exists_subset_card_eq N
    have h := sum_measure_le_mul (G := Γ) (μ := (volume : Measure ℍ)) hD
      (fun z => by obtain ⟨γ, hγ, h⟩ := hmeet z; exact ⟨⟨γ, hγ⟩, h⟩) (T := T)
      (S := fun n => Metric.ball (p n) (1 / 4)) (fun _ _ => measurableSet_ball) (k := K)
      (fun n hn => ⟨(S n).subtype (· ∈ Γ), ?_, fun γ x hx hγx => ?_⟩)
      (fun n _ m _ γ x hx hγx => ?_)
    · refine absurd (le_trans (le_of_eq ?_) h) (not_le.2 hN)
      rw [Finset.sum_congr rfl fun n _ => Gluing.volume_ball_eq (p n) (1 / 4), Finset.sum_const,
        hTcard, nsmul_eq_mul]
    · rw [Finset.card_subtype]
      exact (Finset.card_filter_le _ _).trans (hT hn)
    · rw [Finset.mem_subtype, hS, Set.Finite.mem_toFinset]
      refine ⟨γ.2, ?_⟩
      rw [Metric.mem_ball] at hx hγx
      have h3 : dist ((γ : SL(2, ℝ)) • x) ((γ : SL(2, ℝ)) • p n) < 1 / 4 := by rwa [dist_smul]
      have h4 : dist (p n) ((γ : SL(2, ℝ)) • x) < 1 / 4 := by rw [dist_comm]; exact hγx
      linarith [dist_triangle (p n) ((γ : SL(2, ℝ)) • x) ((γ : SL(2, ℝ)) • p n)]
    · refine le_antisymm ?_ (hle n m _ γ.2 x hx hγx)
      refine hle m n _ (inv_mem γ.2) _ hγx ?_
      rwa [show ((γ : SL(2, ℝ))⁻¹ • γ • x) = x from inv_smul_smul (γ : SL(2, ℝ)) x]
  -- elements near the identity at consecutive points
  have hex : ∀ k : ℕ, ∃ u ∈ Γ, u ≠ 1 ∧
      EntriesLE (((axisShift ((N₀ + k : ℕ) : ℝ))⁻¹ * u *
        axisShift ((N₀ + k : ℕ) : ℝ)).val - 1) (1 / 3000) := by
    intro k
    set n := N₀ + k with hn
    set a := axisShift (n : ℝ)
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := hK ((S n).image fun g => a⁻¹ * g * a)
      (fun h hh => by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
        refine entriesLE_two_of_dist_le ?_
        rw [← dist_smul a, mul_smul, mul_smul, smul_inv_smul, axisShift_smul_I]
        exact ((Set.Finite.mem_toFinset _).1 hg).2)
      (by
        rw [Finset.card_image_of_injective _ fun g h e =>
          mul_left_cancel (mul_right_cancel e)]
        exact hN₀ n (by omega))
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨g⁻¹ * h, mul_mem (inv_mem ((Set.Finite.mem_toFinset _).1 hg).1)
      ((Set.Finite.mem_toFinset _).1 hh).1, fun e => hne (by rw [inv_mul_eq_one.1 e]), ?_⟩
    rwa [show a⁻¹ * (g⁻¹ * h) * a = (a⁻¹ * g * a)⁻¹ * (a⁻¹ * h * a) by group]
  choose u huΓ hu1 hu using hex
  have hu00 : ∀ k, |u k 0 0 - 1| ≤ 1 / 3000 ∧ |u k 1 1 - 1| ≤ 1 / 3000 ∧
      |u k 0 1| ≤ Real.exp (N₀ + k : ℕ) * (1 / 3000) ∧
      |u k 1 0| ≤ Real.exp (-((N₀ + k : ℕ) : ℝ)) * (1 / 3000) := by
    intro k
    obtain ⟨e00, e01, e10, e11⟩ := inv_axisShift_mul_apply (u k) ((N₀ + k : ℕ) : ℝ)
    have b00 := hu k 0 0
    have b01 := hu k 0 1
    have b10 := hu k 1 0
    have b11 := hu k 1 1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
      Matrix.one_apply_ne one_ne_zero, sub_zero, e00, e01, e10, e11] at b00 b01 b10 b11
    rw [Real.exp_neg, abs_mul, abs_inv, Real.abs_exp, mul_inv_le_iff₀ (Real.exp_pos _)] at b01
    rw [abs_mul, Real.abs_exp, ← le_div_iff₀ (Real.exp_pos _)] at b10
    refine ⟨b00, b11, by linarith, ?_⟩
    rwa [Real.exp_neg, ← div_eq_inv_mul]
  have hune : ∀ k, u k ≠ -1 := fun k e => by
    have := (hu00 k).1
    rw [e] at this
    norm_num at this
  have hcons : ∀ k, Commute (u k) (u (k + 1)) := by
    intro k
    set t : ℝ := ((N₀ + k : ℕ) : ℝ)
    set a := axisShift t
    have := discreteTopology_comap_conj Γ a
    have hmem : ∀ l, a⁻¹ * u l * a ∈ Γ.comap (MulAut.conj a).toMonoidHom := fun l => by
      simp [mul_assoc, huΓ l]
    have hw : EntriesLE (((axisShift t)⁻¹ * u (k + 1) * axisShift t).val - 1) (1 / 1000) := by
      obtain ⟨e00, e01, e10, e11⟩ := inv_axisShift_mul_apply (u (k + 1)) t
      obtain ⟨c00, c11, c01, c10⟩ := hu00 (k + 1)
      rw [show ((N₀ + (k + 1) : ℕ) : ℝ) = t + 1 by simp [t]; ring] at c01 c10
      have he : Real.exp (1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he' : Real.exp (-1 : ℝ) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      simp only [EntriesLE, Fin.forall_fin_two, Matrix.sub_apply, e00, e01, e10, e11,
        Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero,
        sub_zero, abs_mul, Real.abs_exp]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linarith
      · calc |u (k + 1) 0 1| * Real.exp (-t)
            ≤ Real.exp (t + 1) * (1 / 3000) * Real.exp (-t) := by gcongr
          _ = Real.exp 1 * (1 / 3000) := by rw [mul_right_comm, ← Real.exp_add]; ring_nf
          _ ≤ _ := by linarith
      · calc |u (k + 1) 1 0| * Real.exp t
            ≤ Real.exp (-(t + 1)) * (1 / 3000) * Real.exp t := by gcongr
          _ = Real.exp (-1) * (1 / 3000) := by rw [mul_right_comm, ← Real.exp_add]; ring_nf
          _ ≤ _ := by linarith
      · linarith
    have := (commute_of_near_one (hmem k) (hmem (k + 1))
      (fun i j => (hu k i j).trans (by norm_num)) hw).map (MulAut.conj a).toMonoidHom
    simpa [mul_assoc] using this
  have hall : ∀ k, Commute (u 0) (u k) := fun k => by
    induction k with
    | zero => exact Commute.refl _
    | succ k ih => exact commute_of_commute (hu1 k) (hune k) ih.symm (hcons k)
  set g := u 0 with hg
  refine ⟨g, huΓ 0, ?_⟩
  have h10 : g 1 0 = 0 := by
    by_contra hc
    have hlim : Tendsto u atTop (𝓝 1) := by
      have t10 : Tendsto (fun k => u k 1 0) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ((hu00 k).2.2.2).trans ?_)
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
        simp only [Function.comp_apply]
        refine (mul_le_of_le_one_right (Real.exp_pos _).le (by norm_num)).trans
          (Real.exp_le_exp.2 ?_)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) N₀]
      have e : ∀ k, u k 0 1 = g 0 1 / g 1 0 * u k 1 0 ∧
          u k 0 0 - u k 1 1 = (g 0 0 - g 1 1) / g 1 0 * u k 1 0 := fun k => by
        have h : g.val * (u k).val = (u k).val * g.val := congrArg Subtype.val (hall k).eq
        have h00 := congrFun (congrFun h 0) 0
        have h1 := congrFun (congrFun h 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h1
        constructor <;> field_simp
        · linear_combination -h00
        · linear_combination h1
      have t01 : Tendsto (fun k => u k 0 1) atTop (𝓝 0) := by
        simpa [funext fun k => (e k).1] using t10.const_mul (g 0 1 / g 1 0)
      have td : Tendsto (fun k => u k 0 0 - u k 1 1) atTop (𝓝 0) := by
        simpa [funext fun k => (e k).2] using t10.const_mul ((g 0 0 - g 1 1) / g 1 0)
      have ts : Tendsto (fun k => u k 0 0 + u k 1 1) atTop (𝓝 2) := by
        have hs : ∀ k, u k 0 0 + u k 1 1 =
            √((u k 0 0 - u k 1 1) ^ 2 + 4 * (1 + u k 0 1 * u k 1 0)) := fun k => by
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq]
          · linear_combination (-4) * det_eq_one (u k)
          · nlinarith [det_eq_one (u k), sq_nonneg (u k 0 0 + u k 1 1)]
          · linarith [abs_le.1 (hu00 k).1, abs_le.1 (hu00 k).2.1]
        rw [funext hs]
        have h4 := ((td.pow 2).add ((((t01.mul t10).const_add 1)).const_mul 4)).sqrt
        have e2 : √((0 : ℝ) ^ 2 + 4 * (1 + 0 * 0)) = 2 := by
          rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
        rwa [e2] at h4
      refine tendsto_of_entries ?_
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, t01⟩, t10, ?_⟩
      · simpa [← add_div] using (ts.add td).div_const 2
      · simpa [← add_div] using (ts.sub td).div_const 2
    obtain ⟨k, hk⟩ := (eventually_eq_of_tendsto huΓ hlim).exists
    exact hu1 k hk
  have hb : ∀ γ ∈ Γ, γ 1 0 = 0 → 1 ≤ γ 1 1 ^ 2 := fun γ hγ hc => by
    have h := him γ hγ
    rw [im_smul_I, hc, zero_pow two_ne_zero, zero_add, div_le_one] at h
    · exact h
    · refine sq_pos_iff.2 fun h0 => ?_
      have := det_eq_one γ
      rw [hc, h0] at this
      norm_num at this
  have h11 := hb g (huΓ 0) h10
  have h00 := hb g⁻¹ (inv_mem (huΓ 0))
    (by simp [Matrix.adjugate_fin_two, h10])
  rw [show g⁻¹ 1 1 = g 0 0 by simp [Matrix.adjugate_fin_two]] at h00
  have hdet := det_eq_one g
  rw [h10, mul_zero, sub_zero] at hdet
  have hsq : g 0 0 ^ 2 = 1 := by nlinarith
  have heq : g 0 0 = g 1 1 := by
    linear_combination g 1 1 * hsq - g 0 0 * hdet
  refine ⟨h10, heq, fun h01 => ?_⟩
  rcases sq_eq_one_iff.1 hsq with h | h
  · exact hu1 0 (sl_ext (by simpa using h) (by simpa using h01) (by simpa using h10)
      (by simpa using heq.symm.trans h))
  · exact hune 0 (sl_ext (by simpa using h) (by simpa using h01) (by simpa using h10)
      (by simpa using heq.symm.trans h))

end Kleinian.FiniteArea
