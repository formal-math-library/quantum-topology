/-
Generators of the fundamental group of the plane without finitely many points.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GoldmanTuraev.Geometry.RayFree
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Loops in the plane without finitely many points

The fundamental group of the plane without the points `b j` is free on loops that run
counterclockwise round one of the points each, and their product, in a suitable order, is a circle
round all of them.

## Main results

* `GromovWitten.exists_loops`: the loops.
-/

open Set Filter Topology Function
open GoldmanTuraev
open scoped Real

noncomputable section

namespace GromovWitten

variable {r : ℕ}

/-- In a suitable direction finitely many points of the plane have different projections. -/
theorem exists_injective_re {b : Fin r → ℂ} (hb : Injective b) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ Injective fun j => (κ * b j).re := by
  have hfin : (⋃ i, ⋃ j, {t : ℝ | i ≠ j ∧
      (b i).re - t * (b i).im = (b j).re - t * (b j).im}).Finite := by
    refine finite_iUnion fun i => finite_iUnion fun j => Set.Subsingleton.finite ?_
    rintro t ⟨hij, ht⟩ t' ⟨-, ht'⟩
    by_contra hne
    have him : (b i).im = (b j).im := mul_left_cancel₀ (sub_ne_zero.2 hne) (by linarith)
    exact hij (hb (Complex.ext (by rw [him] at ht; linarith) him))
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  have h0 : (1 : ℂ) + t * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine ⟨(1 + t * Complex.I) / ‖(1 : ℂ) + t * Complex.I‖, by simp [h0], fun i j hij => ?_⟩
  by_contra hne
  refine ht (mem_iUnion₂.2 ⟨i, j, hne, ?_⟩)
  have hre : ∀ z : ℂ, ((1 + t * Complex.I) / ‖(1 : ℂ) + t * Complex.I‖ * z).re =
      (z.re - t * z.im) / ‖(1 : ℂ) + t * Complex.I‖ := fun z => by
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp
  simp only [hre] at hij
  exact (div_left_inj' (norm_ne_zero_iff.2 h0)).1 hij

/-- A product of generators as a word. -/
theorem prod_map_of {α : Type*} (l : List α) :
    (l.map FreeGroup.of).prod = FreeGroup.mk (l.map fun a => (a, true)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, FreeGroup.of, FreeGroup.mul_mk]; rfl

/-- The clockwise circle round all feet is the product of the loops crossing the rays. -/
theorem hol_bigCircle (R : Rays r) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, R.foot j 0 ^ 2 + R.foot j 1 ^ 2 < L ^ 2) (f : C(ℝ, R.space))
    (hf : ∀ t, (f t).1 = !₂[-(L * Real.sin t), -(L * Real.cos t)]) :
    R.hol f 0 (2 * π) = R.toPi (List.ofFn FreeGroup.of).prod := by
  have hpi := Real.pi_pos
  have hx : ∀ t, (f t).1 0 = L * Real.sin (t - π) := fun t => by simp [hf, Real.sin_sub_pi]
  have hy : ∀ t, (f t).1 1 = -(L * Real.cos t) := fun t => by simp [hf]
  have habs : ∀ j, R.foot j 0 / L ∈ Ioo (-1 : ℝ) 1 := fun j => by
    have := abs_lt_of_sq_lt_sq' (by nlinarith [hL j, sq_nonneg (R.foot j 1)] :
      R.foot j 0 ^ 2 < L ^ 2) hL0.le
    rw [mem_Ioo, lt_div_iff₀ hL0, div_lt_iff₀ hL0]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨T, hT⟩ : ∃ T : Fin r → ℝ, ∀ j, T j - π = Real.arcsin (R.foot j 0 / L) :=
    ⟨fun j => Real.arcsin (R.foot j 0 / L) + π, fun j => add_sub_cancel_right _ _⟩
  have hTmono : StrictMono T := fun i j hij => (sub_lt_sub_iff_right π).1 <| by
    rw [hT, hT]
    exact Real.strictMonoOn_arcsin (Ioo_subset_Icc_self (habs i)) (Ioo_subset_Icc_self (habs j))
      (div_lt_div_of_pos_right (R.strictMono hij) hL0)
  have hs : ∀ j, T j - π ∈ Ioo (-(π / 2)) (π / 2) := fun j => by
    rw [hT]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (habs j).1, Real.arcsin_lt_pi_div_two.2 (habs j).2⟩
  have hxT : ∀ j, (f (T j)).1 0 = R.foot j 0 := fun j => by
    rw [hx, hT, Real.sin_arcsin (habs j).1.le (habs j).2.le, mul_div_cancel₀ _ hL0.ne']
  have hsq : ∀ t j, (f t).1 0 = R.foot j 0 → R.foot j 1 ^ 2 < (L * Real.cos t) ^ 2 := by
    intro t j h
    have h1 := hL j
    rw [← h, hx, Real.sin_sub_pi] at h1
    nlinarith [Real.sin_sq_add_cos_sq t]
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · rw [R.hol_eq_one f fun t _ i => h.elim i, List.ofFn_eq_nil_iff.2 (by
      by_contra hr
      exact h.elim ⟨0, Nat.pos_of_ne_zero hr⟩)]
    exact (map_one R.toPi).symm
  rw [R.hol_eq_toPi f (fun t => (invFun T t, true)) (List.ofFn T) 0 (2 * π)
    (by positivity) (List.pairwise_ofFn.2 fun i j hij => hTmono hij) ?_ ?_]
  · rw [List.map_ofFn, List.ofFn_eq_map, List.ofFn_eq_map, prod_map_of]
    simp [comp_def, leftInverse_invFun hTmono.injective _]
  · intro t ht
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ht
    refine ⟨⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩, ?_⟩
    simp only [Rays.CrossesAt, leftInverse_invFun hTmono.injective j, if_true, one_mul]
    refine ⟨hxT j, ?_, ?_⟩
    · have hcos : 0 < -Real.cos (T j) := by
        rw [← Real.cos_sub_pi]
        exact Real.cos_pos_of_mem_Ioo (hs j)
      rw [hy]
      refine (abs_lt_of_sq_lt_sq' ((hsq _ j (hxT j)).trans_eq (neg_sq _).symm) ?_).2
      nlinarith
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
        (show π / 2 < T j by linarith [(hs j).1]) (show T j < 3 * π / 2 by linarith [(hs j).2])),
        self_mem_nhdsWithin] with t ht hne
      have hmem : ∀ {s : ℝ}, s ∈ Ioo (π / 2) (3 * π / 2) → s - π ∈ Icc (-(π / 2)) (π / 2) :=
        fun hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hTj := Ioo_subset_Icc_self (hs j)
      rw [← hxT j, hx, hx, ← mul_sub]
      rcases lt_or_gt_of_ne (show t ≠ T j from hne) with h | h
      · have := Real.strictMonoOn_sin (hmem ht) hTj (sub_lt_sub_right h π)
        exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hL0 (by linarith))
      · have := Real.strictMonoOn_sin hTj (hmem ht) (sub_lt_sub_right h π)
        exact mul_pos (by linarith) (mul_pos hL0 (by linarith))
  · intro t ht hne i hi
    have hi0 : (f t).1 0 = R.foot i 0 := hi
    show (f t).1 1 < _
    rw [hy]
    by_cases hc : 0 ≤ Real.cos t
    · exact (abs_lt_of_sq_lt_sq' (hsq t i hi0) (mul_nonneg hL0.le hc)).1
    · refine absurd ((List.mem_ofFn' _ _).2 ⟨i, ?_⟩) hne
      have h1 : π / 2 < t := not_le.1 fun h => hc
        (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) h)
      have h2 : t < 3 * π / 2 := not_le.1 fun h => hc <| by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [ht.2])
      rw [← sub_left_inj (a := π), hT, ← hi0, hx, mul_div_cancel_left₀ _ hL0.ne',
        Real.arcsin_sin (by linarith) (by linarith)]

/-- The element of a closed piece of a curve is that of the loop it runs through, moved to the base
point. -/
theorem unop_hol (R : Rays r) (f : C(ℝ, R.space)) {a c : ℝ} {y : R.space} (ha : f a = y)
    (hc : f c = y) : (R.hol f a c).unop = FundamentalGroup.fromPath
      (((R.tail y).trans ((R.piece f a c).cast ha.symm hc.symm)).trans (R.tail y).symm) := by
  rw [Rays.hol, ← R.holOf_cast _ ha.symm hc.symm]
  rfl

/-- The image of the inverse of a loop that is moved to another base point. -/
theorem symm_map_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : C(X, Y))
    {x y : X} (δ : Path.Homotopic.Quotient x y) (c : Path.Homotopic.Quotient y y) :
    (((δ.trans c).trans δ.symm).map h).symm =
      ((δ.map h).trans (c.map h).symm).trans (δ.map h).symm := by
  induction δ with | mk δ =>
  induction c with | mk c =>
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.trans_symm, ← Path.map_symm,
    Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- **Generating loops.**  The loop `g j` runs counterclockwise round `b j`, and the product of all
in the order `ρ` is the circle through the base point. -/
theorem exists_loops {b : Fin r → ℂ} (hb : Injective b) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, ‖b j‖ < L) :
    ∃ (z₀ : ↥(range b)ᶜ) (g : Fin r → FundamentalGroup ↥(range b)ᶜ z₀) (ρ : Equiv.Perm (Fin r)),
      ‖(z₀ : ℂ)‖ = L ∧ Bijective (FreeGroup.lift g) ∧
      (∀ c : Path z₀ z₀, (∀ t, (c t : ℂ) = z₀ * Complex.exp (2 * π * t * Complex.I)) →
        (List.ofFn fun k => g (ρ k)).prod = FundamentalGroup.fromPath (.mk c)) ∧
      ∀ j, ∀ ε > (0 : ℝ), ∃ (η : ℂ) (y : ↥(range b)ᶜ) (δ : Path.Homotopic.Quotient z₀ y),
        η ≠ 0 ∧ ‖η‖ < ε ∧ (y : ℂ) = b j + η ∧
        ∀ c : Path y y, (∀ t, (c t : ℂ) = b j + η * Complex.exp (2 * π * t * Complex.I)) →
          g j = FundamentalGroup.fromPath ((δ.trans (.mk c)).trans δ.symm) := by
  obtain ⟨κ, hκ, hκb⟩ := exists_injective_re hb
  have hκ0 : κ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ]; exact one_ne_zero)
  set ρ := Tuple.sort fun j => (κ * b j).re
  have hρ : StrictMono fun k => (κ * b (ρ k)).re :=
    (Tuple.monotone_sort fun j => (κ * b j).re).strictMono_of_injective (hκb.comp ρ.injective)
  let ψ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hψ : ∀ z, ψ z = !₂[z.re, z.im] := fun z => by
    ext i
    fin_cases i <;> simp [ψ]
  let R : Rays r :=
    { foot := fun k => ψ (κ * b (ρ k))
      base := !₂[0, -L]
      strictMono := fun i j hij => by simpa [hψ] using hρ hij
      below := fun k => by
        have h1 := (Complex.abs_im_le_norm (κ * b (ρ k))).trans_lt
          (by rw [norm_mul, hκ, one_mul]; exact hL (ρ k))
        simpa [hψ] using (abs_lt.1 h1).1 }
  let K : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := (Homeomorph.mulLeft₀ κ hκ0).trans ψ.toHomeomorph
  let H : ↥(range b)ᶜ ≃ₜ R.space := K.subtype fun z => not_congr (by
    show (∃ j, b j = z) ↔ ∃ k, ψ (κ * b (ρ k)) = ψ (κ * z)
    simp only [ψ.injective.eq_iff, mul_right_inj' hκ0]
    exact (ρ.surjective.exists (p := fun j => b j = z)))
  have hH : ∀ z, (H z).1 = ψ (κ * z) := fun _ => rfl
  set z₀ := H.symm R.basePoint
  let Φ := FundamentalGroup.map (H.symm : C(R.space, ↥(range b)ᶜ)) R.basePoint
  have hΦ : Bijective Φ := FundamentalGroup.map_homeomorph_bijective H.symm _
  let Θ : FreeGroup (Fin r) →* FundamentalGroup ↥(range b)ᶜ z₀ :=
    Φ.comp ((MulEquiv.inv' (FundamentalGroup R.space R.basePoint)).symm.toMonoidHom.comp R.toPi)
  have hΘ : ∀ x, Θ x = (Φ (R.toPi x).unop)⁻¹ := fun x => by
    rw [← map_inv]
    rfl
  have hz₀ : κ * z₀ = -(L * Complex.I) := ψ.injective <| by
    rw [← hH, H.apply_symm_apply, hψ]
    simp [R, Rays.basePoint]
  have hnorm : ‖(z₀ : ℂ)‖ = L := by
    have h := congrArg norm hz₀
    rw [norm_mul, hκ, one_mul] at h
    simpa [abs_of_pos hL0] using h
  have key : ∀ (f : C(ℝ, R.space)) (y : R.space) (h0 : f 0 = y) (h1 : f (2 * π) = y)
      (c : Path (H.symm y) (H.symm y)), (∀ t, H (c t) = f (2 * π * (1 - t))) →
      (Φ (R.hol f 0 (2 * π)).unop)⁻¹ = FundamentalGroup.fromPath
        ((((R.tail y).map (H.symm : C(R.space, ↥(range b)ᶜ))).trans (.mk c)).trans
          ((R.tail y).map (H.symm : C(R.space, ↥(range b)ᶜ))).symm) := by
    intro f y h0 h1 c hc
    rw [unop_hol R f h0 h1]
    refine (symm_map_conj (H.symm : C(R.space, ↥(range b)ᶜ)) _ _).trans ?_
    congr 2
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    refine H.injective ?_
    show H (H.symm (f (Path.segment 0 (2 * π) (unitInterval.symm t)))) = _
    rw [H.apply_symm_apply, hc]
    congr 1
    simp [AffineMap.lineMap_apply_module, mul_comm]
  refine ⟨z₀, fun j => Θ (.of (ρ.symm j)), ρ, hnorm, ?_, fun c hc => ?_, fun j ε hε => ?_⟩
  · have h : FreeGroup.lift (fun j => Θ (.of (ρ.symm j))) =
        Θ.comp (FreeGroup.freeGroupCongr ρ.symm).toMonoidHom := by
      ext
      simp
    rw [h]
    exact (hΦ.comp ((MulEquiv.inv' _).symm.bijective.comp
      ⟨R.toPi_injective, R.toPi_surjective⟩)).comp (FreeGroup.freeGroupCongr ρ.symm).bijective
  · have hmem : ∀ t : ℝ, (z₀ : ℂ) * Complex.exp ((-t : ℝ) * Complex.I) ∈ (range b)ᶜ := by
      rintro t ⟨j, hj⟩
      have h := hL j
      rw [hj, norm_mul, hnorm, Complex.norm_exp_ofReal_mul_I, mul_one] at h
      exact h.false
    let f : C(ℝ, R.space) := ⟨fun t => H ⟨_, hmem t⟩, H.continuous.comp (by fun_prop)⟩
    have hf : ∀ t, (f t).1 = !₂[-(L * Real.sin t), -(L * Real.cos t)] := fun t => by
      show ψ (κ * (z₀ * Complex.exp ((-t : ℝ) * Complex.I))) = _
      rw [← mul_assoc, hz₀, hψ]
      simp [Complex.exp_re, Complex.exp_im]
    have h := hol_bigCircle R hL0 (fun k => by
      have h := hL (ρ k)
      rw [← one_mul ‖b (ρ k)‖, ← hκ, ← norm_mul] at h
      have h' := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h'
      simpa [R, hψ, sq] using h') f hf
    have h0 : f 0 = R.basePoint := Subtype.ext (by simp [hf, R, Rays.basePoint])
    have h1 : f (2 * π) = R.basePoint := Subtype.ext (by simp [hf, R, Rays.basePoint])
    simp only [ρ.symm_apply_apply]
    rw [show (fun k => Θ (FreeGroup.of k)) = Θ ∘ FreeGroup.of from rfl, ← List.map_ofFn,
      ← map_list_prod, hΘ, ← h, key f _ h0 h1 c fun t => ?_, R.tail_basePoint]
    · exact congrArg FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.trans_refl _).trans (Path.Homotopic.Quotient.refl_trans _))
    · refine congrArg H (Subtype.ext ((hc t).trans ?_))
      show _ = (z₀ : ℂ) * Complex.exp ((-(2 * π * (1 - t)) : ℝ) * Complex.I)
      rw [← Complex.exp_periodic.sub_eq (2 * π * t * Complex.I)]
      congr 2
      push_cast
      ring
  · -- a small circle
    obtain ⟨k, rfl⟩ := ρ.surjective j
    set η : ℝ := min R.gap ε / 2
    have hη : 0 < η := half_pos (lt_min R.gap_pos hε)
    have hηg : η < R.gap := (half_lt_self (lt_min R.gap_pos hε)).trans_le (min_le_left _ _)
    have hηε : η < ε := (half_lt_self (lt_min R.gap_pos hε)).trans_le (min_le_right _ _)
    have hmem : ∀ t : ℝ, b (ρ k) + κ⁻¹ * η * Complex.exp ((-t : ℝ) * Complex.I) ∈ (range b)ᶜ := by
      rintro t ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := ρ.surjective j
      have hi : κ * b (ρ i) = κ * b (ρ k) + η * Complex.exp ((-t : ℝ) * Complex.I) := by
        rw [hj]
        field_simp
      have hik : i = k := R.eq_of_abs_sub_lt_gap <| by
        have h := congrArg Complex.re hi
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
        have h' : R.foot i 0 - R.foot k 0 = η * Real.cos (-t) := by simp [R, hψ, h]
        rw [h', abs_mul, abs_of_pos hη]
        exact (mul_le_of_le_one_right hη.le (Real.abs_cos_le_one _)).trans_lt hηg
      rw [hik, left_eq_add, mul_eq_zero] at hi
      exact hi.elim (Complex.ofReal_ne_zero.2 hη.ne') (Complex.exp_ne_zero _)
    let f : C(ℝ, R.space) := ⟨fun t => H ⟨_, hmem t⟩, H.continuous.comp (by fun_prop)⟩
    have hf : ∀ t, (f t).1 = R.foot k + η • !₂[Real.cos t, -Real.sin t] := fun t => by
      have h : κ * (b (ρ k) + κ⁻¹ * η * Complex.exp ((-t : ℝ) * Complex.I)) =
          κ * b (ρ k) + η * Complex.exp ((-t : ℝ) * Complex.I) := by field_simp
      show ψ (κ * (b (ρ k) + κ⁻¹ * η * Complex.exp ((-t : ℝ) * Complex.I))) = _
      rw [h, map_add, hψ (η * _), Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      congr 1
      ext i
      fin_cases i <;> simp
    have h0 : f (2 * π) = f 0 := Subtype.ext (by simp [hf])
    refine ⟨κ⁻¹ * η, H.symm (f 0), (R.tail (f 0)).map (H.symm : C(R.space, ↥(range b)ᶜ)),
      by simp [hκ0, hη.ne'], by simpa [hκ, abs_of_pos hη] using hηε, ?_, fun c hc => ?_⟩
    · show ((H.symm (H ⟨_, hmem 0⟩) : ↥(range b)ᶜ) : ℂ) = _
      simp
    rw [← key f (f 0) rfl h0 c fun t => ?_, R.hol_smallCircle k hη hηg f hf]
    · simp only [ρ.symm_apply_apply, hΘ, Rays.toPi, FreeGroup.lift_apply_of]
    · refine congrArg H (Subtype.ext ((hc t).trans ?_))
      show _ = b (ρ k) + κ⁻¹ * η * Complex.exp ((-(2 * π * (1 - t)) : ℝ) * Complex.I)
      rw [← Complex.exp_periodic.sub_eq (2 * π * t * Complex.I)]
      congr 3
      push_cast
      ring

end GromovWitten
