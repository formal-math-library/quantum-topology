/-
Smoothing operators on products in the norm of order one on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CauchyPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SmoothingTranspose

/-!
# Smoothing operators in the norm of order one

Let `A` and `B` be smoothing operators and `φ` a bounded smooth function.  The path
`B (φ (A u) * b)` is bounded and continuous in the norm of order one on the cylinder, as a function
of the paths `u` and `b`.

## Main definition

* `FurtherProofs.MonopoleKnot.IsLowered e T`: the map `T` of two paths of functions is bounded and
  continuous from the norm of order one to that of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_pathSize_le`: smoothing operators.
* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_pathSize_comp_mul_le`,
  `FurtherProofs.MonopoleKnot.IsSmoothing.isCauchyPath_comp_mul`: the products.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

namespace IsSmoothing

variable {A : (Y → W) → Y → ℝ}

omit [T2Space Y] in
/-- The value of a smoothing operator and its derivatives. -/
theorem exists_firstDeriv (hA : IsSmoothing e A) (i : Option (Option (Fin 3))) :
    ∃ A' : Option (Option (Fin 3)) → (Y → W) → Y → ℝ, (∀ j, IsSmoothing e (A' j)) ∧
      ∀ u : ℝ → Y → W, IsSmoothFunctionFamily u → firstDeriv e i (fun t => A (u t)) =
        fun t y => ∑ j, A' j (firstDeriv e j u t) y := by
  rcases i with _ | _ | i
  · refine ⟨fun j => j.elim A fun _ _ _ => 0, fun j => ?_,
      fun u hu => funext fun t => funext fun y => ?_⟩
    · cases j
      exacts [hA, zero]
    · simp [Fintype.sum_option, firstDeriv]
  · refine ⟨fun j => j.elim (fun _ _ => 0) fun j => j.elim A fun _ _ _ => 0, fun j => ?_,
      fun u hu => funext fun t => funext fun y => (hA.deriv he hu t y).trans ?_⟩
    · rcases j with _ | _ | j
      exacts [zero, hA, zero]
    · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const_zero,
        zero_add, add_zero]
      rfl
  · obtain ⟨A₀, A₁, h₀, h₁, h⟩ := hA.exists_frameDeriv he i
    refine ⟨fun j => j.elim A₀ fun j => j.elim (fun _ _ => 0) A₁, fun j => ?_,
      fun u hu => funext fun t => funext fun y => (h (u t) (hu.contMDiff t) y).trans ?_⟩
    · rcases j with _ | _ | j
      exacts [h₀, zero, h₁ j]
    · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add]
      rfl

/-- Smoothing operators are bounded in square mean on the cylinder. -/
theorem exists_pathSize_zero_le (hA : IsSmoothing e A) : ∃ C : ℝ≥0, ∀ u : ℝ → Y → W,
    IsSmoothFunctionFamily u →
      pathSize e (cylinderMeasure e) Finset.univ 0 (fun t => A (u t)) ≤
        C * pathSize e (cylinderMeasure e) Finset.univ 0 u := by
  obtain ⟨C, hC⟩ := hA.exists_lintegral_sq_le he
  refine ⟨C, fun u hu => ?_⟩
  have h1 := lintegral_cylinderMeasure he (f := fun p => ‖A (u p.1) p.2‖ₑ ^ 2)
    ((hA.isSmoothFunctionFamily he hu).continuous.enorm.measurable.pow_const 2)
  have h2 := lintegral_cylinderMeasure he (f := fun p => ‖u p.1 p.2‖ₑ ^ 2)
    (hu.continuous.enorm.measurable.pow_const 2)
  simp only [pathSize, h1, h2]
  rw [← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun t => hC (u t) (hu.contMDiff t)

/-- **Smoothing operators are bounded in the norm of order one.** -/
theorem exists_pathSize_le (hA : IsSmoothing e A) : ∃ C : ℝ≥0, ∀ u : ℝ → Y → W,
    IsSmoothFunctionFamily u →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => A (u t)) ≤
        C * pathSize e (cylinderMeasure e) Finset.univ 1 u := by
  choose A' hA' h using hA.exists_firstDeriv he
  choose C hC using fun i j => (hA' i j).exists_pathSize_zero_le he
  refine ⟨∑ i, 2 ^ 5 * ∑ j, C i j, fun u hu => ?_⟩
  push_cast
  rw [pathSize_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : ∀ j, IsSmoothFunctionFamily fun t => A' i j (firstDeriv e j u t) := fun j =>
    (hA' i j).isSmoothFunctionFamily he (hu.firstDeriv he j)
  rw [h i u hu]
  refine (pathSize_sum_le he Finset.univ 0 hs).trans ?_
  rw [mul_assoc, Finset.sum_mul, Finset.card_univ, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin]
  gcongr with j
  exact (hC i j _ (hu.firstDeriv he j)).trans (by gcongr; exact pathSize_firstDeriv_le u j)

/-- Smoothing operators preserve Cauchy sequences. -/
theorem isCauchyPath (hA : IsSmoothing e A) {k : ℕ} (hk : k ≤ 1) {u : ℕ → ℝ → Y → W}
    (huc : IsCauchyPath e k u) (hu : ∀ n, IsSmoothFunctionFamily (u n)) :
    IsCauchyPath e k fun n t => A (u n t) := by
  have h : ∀ n m, (fun t y => A (u n t) y - A (u m t) y) =
      fun t => A fun y => u n t y - u m t y := fun n m => funext fun t =>
    (hA.map_sub he ((hu n).contMDiff t) ((hu m).contMDiff t)).symm
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ u : ℝ → Y → W, IsSmoothFunctionFamily u →
      pathSize e (cylinderMeasure e) Finset.univ k (fun t => A (u t)) ≤
        C * pathSize e (cylinderMeasure e) Finset.univ k u := by
    interval_cases k
    exacts [hA.exists_pathSize_zero_le he, hA.exists_pathSize_le he]
  refine huc.of_le (C := C) fun n m => ?_
  rw [h]
  exact hC _ ((hu n).sub (hu m))

/-- Smoothing operators on products, one factor being bounded by the value of a smoothing operator,
on the cylinder. -/
theorem exists_pathSize_mul_le [Nonempty Y] (hA : IsSmoothing e A) {B : (Y → ℝ) → Y → ℝ}
    (hB : IsSmoothing e B) : ∃ C : ℝ≥0, ∀ (M : ℝ≥0) (u : ℝ → Y → W) (f b : ℝ → Y → ℝ),
      IsSmoothFunctionFamily u → IsSmoothFunctionFamily f → IsSmoothFunctionFamily b →
      (∀ t y, |f t y| ≤ M) → pathSize e (cylinderMeasure e) Finset.univ 0
        (fun t => B fun y => f t y * (A (u t) y * b t y)) ≤ C * M ^ 2 *
          (pathSize e (cylinderMeasure e) Finset.univ 0 u *
            pathSize e (cylinderMeasure e) Finset.univ 1 b) := by
  obtain ⟨C, hC⟩ := hA.exists_lintegral_mul_le he hB
  refine ⟨2 * C, fun M u f b hu hf hb hM => ?_⟩
  have hAu := hA.isSmoothFunctionFamily he hu
  have hp : IsSmoothFunctionFamily fun t y => f t y * (A (u t) y * b t y) := hf.smul (hAu.smul hb)
  have h1 := lintegral_cylinderMeasure he
    (f := fun p => ‖B (fun y => f p.1 y * (A (u p.1) y * b p.1 y)) p.2‖ₑ ^ 2)
    ((hB.isSmoothFunctionFamily he hp).continuous.enorm.measurable.pow_const 2)
  have h2 := lintegral_cylinderMeasure he (f := fun p => ‖u p.1 p.2‖ₑ ^ 2)
    (hu.continuous.enorm.measurable.pow_const 2)
  set S := pathSize e (cylinderMeasure e) Finset.univ 1 b
  have hS : S ≠ ⊤ := pathSize_cylinderMeasure_ne_top he 1 hb
  simp only [pathSize, h1, h2]
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ y, ‖B (fun y => f t y * (A (u t) y * b t y)) y‖ₑ ^ 2 ∂frameVolume e ≤
        2 * C * M ^ 2 * S * ∫⁻ y, ‖u t y‖ₑ ^ 2 ∂frameVolume e := fun t ht => by
    have h4 := hC M (u t) (fun y => f t y * A (u t) y) (b t) (hu.contMDiff t)
      ((hf.contMDiff t).mul (hAu.contMDiff t)) (hb.contMDiff t) fun y => by
        rw [enorm_mul]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hM t y)
    simp only [mul_assoc (f t _)] at h4
    calc _ ≤ C * M ^ 2 * ((∫⁻ y, ‖u t y‖ₑ ^ 2 ∂frameVolume e) * (2 * S)) :=
          h4.trans (by gcongr; exact lintegral_slice_le he hb ht)
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Icc h3).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) hS)]
  push_cast
  ring

end IsSmoothing

/-- The map `T` of two paths of functions is bounded and continuous from the norm of order one on
the cylinder to that of order zero. -/
structure IsLowered (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (T : (ℝ → Y → W) → (ℝ → Y → ℝ) → ℝ → Y → ℝ) : Prop where
  isSmoothFunctionFamily : ∀ u b, IsSmoothFunctionFamily u → IsSmoothFunctionFamily b →
    IsSmoothFunctionFamily (T u b)
  exists_le : ∃ C : ℝ≥0, ∀ u b, IsSmoothFunctionFamily u → IsSmoothFunctionFamily b →
    pathSize e (cylinderMeasure e) Finset.univ 0 (T u b) ≤
      C * ((1 + pathSize e (cylinderMeasure e) Finset.univ 1 u) *
        pathSize e (cylinderMeasure e) Finset.univ 1 b)
  isCauchyPath : ∀ u b, (∀ n, IsSmoothFunctionFamily (u n)) → (∀ n, IsSmoothFunctionFamily (b n)) →
    IsCauchyPath e 1 u → IsCauchyPath e 1 b → IsCauchyPath e 0 fun n => T (u n) (b n)

namespace IsLowered

variable {T T' : (ℝ → Y → W) → (ℝ → Y → ℝ) → ℝ → Y → ℝ}

omit [CompactSpace Y] [T2Space Y] he in
theorem congr (hT : IsLowered e T) (h : ∀ u b, IsSmoothFunctionFamily u → IsSmoothFunctionFamily b →
    T' u b = T u b) : IsLowered e T' where
  isSmoothFunctionFamily u b hu hb := h u b hu hb ▸ hT.isSmoothFunctionFamily u b hu hb
  exists_le := by
    obtain ⟨C, hC⟩ := hT.exists_le
    exact ⟨C, fun u b hu hb => h u b hu hb ▸ hC u b hu hb⟩
  isCauchyPath u b hu hb huc hbc := by
    simpa only [h _ _ (hu _) (hb _)] using hT.isCauchyPath u b hu hb huc hbc

omit [CompactSpace Y] [T2Space Y] in
theorem add (hT : IsLowered e T) (hT' : IsLowered e T') :
    IsLowered e fun u b t y => T u b t y + T' u b t y where
  isSmoothFunctionFamily u b hu hb :=
    (hT.isSmoothFunctionFamily u b hu hb).add (hT'.isSmoothFunctionFamily u b hu hb)
  exists_le := by
    obtain ⟨C, hC⟩ := hT.exists_le
    obtain ⟨C', hC'⟩ := hT'.exists_le
    refine ⟨2 * (C + C'), fun u b hu hb => (pathSize_add_le he 0
      (hT.isSmoothFunctionFamily u b hu hb) (hT'.isSmoothFunctionFamily u b hu hb)).trans ?_⟩
    push_cast
    rw [mul_assoc, add_mul]
    gcongr
    exacts [hC u b hu hb, hC' u b hu hb]
  isCauchyPath u b hu hb huc hbc := (hT.isCauchyPath u b hu hb huc hbc).add he
    (hT'.isCauchyPath u b hu hb huc hbc) (fun n => hT.isSmoothFunctionFamily _ _ (hu n) (hb n))
    fun n => hT'.isSmoothFunctionFamily _ _ (hu n) (hb n)

omit [CompactSpace Y] [T2Space Y] in
theorem sum {ι : Type*} (s : Finset ι) {T : ι → (ℝ → Y → W) → (ℝ → Y → ℝ) → ℝ → Y → ℝ}
    (hT : ∀ i, IsLowered e (T i)) : IsLowered e fun u b t y => ∑ i ∈ s, T i u b t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ _ => contMDiff_const, ⟨0, by simp [pathSize]⟩, fun _ _ _ _ _ _ => by
      simp [IsCauchyPath, pathSize]⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hT i).add he ih

end IsLowered

variable {A A' : (Y → W) → Y → ℝ} {B : (Y → ℝ) → Y → ℝ} {φ : ℝ → ℝ}

/-- Bounded functions of smoothing operators are bounded Cauchy sequences. -/
theorem IsSmoothing.isCauchyPath_comp (hA : IsSmoothing e A) (hφ : IsBoundedSmooth φ)
    {u : ℕ → ℝ → Y → W} (hu : ∀ n, IsSmoothFunctionFamily (u n)) (huc : IsCauchyPath e 1 u) :
    IsCauchyPath e 1 fun n t y => φ (A (u n t) y) :=
  (hA.isCauchyPath he le_rfl huc hu).comp he (fun n => hA.isSmoothFunctionFamily he (hu n)) hφ

/-- The derivative falls on the second factor. -/
theorem isLowered_right (hB : IsSmoothing e B) (hA : IsSmoothing e A) (hφ : IsBoundedSmooth φ)
    (j : Option (Option (Fin 3))) :
    IsLowered e fun u b t => B fun y => φ (A (u t) y) * firstDeriv e j b t y := by
  have hφA : ∀ {u : ℝ → Y → W}, IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily fun t y => φ (A (u t) y) := fun hu =>
    hφ.contDiff.contMDiff.comp (hA.isSmoothFunctionFamily he hu)
  have hs : ∀ {u : ℝ → Y → W} {b : ℝ → Y → ℝ}, IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily b → IsSmoothFunctionFamily fun t y =>
        φ (A (u t) y) * firstDeriv e j b t y := fun hu hb => (hφA hu).smul (hb.firstDeriv he j)
  obtain ⟨M, hM⟩ := hφ.exists_abs_le
  refine ⟨fun u b hu hb => hB.isSmoothFunctionFamily he (hs hu hb), ?_, fun u b hu hb huc hbc => ?_⟩
  · obtain ⟨C, hC⟩ := hB.exists_pathSize_zero_le he
    refine ⟨C * M ^ 2, fun u b hu hb => (hC _ (hs hu hb)).trans ?_⟩
    push_cast
    rw [mul_assoc]
    gcongr
    refine (pathSize_zero_mul_le fun t y => hM _).trans ?_
    gcongr
    exact (pathSize_firstDeriv_le b j).trans (le_mul_of_one_le_left' le_self_add)
  · exact hB.isCauchyPath he zero_le_one (IsCauchyPath.mul he
      ((isCauchyPath_one_iff fun n => hφA (hu n)).1 (hA.isCauchyPath_comp he hφ hu huc) none)
      (fun n => hφA (hu n)) (fun n t y => hM _) ((isCauchyPath_one_iff hb).1 hbc j)
      fun n => (hb n).firstDeriv he j) fun n => hs (hu n) (hb n)

/-- The derivative falls on the first factor. -/
theorem isLowered_left [Nonempty Y] (hB : IsSmoothing e B) (hA : IsSmoothing e A)
    (hA' : IsSmoothing e A') (hφ : IsBoundedSmooth φ) (j : Option (Option (Fin 3))) :
    IsLowered e fun u b t => B fun y => φ (A (u t) y) * (A' (firstDeriv e j u t) y * b t y) := by
  have hφA : ∀ {u : ℝ → Y → W}, IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily fun t y => φ (A (u t) y) := fun hu =>
    hφ.contDiff.contMDiff.comp (hA.isSmoothFunctionFamily he hu)
  have hx : ∀ {u : ℝ → Y → W} {b : ℝ → Y → ℝ}, IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily b → IsSmoothFunctionFamily fun t y =>
        A' (firstDeriv e j u t) y * b t y := fun hu hb =>
    (hA'.isSmoothFunctionFamily he (hu.firstDeriv he j)).smul hb
  obtain ⟨M, hM⟩ := hφ.exists_abs_le
  obtain ⟨C, hC⟩ := hA'.exists_pathSize_mul_le he hB
  refine ⟨fun u b hu hb => hB.isSmoothFunctionFamily he ((hφA hu).smul (hx hu hb)),
    ⟨C * M ^ 2, fun u b hu hb => ?_⟩, fun u b hu hb huc hbc => ?_⟩
  · refine (hC M _ _ b (hu.firstDeriv he j) (hφA hu) hb fun t y => hM _).trans ?_
    push_cast
    gcongr
    exact (pathSize_firstDeriv_le u j).trans le_add_self
  have hBx : ∀ {x : ℝ → Y → ℝ}, IsSmoothFunctionFamily x →
      IsSmoothFunctionFamily fun t => B (x t) := fun hx => hB.isSmoothFunctionFamily he hx
  have key := ((isCauchyPath_one_iff fun n => hφA (hu n)).1
    (hA.isCauchyPath_comp he hφ hu huc) none).tendsto_mul
    (T := fun x => pathSize e (cylinderMeasure e) Finset.univ 0 fun t => B (x t))
    (x := fun n t y => A' (firstDeriv e j (u n) t) y * b n t y) (M := M) (fun x y hx hy => ?_)
    (fun x hx => ?_) (fun n => hφA (hu n)) (fun n => hx (hu n) (hb n)) (fun n t y => hM _)
    fun ε hε => ?_
  · refine key.congr fun p => congrArg _ (funext fun t => ?_)
    exact hB.map_sub he (((hφA (hu _)).smul (hx (hu _) (hb _))).contMDiff t)
      (((hφA (hu _)).smul (hx (hu _) (hb _))).contMDiff t)
  · simp only [hB.map_add he (hx.contMDiff _) (hy.contMDiff _)]
    exact pathSize_add_le he 0 (hBx hx) (hBx hy)
  · obtain ⟨C₁, h₁⟩ := hB.exists_pathSize_zero_le he
    obtain ⟨C₂, h₂⟩ := exists_pathSize_zero_mul_le he hx
    refine ⟨C₁ * C₂, fun f hf => (h₁ _ (hf.smul hx)).trans ?_⟩
    push_cast
    rw [mul_assoc]
    gcongr
    exact h₂ f
  · obtain ⟨R, hR⟩ := huc.exists_le he hu
    obtain ⟨R', hR'⟩ := hbc.exists_le he hb
    have h1 := ENNReal.Tendsto.const_mul (Tendsto.add
      (ENNReal.Tendsto.mul_const ((isCauchyPath_one_iff hu).1 huc j)
        (.inr (ENNReal.coe_ne_top (r := R'))))
      (ENNReal.Tendsto.const_mul hbc (.inr (ENNReal.coe_ne_top (r := R)))))
      (.inr (ENNReal.coe_ne_top (r := 2 * (C * (2 * M) ^ 2))))
    simp only [mul_zero, zero_mul, add_zero] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h1 ε hε)
    refine ⟨max N.1 N.2, fun n hn m hm g hg hgM => le_trans ?_
      (hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)⟩
    have hdu : IsSmoothFunctionFamily fun t y =>
        firstDeriv e j (u n) t y - firstDeriv e j (u m) t y :=
      ((hu n).firstDeriv he j).sub ((hu m).firstDeriv he j)
    have hdb : IsSmoothFunctionFamily fun t y => b n t y - b m t y := (hb n).sub (hb m)
    have hum := (hu m).firstDeriv he j
    have hs1 := hg.smul ((hA'.isSmoothFunctionFamily he hdu).smul (hb n))
    have hs2 := hg.smul ((hA'.isSmoothFunctionFamily he hum).smul hdb)
    have h2 : (fun t => B fun y => g t y * (A' (firstDeriv e j (u n) t) y * b n t y -
        A' (firstDeriv e j (u m) t) y * b m t y)) = fun t y =>
        B (fun y => g t y * (A' (fun y => firstDeriv e j (u n) t y - firstDeriv e j (u m) t y) y *
          b n t y)) y +
        B (fun y => g t y * (A' (firstDeriv e j (u m) t) y * (b n t y - b m t y))) y := by
      funext t
      refine Eq.trans (congrArg B (funext fun y => ?_))
        (hB.map_add he (hs1.contMDiff t) (hs2.contMDiff t))
      rw [hA'.map_sub he (((hu n).firstDeriv he j).contMDiff t) (hum.contMDiff t)]
      ring
    rw [h2]
    refine (pathSize_add_le he 0 (hBx hs1) (hBx hs2)).trans ?_
    have hM2 : ∀ t y, |g t y| ≤ (2 * M : ℝ≥0) := fun t y => by simpa using hgM t y
    have h3 := hC (2 * M) _ g (b n) hdu hg (hb n) hM2
    have h4 := hC (2 * M) _ g _ hum hg hdb hM2
    push_cast at h3 h4 ⊢
    rw [mul_assoc 2, mul_add (_ * _)]
    gcongr
    · exact h3.trans (by gcongr; exact hR' n)
    · exact h4.trans (by gcongr; exact (pathSize_firstDeriv_le _ j).trans (hR m))

/-- The derivatives of `B (φ (A u) * b)`. -/
theorem isLowered_firstDeriv [Nonempty Y] (hB : IsSmoothing e B) (hA : IsSmoothing e A)
    (hφ : IsBoundedSmooth φ) (i : Option (Option (Fin 3))) :
    IsLowered e fun u b => firstDeriv e i fun t => B fun y => φ (A (u t) y) * b t y := by
  have hφA : ∀ {φ : ℝ → ℝ} {u : ℝ → Y → W}, IsBoundedSmooth φ → IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily fun t y => φ (A (u t) y) := fun hφ hu =>
    hφ.contDiff.contMDiff.comp (hA.isSmoothFunctionFamily he hu)
  obtain ⟨B', hB', h⟩ := hB.exists_firstDeriv he i
  suffices h1 : ∀ j, IsLowered e fun u b t => B' j
      (firstDeriv e j (fun t y => φ (A (u t) y) * b t y) t) from
    (IsLowered.sum he Finset.univ h1).congr fun u b hu hb => h _ ((hφA hφ hu).smul hb)
  intro j
  cases j with
  | none => exact isLowered_right he (hB' none) hA hφ none
  | some k =>
    obtain ⟨A', hA', h'⟩ := hA.exists_firstDeriv he (some k)
    refine ((isLowered_right he (hB' (some k)) hA hφ (some k)).add he (.sum he Finset.univ fun l =>
      isLowered_left he (hB' (some k)) hA (hA' l) hφ.deriv l)).congr fun u b hu hb => ?_
    funext t
    have hl : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
        deriv φ (A (u t) y) * (A' l (firstDeriv e l u t) y * b t y) := fun l =>
      ((hφA hφ.deriv hu).smul (((hA' l).isSmoothFunctionFamily he
        (hu.firstDeriv he l)).smul hb)).contMDiff t
    have h2 := hB' (some k) |>.map_sum he Finset.univ hl
    have h3 := hB' (some k) |>.map_add he
      (((hφA hφ hu).smul (hb.firstDeriv he (some k))).contMDiff t)
      (contMDiff_finsetSum (t := Finset.univ) fun l _ => hl l)
    rw [h2] at h3
    refine Eq.trans (congrArg _ (funext fun y => ?_)) h3
    have h4 := congrFun (congrFun (h' u hu) t) y
    have h5 := congrFun (congrFun (pathDeriv_smul (e := e) (hφA hφ hu) hb k) t) y
    rw [pathDeriv_comp hφ.contDiff (hA.isSmoothFunctionFamily he hu)] at h5
    refine h5.trans ?_
    simp only [firstDeriv, smul_eq_mul] at h4 ⊢
    rw [h4]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- **The path `B (φ (A u) * b)` is bounded** in the norm of order one. -/
theorem IsSmoothing.exists_pathSize_comp_mul_le [Nonempty Y] (hB : IsSmoothing e B)
    (hA : IsSmoothing e A) (hφ : IsBoundedSmooth φ) : ∃ C : ℝ≥0, ∀ (u : ℝ → Y → W) (b : ℝ → Y → ℝ),
      IsSmoothFunctionFamily u → IsSmoothFunctionFamily b →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => B fun y => φ (A (u t) y) * b t y) ≤
        C * ((1 + pathSize e (cylinderMeasure e) Finset.univ 1 u) *
          pathSize e (cylinderMeasure e) Finset.univ 1 b) := by
  choose C hC using fun i => (isLowered_firstDeriv he hB hA hφ i).exists_le
  refine ⟨∑ i, C i, fun u b hu hb => ?_⟩
  push_cast
  rw [pathSize_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hC i u b hu hb

/-- **The path `B (φ (A u) * b)` is continuous** in the norm of order one. -/
theorem IsSmoothing.isCauchyPath_comp_mul [Nonempty Y] (hB : IsSmoothing e B) (hA : IsSmoothing e A)
    (hφ : IsBoundedSmooth φ) {u : ℕ → ℝ → Y → W} {b : ℕ → ℝ → Y → ℝ}
    (hu : ∀ n, IsSmoothFunctionFamily (u n)) (hb : ∀ n, IsSmoothFunctionFamily (b n))
    (huc : IsCauchyPath e 1 u) (hbc : IsCauchyPath e 1 b) :
    IsCauchyPath e 1 fun n t => B fun y => φ (A (u n t) y) * b n t y :=
  (isCauchyPath_one_iff fun n => (isLowered_firstDeriv he hB hA hφ none).isSmoothFunctionFamily _ _
    (hu n) (hb n)).2 fun i => (isLowered_firstDeriv he hB hA hφ i).isCauchyPath u b hu hb huc hbc

end FurtherProofs.MonopoleKnot
