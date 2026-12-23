/-
The total linking integral in a framed skein triple, and the Hopf skein triple.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.SkeinTripleLinking
import Canon.Lemmas.Skein.HopfCrossingChange

/-!
# The linking number in a skein triple

In `ℝ³` the smoothing of a positive crossing lowers the total linking number by `1`, up to a
multiple of `4`.  The Hopf link with its changed crossing and its oriented smoothing is a skein
triple.

## Main statements

* `Homfly.IsFramedSkeinTriple.exists_int_totalLinkingIntegral_smoothing`
* `Homfly.isFramedSkeinTriple_hopf`
-/


noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set
open Skein Skein.HopfTriple Skein.TorusChart

open GaussLinking in
/-- Smoothing a positive crossing subtracts `4π` from the total linking integral, up to a
multiple of `16π`. -/
theorem IsFramedSkeinTriple.exists_int_totalLinkingIntegral_smoothing {n m : ℕ}
    {bp bm : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {bz : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramedSkeinTriple (Manifold.Orientation.euclidean 3) bp bm bz) :
    ∃ w : ℤ, totalLinkingIntegral bz =
      totalLinkingIntegral bp - 4 * Real.pi + 16 * Real.pi * w := by
  obtain ⟨φ, hφ, hp, -, hz, ⟨i, t₁, c₁, e₁, hc₁, he₁, hw₁⟩, ⟨j, t₂, c₂, e₂, hc₂, he₂, hw₂⟩,
    hP, -, h0, hout, -, -⟩ := h
  have hε : ∀ p, 0 < (1 : ℝ) * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0))
      (fderiv ℝ (cubeMap φ) p (0, 1, 0)) (fderiv ℝ (cubeMap φ) p (0, 0, 1)) := fun p => by
    rw [one_mul]
    exact hφ.det3_pos p
  have hover := fun x hx s hs => (hw₁ x hx s hs).1
  have hunder := fun x hx s hs => (hw₂ x hx s hs).1
  rcases eq_or_ne i j with rfl | hne
  · have hcc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
    have hσ' : e₁ * e₂ = -1 :=
      mul_eq_neg_one_of_crossing_of_eq hp hφ.1 hφ.2.2 hcc he₁ he₂ hover hunder hP hz h0 hout.symm
    have hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := Or.inr hσ'
    obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
      exists_bandFamily_crossing_of_eq hp hcc he₁ he₂ hover hunder
    obtain ⟨l, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_eq hb' hφ.1 hφ.2.2 hc₁' hc₂' hσ
      hover' hunder' (by rw [hset]; exact hP)
    have ha : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1,
        (![fun t => underStrip (3, e₁ * e₂ * t), fun t => overStrip (3, t)] :
          Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) k t ∈
          (crossingTangle ∩ standardBall) ∩ (zeroSmoothing ∩ standardBall) := by
      intro k t ht
      fin_cases k
      · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).1,
          (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2.1⟩
      · exact ⟨(overStrip_end_mem ht (Or.inl rfl)).1, (overStrip_end_mem ht (Or.inl rfl)).2.1⟩
    have hc : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1,
        (![fun t => overStrip (-3, t), fun t => underStrip (-3, e₁ * e₂ * t)] :
          Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) k t ∈
          (crossingTangle ∩ standardBall) ∩ (zeroSmoothing ∩ standardBall) := by
      intro k t ht
      fin_cases k
      · exact ⟨(overStrip_end_mem ht (Or.inr rfl)).1, (overStrip_end_mem ht (Or.inr rfl)).2.1⟩
      · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).1,
          (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2.1⟩
    have hU := hS.eq_union (X := bandSet b') (by rw [hset]; exact hP) hSout
      (fun k t ht => (ha k t ht).1) (fun k t ht => (hc k t ht).1)
    have hU₀ := hS.eq_union (X := bandSet bz) h0 (by rw [hout, ← hset]; exact hSout)
      (fun k t ht => (ha k t ht).2) (fun k t ht => (hc k t ht).2)
    obtain ⟨-, -, z, hz'⟩ := hS.exists_int_totalLinkingIntegral_zeroSmoothing_of_join hε
      (fun t _ => rfl)
      (fun t _ => by
        show underStrip (-3, e₁ * e₂ * t) = underStrip (-3, -t)
        rw [hσ', neg_one_mul])
      (fun t _ => by
        show underStrip (3, e₁ * e₂ * t) = underStrip (3, -t)
        rw [hσ', neg_one_mul])
      (fun t _ => rfl) hb' hz hU hU₀
    obtain ⟨w, hw⟩ := hp.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset
    refine ⟨z + w, ?_⟩
    rw [hz', hw, Real.sign_one]
    push_cast
    ring
  · obtain ⟨-, w, hw⟩ := exists_int_totalLinkingIntegral_zeroSmoothing_of_ne hp hφ.1.contDiff
      hφ.2.2 hε hne hc₁.ne' hc₂.ne' he₁ he₂ hover hunder hP hz h0 hout.symm
    exact ⟨w, by rw [hw, Real.sign_one, mul_one]⟩

/-- The point `torusChart q` lies in the image of the cube when the first two coordinates of `q`
are within `3` of multiples of `10` and the third one is at most `1`. -/
theorem torusChart_mem_image_cube {q : EuclideanSpace ℝ (Fin 3)} {k l : ℤ}
    (h0 : |q 0 - 10 * k| ≤ 3) (h1 : |q 1 - 10 * l| ≤ 3) (h2 : |q 2| ≤ 1) :
    torusChart q ∈ torusChart '' standardBall := by
  refine ⟨!₂[q 0 - 10 * k, q 1 - 10 * l, q 2], fun i => ?_,
    (torusChart_eq_of_lattice (m := k) (n := l) (by simp) (by simp) (by simp)).symm⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2.trans (by norm_num)

/-- The hill vanishes at `u` when `10 u` is at distance at least `1` from all multiples of `10`. -/
theorem hillP_eq_zero_of_mem {u : ℝ} {k : ℤ} (h1 : 1 ≤ 10 * (u - k)) (h2 : 10 * (u - k) ≤ 9) :
    hillP u = 0 := by
  rcases hillP_eq_zero_or u with h | h
  · exact h
  · exfalso
    rw [abs_lt] at h
    rcases le_or_gt (round u) k with hk | hk
    · have : (round u : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · have : (k : ℝ) + 1 ≤ round u := by exact_mod_cast hk
      linarith

/-- Near a point outside the cube, a core of the Hopf link runs along the zigzag. -/
theorem runsAlong_plusBands_zeroBands :
    RunsAlong (torusChart '' standardBall) plusBands zeroBands := by
  intro i s hs
  have hx : 3 < 10 * (s - ⌊s⌋) ∧ 10 * (s - ⌊s⌋) < 7 := by
    have h1 := Int.floor_le s
    have h2 := Int.lt_floor_add_one s
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    have hh : |hillP s| ≤ 1 := by
      rw [abs_of_nonneg (hillP_nonneg s)]
      exact Real.smoothTransition.le_one _
    rcases hc with hc | hc
    · refine hs ?_
      fin_cases i
      · exact torusChart_mem_image_cube (q := overCore (s, 0)) (k := ⌊s⌋) (l := 0)
          (by simp only [overCore_apply_zero]; rw [abs_le]; constructor <;> linarith)
          (by simp) (by simpa using hh)
      · exact torusChart_mem_image_cube (q := underCore (s, 0)) (k := 0) (l := ⌊s⌋)
          (by simp)
          (by simp only [underCore_apply_one]; rw [abs_le]; constructor <;> linarith)
          (by simpa using hh)
    · refine hs ?_
      fin_cases i
      · exact torusChart_mem_image_cube (q := overCore (s, 0)) (k := ⌊s⌋ + 1) (l := 0)
          (by simp only [overCore_apply_zero]; push_cast; rw [abs_le]; constructor <;> linarith)
          (by simp) (by simpa using hh)
      · exact torusChart_mem_image_cube (q := underCore (s, 0)) (k := 0) (l := ⌊s⌋ + 1)
          (by simp)
          (by simp only [underCore_apply_one]; push_cast; rw [abs_le]; constructor <;> linarith)
          (by simpa using hh)
  have hzig : ∀ U : ℝ, 3 / 2 ≤ |U| → |U| ≤ 17 / 2 → zig U = |U| := fun U h1 h2 => by
    rw [zig_of_abs_le h2, Real.sqrt_mul_self_add_smoothTransition_of_le_abs h1]
  fin_cases i
  · refine ⟨0, 1 / 10, fun u => (10 * (u - ⌊s⌋) - 15) / 20, by norm_num,
      fun a _ b _ hab => by dsimp only; linarith, fun u hu => ?_⟩
    have hu1 := hu.1
    have hu2 := hu.2
    have hz : zig (10 * (u - ⌊s⌋) - 10) = -(10 * (u - ⌊s⌋) - 10) := by
      rw [hzig _ (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
    have hh : hillP u = 0 := hillP_eq_zero_of_mem (k := ⌊s⌋) (by linarith) (by linarith)
    have e : 20 * ((10 * (u - ⌊s⌋) - 15) / 20) + 5 = 10 * (u - ⌊s⌋) - 10 := by ring
    show torusChart (zeroCore (_, 0)) = torusChart (overCore (u, 0))
    refine (torusChart_eq_of_lattice (m := ⌊s⌋ + 1) (n := 0) ?_ ?_ ?_).symm
    · simp only [overCore_apply_zero, zeroCore_apply_zero, e, hz]
      push_cast
      ring
    · simp only [overCore_apply_one, zeroCore_apply_one, e, hz]
      push_cast
      ring
    · simp [hh]
  · refine ⟨0, 1 / 10, fun u => (10 * (u - ⌊s⌋) - 5) / 20, by norm_num,
      fun a _ b _ hab => by dsimp only; linarith, fun u hu => ?_⟩
    have hu1 := hu.1
    have hu2 := hu.2
    have hz : zig (10 * (u - ⌊s⌋)) = 10 * (u - ⌊s⌋) := by
      rw [hzig _ (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
    have hh : hillP u = 0 := hillP_eq_zero_of_mem (k := ⌊s⌋) (by linarith) (by linarith)
    have e : 20 * ((10 * (u - ⌊s⌋) - 5) / 20) + 5 = 10 * (u - ⌊s⌋) := by ring
    show torusChart (zeroCore (_, 0)) = torusChart (underCore (u, 0))
    refine (torusChart_eq_of_lattice (m := 0) (n := ⌊s⌋) ?_ ?_ ?_).symm
    · simp only [underCore_apply_zero, zeroCore_apply_zero, e, hz]
      push_cast
      ring
    · simp only [underCore_apply_one, zeroCore_apply_one, e, hz]
      push_cast
      ring
    · simp [hh]

/-- Near a point outside the cube, the zigzag runs along a core of the Hopf link. -/
theorem runsAlong_zeroBands_plusBands :
    RunsAlong (torusChart '' standardBall) zeroBands plusBands := by
  intro i s hs
  set k : ℤ := ⌊(20 * s + 12) / 20⌋ with hk
  set W : ℝ := 20 * s + 5 - 20 * k with hW
  have hW1 : -7 ≤ W := by
    have := Int.floor_le ((20 * s + 12) / 20)
    rw [hW, hk]; linarith
  have hW2 : W < 13 := by
    have := Int.lt_floor_add_one ((20 * s + 12) / 20)
    rw [hW, hk]; linarith
  have hZ : zig (20 * s + 5) = zig W := by
    have := zig_add_int W k
    rw [← this, hW, sub_add_cancel]
  have hball : ∀ V : ℝ, |V| ≤ 3 → -3 ≤ (V - zig V) / 2 ∧ (V + zig V) / 2 ≤ 3 ∧
      (V - zig V) / 2 ≤ 1 ∧ -1 ≤ (V + zig V) / 2 := fun V hV => by
    have h1 := one_le_zig V
    have habs := abs_le.1 hV
    rw [zig_of_abs_le (hV.trans (by norm_num))] at h1 ⊢
    have h2 := Real.sqrt_mul_self_add_smoothTransition_le V
    rcases le_or_gt (3 / 2) |V| with h | h
    · rw [Real.sqrt_mul_self_add_smoothTransition_of_le_abs h]
      rcases abs_cases V with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have h' := abs_lt.1 h
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rcases abs_cases V with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h2 <;> linarith
  have hcases : W < -3 ∨ (3 < W ∧ W < 7) := by
    by_contra hc
    rw [not_or, not_lt, not_and_or, not_lt, not_lt] at hc
    refine hs ?_
    show torusChart (zeroCore (s, 0)) ∈ _
    rcases hc.2 with h | h
    · obtain ⟨g1, g2, g3, g4⟩ := hball W (abs_le.2 ⟨hc.1, h⟩)
      exact torusChart_mem_image_cube (k := k) (l := k)
        (by simp only [zeroCore_apply_zero, hZ]; rw [abs_le]; constructor <;> linarith)
        (by simp only [zeroCore_apply_one, hZ]; rw [abs_le]; constructor <;> linarith)
        (by simp)
    · obtain ⟨g1, g2, g3, g4⟩ := hball (W - 10) (abs_le.2 ⟨by linarith, by linarith⟩)
      have he : zig W = 10 - zig (W - 10) := by
        rw [← zig_add_ten, sub_add_cancel]
      exact torusChart_mem_image_cube (k := k) (l := k + 1)
        (by simp only [zeroCore_apply_zero, hZ, he]; rw [abs_le]; constructor <;> linarith)
        (by simp only [zeroCore_apply_one, hZ, he]; push_cast; rw [abs_le]
            constructor <;> linarith)
        (by simp)
  have hzig : ∀ u : ℝ, 3 / 2 ≤ |20 * u + 5 - 20 * k| → |20 * u + 5 - 20 * k| ≤ 17 / 2 →
      zig (20 * u + 5) = |20 * u + 5 - 20 * k| := fun u h1 h2 => by
    have := zig_add_int (20 * u + 5 - 20 * k) k
    rw [sub_add_cancel] at this
    rw [this, zig_of_abs_le h2, Real.sqrt_mul_self_add_smoothTransition_of_le_abs h1]
  rcases hcases with h | h
  · refine ⟨0, 1 / 20, fun u => (20 * u + 5 - 20 * k) / 10, by norm_num,
      fun a _ b _ hab => by dsimp only; linarith, fun u hu => ?_⟩
    have hu1 := hu.1
    have hu2 := hu.2
    have hz := hzig u (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [abs_of_nonpos (by linarith)] at hz
    have hh : hillP ((20 * u + 5 - 20 * k) / 10) = 0 :=
      hillP_eq_zero_of_mem (k := -1) (by push_cast; linarith) (by push_cast; linarith)
    show torusChart (overCore ((20 * u + 5 - 20 * k) / 10, 0)) = torusChart (zeroCore (u, 0))
    refine (torusChart_eq_of_lattice (m := k) (n := k) ?_ ?_ ?_).symm
    · simp only [overCore_apply_zero, zeroCore_apply_zero, hz]; ring
    · simp only [overCore_apply_one, zeroCore_apply_one, hz]; ring
    · simp [hh]
  · refine ⟨1, 1 / 20, fun u => (20 * u + 5 - 20 * k) / 10, by norm_num,
      fun a _ b _ hab => by dsimp only; linarith, fun u hu => ?_⟩
    have hu1 := hu.1
    have hu2 := hu.2
    have hz := hzig u (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith)] at hz
    have hh : hillP ((20 * u + 5 - 20 * k) / 10) = 0 :=
      hillP_eq_zero_of_mem (k := 0) (by push_cast; linarith) (by push_cast; linarith)
    show torusChart (underCore ((20 * u + 5 - 20 * k) / 10, 0)) = torusChart (zeroCore (u, 0))
    refine (torusChart_eq_of_lattice (m := k) (n := k) ?_ ?_ ?_).symm
    · simp only [underCore_apply_zero, zeroCore_apply_zero, hz]; ring
    · simp only [underCore_apply_one, zeroCore_apply_one, hz]; ring
    · simp [hh]

/-- The Hopf link, the Hopf link with its crossing changed and the oriented smoothing form a
skein triple of `ℝ³`. -/
theorem isFramedSkeinTriple_hopf :
    IsFramedSkeinTriple (Manifold.Orientation.euclidean 3) plusBands
      ![minusBands 1, minusBands 0] zeroBands := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨torusChart, ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    isBandFamily_plusBands, isBandFamily_minusBands_swap, isBandFamily_zeroBands,
    ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ⟨?_, ?_⟩⟩,
    ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ⟨?_, ?_⟩⟩,
    bandSet_plusBands_inter, fun i s t ht h => minusBands_swap_eq_plusBands i s t ht h,
    bandSet_zeroBands_inter, bandSet_plusBands_diff_eq_zeroBands.symm,
    runsAlong_plusBands_zeroBands, runsAlong_zeroBands_plusBands⟩
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    rfl
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring]
    exact minusBands_one_apply (hI t ht) s
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    rfl
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring]
    exact minusBands_zero_apply (hI t ht) s

end Homfly
