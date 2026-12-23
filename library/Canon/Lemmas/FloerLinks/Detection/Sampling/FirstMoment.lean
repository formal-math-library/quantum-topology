/-
Lemmas only: most small tilts of a function sample without bad vertices.
-/
import Canon.Lemmas.FloerLinks.Detection.Sampling.BadVertex
import Canon.Lemmas.FloerLinks.Detection.Sampling.Slab

/-!
# The first moment of bad vertices

A tilt `l = (t, q)` adds the affine function `t + q · x`.  For a function of class `C²` near a
compact set `K`, the tilts with slopes at most `ε` after which sampling at mesh `h` vanishes at a
centre or has a vertex in `K` that is not unate have volume `O(h ε)`
(`FloerLinks.Sampling.exists_volume_badTilts_le`): each of the `O(h⁻³)` centres asks for a value
`O(h²)` and two independent derivatives `O(h)`.  Thus for any size a small mesh has a good tilt of
that size, outside any further set of at most half the volume
(`FloerLinks.Sampling.exists_goodTilt`).
-/

open MeasureTheory Grid.Cubical Set Metric

namespace FloerLinks.Sampling

/-- The coordinates of a point of space as a vector. -/
def coords (x : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![x.1, x.2.1, x.2.2]

/-- The affine function of a tilt. -/
def tilt (l : ℝ × (Fin 3 → ℝ)) (x : ℝ × ℝ × ℝ) : ℝ := l.1 + ∑ m, l.2 m * coords x m

/-- The linear part of a tilt. -/
noncomputable def tiltDeriv (q : Fin 3 → ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  q 0 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    q 1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    q 2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The linear part is the product with the slopes. -/
theorem tiltDeriv_apply (q : Fin 3 → ℝ) (x : ℝ × ℝ × ℝ) :
    tiltDeriv q x = ∑ m, q m * coords x m := by
  simp [tiltDeriv, coords, Fin.sum_univ_three]

/-- A tilt is affine. -/
theorem tilt_sub (l : ℝ × (Fin 3 → ℝ)) (x y : ℝ × ℝ × ℝ) :
    tilt l y - tilt l x = tiltDeriv l.2 (y - x) := by
  simp [tilt, tiltDeriv_apply, coords, Fin.sum_univ_three]
  ring

/-- The number of the axis normal to a plane. -/
def axisIndex : Plane → Fin 3
  | .xy => 2
  | .xz => 1
  | .yz => 0

/-- Pairing with the normal picks the coordinate of the axis. -/
theorem sum_mul_coords_normal (q : Fin 3 → ℝ) (p : Plane) :
    ∑ m, q m * coords (vertexVector p.normal) m = q (axisIndex p) := by
  cases p <;> simp [coords, vertexVector, Plane.normal, axisIndex, Fin.sum_univ_three]

/-- An offset has a unit component off its axis. -/
theorem IsOffset.exists_index {p : Plane} {o : Vertex} (h : IsOffset p o) :
    ∃ j, j ≠ axisIndex p ∧ |coords (vertexVector o) j| = 1 := by
  obtain ⟨⟨hx, hy, hz⟩, hne, hdot⟩ := h
  obtain ⟨a, b, e⟩ := o
  simp only [mem_Icc] at hx hy hz
  have unit : ∀ n : ℤ, n ≠ 0 → -1 ≤ n ∧ n ≤ 1 → |(n : ℝ)| = 1 := fun n hn h => by
    rcases (show n = 1 ∨ n = -1 by omega) with rfl | rfl <;> simp
  cases p <;> simp [Plane.normal] at hdot <;> subst hdot <;> simp at hne
  · by_cases ha : a = 0
    · exact ⟨1, by decide, unit b (hne ha) hy⟩
    · exact ⟨0, by decide, unit a ha hx⟩
  · by_cases ha : a = 0
    · exact ⟨2, by decide, unit e (hne ha) hz⟩
    · exact ⟨0, by decide, unit a ha hx⟩
  · by_cases hb : b = 0
    · exact ⟨2, by decide, unit e (hne hb) hz⟩
    · exact ⟨1, by decide, unit b hb hy⟩

/-- The volume of one event: a value within `δ₀` and two independent derivatives within `δ`. -/
theorem volume_event_le {i j : Fin 3} (hij : j ≠ i) {w : Fin 3 → ℝ}
    (hwj : |w j| = 1) (a b c : ℝ) (y : Fin 3 → ℝ) {δ₀ δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    volume {l : ℝ × (Fin 3 → ℝ) | |c + l.1 + ∑ m, l.2 m * y m| ≤ δ₀ ∧ |a + l.2 i| ≤ δ ∧
      |b + ∑ m, l.2 m * w m| ≤ δ ∧ ∀ m, |l.2 m| ≤ ε} ≤
      ENNReal.ofReal (2 * δ₀) * ENNReal.ofReal (8 * δ ^ 2 * ε) := by
  set S : Set (Fin 3 → ℝ) := {q | |a + q i| ≤ δ ∧ |b + ∑ m, q m * w m| ≤ δ ∧ ∀ m, |q m| ≤ ε}
  have hS : MeasurableSet S := by
    have h₁ : IsClosed {q : Fin 3 → ℝ | |a + q i| ≤ δ} := isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {q : Fin 3 → ℝ | |b + ∑ m, q m * w m| ≤ δ} :=
      isClosed_le (by fun_prop) continuous_const
    have h₃ : IsClosed (⋂ m, {q : Fin 3 → ℝ | |q m| ≤ ε}) :=
      isClosed_iInter fun m => isClosed_le (by fun_prop) continuous_const
    have e : S = {q | |a + q i| ≤ δ} ∩ ({q | |b + ∑ m, q m * w m| ≤ δ} ∩
        ⋂ m, {q : Fin 3 → ℝ | |q m| ≤ ε}) := by
      ext q
      simp [S]
    exact e ▸ (h₁.inter (h₂.inter h₃)).measurableSet
  calc volume {l : ℝ × (Fin 3 → ℝ) | |c + l.1 + ∑ m, l.2 m * y m| ≤ δ₀ ∧ |a + l.2 i| ≤ δ ∧
        |b + ∑ m, l.2 m * w m| ≤ δ ∧ ∀ m, |l.2 m| ≤ ε}
      ≤ ENNReal.ofReal (2 * δ₀) * volume S := by
        rw [Measure.volume_eq_prod]
        refine measure_slab_le hS (c := fun q => -(c + ∑ m, q m * y m)) (by fun_prop) δ₀ ?_
        rintro l ⟨h₁, h₂⟩
        refine ⟨h₂, ?_⟩
        rwa [sub_neg_eq_add, show l.1 + (c + ∑ m, l.2 m * y m) = c + l.1 + ∑ m, l.2 m * y m by ring]
    _ ≤ ENNReal.ofReal (2 * δ₀) * ENNReal.ofReal (8 * δ ^ 2 * ε) := by
        gcongr
        obtain ⟨m₀, hm₀⟩ := Fin.exists_succAbove_eq hij.symm
        let lo : Fin 2 → ℝ := fun m => if m = m₀ then -a - δ else -ε
        let hi : Fin 2 → ℝ := fun m => if m = m₀ then -a + δ else ε
        refine (volume_coord_slab_le j (S := Icc lo hi) measurableSet_Icc
          (c := fun z => -w j * (b + ∑ m, z m * w (j.succAbove m))) (by fun_prop) δ ?_).trans ?_
        · rintro q ⟨h₁, h₂, h₃⟩
          refine ⟨⟨fun m => ?_, fun m => ?_⟩, ?_⟩
          · simp only [lo]
            split_ifs with hm
            · subst hm; rw [hm₀]; linarith [(abs_le.1 h₁).1]
            · exact (abs_le.1 (h₃ _)).1
          · simp only [hi]
            split_ifs with hm
            · subst hm; rw [hm₀]; linarith [(abs_le.1 h₁).2]
            · exact (abs_le.1 (h₃ _)).2
          · rw [Fin.sum_univ_succAbove _ j] at h₂
            have hw2 : w j * w j = 1 := by
              nlinarith [sq_abs (w j), hwj]
            rw [show q j - -w j * (b + ∑ m, q (j.succAbove m) * w (j.succAbove m)) =
                w j * (b + (q j * w j + ∑ m, q (j.succAbove m) * w (j.succAbove m))) by
              linear_combination -q j * hw2, abs_mul, hwj, one_mul]
            exact h₂
        · have e : ∏ m, (hi m - lo m) = 4 * δ * ε := by
            rw [Fin.prod_univ_two]
            fin_cases m₀ <;> simp [lo, hi] <;> ring
          have hn : ∀ m ∈ Finset.univ, 0 ≤ hi m - lo m := fun m _ => by
            simp only [lo, hi]
            split_ifs <;> linarith
          rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg hn, e,
            ← ENNReal.ofReal_mul (by linarith)]
          exact le_of_eq (by ring_nf)

/-- The tilts that spoil sampling at mesh `h` on `K`. -/
def badTilts (f : ℝ × ℝ × ℝ → ℝ) (K : Set (ℝ × ℝ × ℝ)) (h : ℝ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {l | (∃ v, h • vertexVector v ∈ K ∧ ¬ IsUnateAt (sampled (fun x => f x + tilt l x) h) v) ∨
    ∃ c, point h c ∈ K ∧ f (point h c) + tilt l (point h c) = 0}

/-- The centres of mesh `h ≤ 1` in a ball are a box of cubes with `O(h⁻³)` members. -/
theorem exists_cubes_of_norm_le {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R) :
    ∃ S : Finset Vertex, (∀ c, ‖point h c‖ ≤ R → c ∈ S) ∧
      (S.card : ℝ) ≤ ((2 * R + 5) / h) ^ 3 := by
  set n : ℕ := ⌈R / h⌉₊ + 1
  refine ⟨box ⟨-n, -n, -n⟩ ⟨n, n, n⟩, fun c hc => ?_, ?_⟩
  · rw [point, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_comm, ← le_div_iff₀ hh] at hc
    have hn : R / h ≤ (n : ℝ) - 1 := by
      simp only [n, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact Nat.le_ceil _
    simp only [centre, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hc
    have key : ∀ z : ℤ, -(R / h) ≤ z + 1 / 2 → z + 1 / 2 ≤ R / h → -(n : ℤ) ≤ z ∧ z ≤ n :=
      fun z h₁ h₂ => ⟨Int.cast_le (R := ℝ).1 (by push_cast; linarith),
        Int.cast_le (R := ℝ).1 (by push_cast; linarith)⟩
    rw [mem_box]
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, e, e'⟩ := hc
    exact ⟨(key _ a a').1, (key _ a a').2, (key _ b b').1, (key _ b b').2, (key _ e e').1,
      (key _ e e').2⟩
  · have hn : (2 * (n : ℝ) + 1) ≤ (2 * R + 5) / h := by
      have := Nat.ceil_lt_add_one (div_nonneg hR hh.le)
      rw [le_div_iff₀ hh]
      simp only [n, Nat.cast_add, Nat.cast_one]
      have e : R / h * h = R := div_mul_cancel₀ _ hh.ne'
      nlinarith
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hn 3)
    have : (box ⟨-n, -n, -n⟩ ⟨n, n, n⟩).card ≤ (2 * n + 1) ^ 3 := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      simp only [Finset.card_product, Int.card_Icc]
      rw [show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]
      ring
    exact_mod_cast this

/-- **The first moment.**  The tilts of slope at most `ε` spoiling sampling at mesh `h` have
volume `O(h ε)`. -/
theorem exists_volume_badTilts_le {f : ℝ × ℝ × ℝ → ℝ} {U K : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C h₀, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h ∈ Ioo 0 h₀, ∀ ε, 0 ≤ ε →
      volume (badTilts f K h ∩ {l | ∀ m, |l.2 m| ≤ ε}) ≤ ENNReal.ofReal (C * h * ε) := by
  classical
  obtain ⟨r, M, hr, hM, hT⟩ := exists_taylorBound hU hf hK hKU
  obtain ⟨R, hR, hKR⟩ : ∃ R, 0 ≤ R ∧ cthickening r K ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.cthickening (δ := r) |>.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  refine ⟨(2 * R + 5) ^ 3 * 81 * (8192 * M ^ 3), min r 1, lt_min hr one_pos, by positivity,
    fun h hh ε hε => ?_⟩
  obtain ⟨hh₀, hhr, hh₁⟩ : 0 < h ∧ h ≤ r ∧ h ≤ 1 :=
    ⟨hh.1, (hh.2.trans_le (min_le_left _ _)).le, (hh.2.trans_le (min_le_right _ _)).le⟩
  obtain ⟨S, hS, hcard⟩ := exists_cubes_of_norm_le hh₀ hh₁ hR
  let O : Finset Vertex := box ⟨-1, -1, -1⟩ ⟨1, 1, 1⟩
  let I := S ×ˢ (({.xy, .xz, .yz} : Finset Plane) ×ˢ O)
  let event : Vertex × Plane × Vertex → Set (ℝ × (Fin 3 → ℝ)) := fun k =>
    if IsOffset k.2.1 k.2.2 then
      {l | |f (point h k.1) + l.1 + ∑ m, l.2 m * coords (point h k.1) m| ≤ 8 * M * h ^ 2 ∧
        |fderiv ℝ f (point h k.1) (vertexVector k.2.1.normal) + l.2 (axisIndex k.2.1)| ≤ 8 * M * h ∧
        |fderiv ℝ f (point h k.1) (vertexVector k.2.2) +
          ∑ m, l.2 m * coords (vertexVector k.2.2) m| ≤ 8 * M * h ∧ ∀ m, |l.2 m| ≤ ε}
    else ∅
  let zero : Vertex → Set (ℝ × (Fin 3 → ℝ)) := fun c =>
    {l | f (point h c) + tilt l (point h c) = 0}
  have hcover : badTilts f K h ∩ {l | ∀ m, |l.2 m| ≤ ε} ⊆
      (⋃ k ∈ I, event k) ∪ ⋃ c ∈ S, zero c := by
    rintro l ⟨⟨v, hvK, hv⟩ | ⟨c, hcK, hc⟩, hl⟩
    · have near : ∀ c, HasCorner c v → point h c ∈ cthickening r K := fun c hc =>
        mem_cthickening_of_dist_le _ _ _ _ hvK
          (by rw [dist_eq_norm]; exact (norm_point_sub_vertex_le hh₀.le hc).trans hhr)
      obtain ⟨c, p, o, hc, ho, h₁, h₂, h₃⟩ := exists_small_jet_of_not_isUnateAt hh₀ hM
        (L := fun x => fderiv ℝ f x + tiltDeriv l.2) (fun c hc y hy => by
          have e : f y + tilt l y - (f (point h c) + tilt l (point h c)) -
              (fderiv ℝ f (point h c) + tiltDeriv l.2) (y - point h c) =
              f y - f (point h c) - fderiv ℝ f (point h c) (y - point h c) := by
            rw [add_apply, ← tilt_sub]
            ring
          rw [e]
          exact hT _ (near c hc) y (hy.trans hhr)) hv
      refine Or.inl (mem_biUnion (x := (c, p, o)) ?_ ?_)
      · simp only [I, Finset.coe_product, mem_prod, Finset.mem_coe]
        refine ⟨hS c (mem_closedBall_zero_iff.1 (hKR (near c hc))), by cases p <;> simp, ?_⟩
        obtain ⟨⟨hx, hy, hz⟩, -⟩ := ho
        exact (mem_box _ _).2 ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
      · simp only [event, if_pos ho, mem_ofPred_eq]
        rw [add_apply, tiltDeriv_apply] at h₂ h₃
        rw [sum_mul_coords_normal] at h₂
        exact ⟨by simpa [tilt, add_assoc] using h₁, h₂, h₃, hl⟩
    · exact Or.inr (mem_biUnion
        (hS c (mem_closedBall_zero_iff.1 (hKR (self_subset_cthickening _ hcK)))) hc)
  have hzero : volume (⋃ c ∈ S, zero c) = 0 := by
    refine (measure_biUnion_null_iff S.countable_toSet).2 fun c _ => le_antisymm ?_ zero_le
    rw [Measure.volume_eq_prod]
    refine (measure_slab_le MeasurableSet.univ
      (c := fun q : Fin 3 → ℝ => -(f (point h c) + ∑ m, q m * coords (point h c) m))
      (by fun_prop) 0 fun l hl => ⟨mem_univ _, ?_⟩).trans (by simp)
    simp only [zero, mem_ofPred_eq, tilt] at hl
    rw [abs_nonpos_iff]
    linarith
  have hone : ∀ k, volume (event k) ≤ ENNReal.ofReal (8192 * M ^ 3 * h ^ 4 * ε) := fun k => by
    simp only [event]
    split_ifs with ho
    · obtain ⟨j, hj, hwj⟩ := ho.exists_index
      refine (volume_event_le hj hwj _ _ _ _ (by positivity) hε).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    · simp
  calc volume (badTilts f K h ∩ {l | ∀ m, |l.2 m| ≤ ε})
      ≤ volume (⋃ k ∈ I, event k) + volume (⋃ c ∈ S, zero c) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ = volume (⋃ k ∈ I, event k) := by rw [hzero, add_zero]
    _ ≤ ∑ k ∈ I, volume (event k) := measure_biUnion_finset_le _ _
    _ ≤ I.card • ENNReal.ofReal (8192 * M ^ 3 * h ^ 4 * ε) :=
        Finset.sum_le_card_nsmul _ _ _ fun k _ => hone k
    _ ≤ ENNReal.ofReal ((2 * R + 5) ^ 3 * 81 * (8192 * M ^ 3) * h * ε) := by
        rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        apply ENNReal.ofReal_le_ofReal
        have hI : (I.card : ℝ) = 81 * S.card := by
          have h3 : ({.xy, .xz, .yz} : Finset Plane).card = 3 := rfl
          have h27 : O.card = 27 := by decide +kernel
          simp only [I, Finset.card_product, h3, h27]
          push_cast
          ring
        rw [hI]
        calc 81 * (S.card : ℝ) * (8192 * M ^ 3 * h ^ 4 * ε)
            ≤ 81 * ((2 * R + 5) / h) ^ 3 * (8192 * M ^ 3 * h ^ 4 * ε) := by gcongr
          _ = (2 * R + 5) ^ 3 * 81 * (8192 * M ^ 3) * h * ε := by
              field_simp

/-- **Good tilts.**  For each size `ε`, a small enough mesh has a tilt of that size that spoils
nothing and lies outside a given set of at most half the volume of such tilts. -/
theorem exists_goodTilt {f : ℝ × ℝ × ℝ → ℝ} {U K : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ E : Set (ℝ × (Fin 3 → ℝ)),
      volume E ≤ ENNReal.ofReal (8 * ε ^ 4) → ∃ l, l ∉ E ∧ l ∉ badTilts f K h ∧
        |l.1| ≤ ε ∧ ∀ m, |l.2 m| ≤ ε := by
  obtain ⟨C, h₁, hh₁, hC, hbad⟩ := exists_volume_badTilts_le hU hf hK hKU
  refine ⟨min h₁ (8 * ε ^ 3 / (C + 1)), lt_min hh₁ (by positivity), fun h hh E hE => ?_⟩
  set B : Set (ℝ × (Fin 3 → ℝ)) := Icc (-ε) ε ×ˢ Icc (fun _ => -ε) fun _ => ε
  have hB : volume B = ENNReal.ofReal (16 * ε ^ 4) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc_pi,
      Fin.prod_univ_three, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  by_contra hno
  push Not at hno
  have hBsub : B ⊆ E ∪ (badTilts f K h ∩ {l | ∀ m, |l.2 m| ≤ ε}) := by
    intro l ⟨ht, hq⟩
    have hq' : ∀ m, |l.2 m| ≤ ε := fun m => abs_le.2 ⟨hq.1 m, hq.2 m⟩
    by_contra hl
    simp only [mem_union, mem_inter_iff, not_or, not_and] at hl
    obtain ⟨m, hm⟩ := hno l hl.1 (fun hb => hl.2 hb hq') (abs_le.2 ht)
    exact absurd (hq' m) (not_le.2 hm)
  have hlt : C * h * ε < 8 * ε ^ 4 := by
    have := hh.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith [hh.1]
  have := (measure_mono hBsub).trans ((measure_union_le _ _).trans
    (add_le_add hE (hbad h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ ε hε.le)))
  rw [hB, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg hC hh.1.le) hε.le),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hC hh.1.le) hε.le))] at this
  linarith

end FloerLinks.Sampling
