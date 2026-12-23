/-
Lemmas only: small tilts keep sampled labels constant across the axis of a straightened crossing.
-/
import Canon.Lemmas.FloerLinks.Detection.Sampling.FirstMoment

/-!
# Crossings of a concave edge

Near a crossing with a line along an axis the function has been straightened to depend on the
coordinate along that axis alone, which it follows at a positive rate.  After a tilt of size `ε`
two cubes in one layer of the column round the line get different labels only if the value there
is `O(ε h)`.  As only `O(1 + ε / h)` layers come that close to the value zero, such tilts have
volume `O(ε⁴ (ε + h))`
(`FloerLinks.Sampling.exists_volume_crossingTilts_le`).  So, choosing the size first and then
the mesh, one tilt is good for finitely many sampled functions and crossings at once
(`FloerLinks.Sampling.exists_goodTilt_family`).
-/

open MeasureTheory Grid.Cubical Set Metric

namespace FloerLinks.Sampling

/-- The coordinates of a vertex as a vector. -/
def intCoords (v : Vertex) : Fin 3 → ℤ := ![v.x, v.y, v.z]

/-- The cube lies in the column round the line through `b` along the axis `i`. -/
def InColumn (b : Vertex) (i : Fin 3) (c : Vertex) : Prop :=
  ∀ m, m ≠ i → intCoords c m = intCoords b m - 1 ∨ intCoords c m = intCoords b m

/-- The tilts after which two cubes in one layer of the column get different labels, both centres
lying in `W`. -/
def crossingTilts (f : ℝ × ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ × ℝ)) (b : Vertex) (i : Fin 3) (h : ℝ) :
    Set (ℝ × (Fin 3 → ℝ)) :=
  {l | ∃ c d, InColumn b i c ∧ InColumn b i d ∧ intCoords c i = intCoords d i ∧ point h c ∈ W ∧
    point h d ∈ W ∧ c ∈ sampled (fun x => f x + tilt l x) h ∧
    d ∉ sampled (fun x => f x + tilt l x) h}

/-- The coordinates of a centre. -/
theorem coords_point (h : ℝ) (c : Vertex) (m : Fin 3) :
    coords (point h c) m = h * ((intCoords c m : ℝ) + 1 / 2) := by
  fin_cases m <;> simp [coords, intCoords, point, centre]

/-- The coordinates of a point are bounded by its norm. -/
theorem abs_coords_le (x : ℝ × ℝ × ℝ) (m : Fin 3) : |coords x m| ≤ ‖x‖ := by
  fin_cases m <;> simp [coords, Prod.norm_def]

/-- The product of short slopes with short coordinates. -/
theorem abs_sum_mul_le {q y : Fin 3 → ℝ} {ε a : ℝ} (hq : ∀ m, |q m| ≤ ε) (hy : ∀ m, |y m| ≤ a) :
    |∑ m, q m * y m| ≤ 3 * ε * a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε * a)
    fun m _ => ?_).trans (le_of_eq (by simp; ring)))
  rw [abs_mul]
  exact mul_le_mul (hq m) (hy m) (abs_nonneg _) ((abs_nonneg _).trans (hq m))

/-- The layers near a value: the cubes of a column with centres in `W` at which a function is
small, if that function changes at a rate of at least `κ` along the axis. -/
theorem exists_cubes_near_value {f : ℝ × ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ × ℝ)} {κ h B : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hB : 0 ≤ B) {i : Fin 3}
    (hf : ∀ x ∈ W, ∀ y ∈ W, κ * |coords x i - coords y i| ≤ |f x - f y|) (b : Vertex) :
    ∃ S : Finset Vertex, (∀ c, InColumn b i c → point h c ∈ W → |f (point h c)| ≤ B → c ∈ S) ∧
      (S.card : ℝ) ≤ 4 * (4 * B / (κ * h) + 1) := by
  classical
  have hw : 0 ≤ 2 * B / (κ * h) := by positivity
  by_cases hex : ∃ c₀, point h c₀ ∈ W ∧ |f (point h c₀)| ≤ B
  swap
  · refine ⟨∅, fun c _ hcW hc => absurd ⟨c, hcW, hc⟩ hex, ?_⟩
    rw [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨c₀, hW₀, hc₀⟩ := hex
  set w := ⌊2 * B / (κ * h)⌋₊ with hwdef
  set k₀ := intCoords c₀ i
  let T : Fin 3 → Finset ℤ := fun m =>
    if m = i then Finset.Icc (k₀ - w) (k₀ + w) else {intCoords b m - 1, intCoords b m}
  refine ⟨(Fintype.piFinset T).image fun u => (⟨u 0, u 1, u 2⟩ : Vertex),
    fun c hc hcW hval => ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨intCoords c, Fintype.mem_piFinset.2 fun m => ?_, rfl⟩
    by_cases hm : m = i
    · subst hm
      have h₁ : κ * |coords (point h c) m - coords (point h c₀) m| ≤ 2 * B :=
        (hf _ hcW _ hW₀).trans ((abs_sub _ _).trans (by linarith))
      rw [coords_point, coords_point, ← mul_sub, abs_mul, abs_of_pos hh, add_sub_add_right_eq_sub,
        ← Int.cast_sub, ← Int.cast_abs, ← mul_assoc, mul_comm, ← le_div_iff₀ (mul_pos hκ hh)] at h₁
      have h₂ : (|intCoords c m - k₀|).toNat ≤ w := Nat.le_floor (by
        refine le_trans (le_of_eq ?_) h₁
        exact_mod_cast Int.toNat_of_nonneg (abs_nonneg (intCoords c m - k₀)))
      simp only [T, ↓reduceIte, Finset.mem_Icc]
      have := abs_le.1 ((Int.self_le_toNat _).trans (Int.ofNat_le.2 h₂))
      omega
    · simpa [T, hm] using hc m hm
  · have hT : (Fintype.piFinset T).card = 4 * (2 * w + 1) := by
      rw [Fintype.card_piFinset, Fin.prod_univ_succAbove _ i, Fin.prod_univ_two]
      simp [T, Fin.succAbove_ne, mul_comm]
      omega
    refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
    rw [hT]
    push_cast
    have := Nat.floor_le hw
    have : 4 * B / (κ * h) = 2 * (2 * B / (κ * h)) := by ring
    linarith

/-- **Crossings spoil few tilts.**  Where the function depends on one coordinate only and changes
along it at a rate of at least `κ`, the tilts of size `ε` changing labels inside a layer of a column
along that axis have volume `O(ε⁴ (ε + h))`, whatever the column. -/
theorem exists_volume_crossingTilts_le {f : ℝ × ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ × ℝ)}
    (hW : Bornology.IsBounded W) {i : Fin 3} {κ : ℝ} (hκ : 0 < κ)
    (hflat : ∀ x ∈ W, ∀ y ∈ W, coords x i = coords y i → f x = f y)
    (hf : ∀ x ∈ W, ∀ y ∈ W, κ * |coords x i - coords y i| ≤ |f x - f y|) :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ ε, 0 ≤ ε → ∀ b,
      volume (crossingTilts f W b i h ∩ {l | |l.1| ≤ ε ∧ ∀ m, |l.2 m| ≤ ε}) ≤
        ENNReal.ofReal (C * ε ^ 4 * (ε + h)) := by
  classical
  obtain ⟨R, hR⟩ := hW.subset_closedBall 0
  set R' := max R 0
  refine ⟨192 * (4 * (3 * R' + 4) / κ + 1), by positivity, fun h hh ε hε b => ?_⟩
  obtain ⟨hh₀, hh₁⟩ := hh
  obtain ⟨S, hS, hcard⟩ :=
    exists_cubes_near_value (B := ε * (3 * R' + 4)) hκ hh₀ (by positivity) hf b
  let event : Vertex → Set (ℝ × (Fin 3 → ℝ)) := fun c =>
    {l | (∀ m, |l.2 m| ≤ ε) ∧
      |l.1 - -(f (point h c) + ∑ m, l.2 m * coords (point h c) m)| ≤ 3 * ε * h}
  have hone : ∀ c, volume (event c) ≤ ENNReal.ofReal (48 * ε ^ 4 * h) := fun c => by
    rw [Measure.volume_eq_prod]
    refine (measure_slab_le (S := Icc (fun _ => -ε) fun _ => ε) measurableSet_Icc
      (c := fun q : Fin 3 → ℝ =>
        -(f (point h c) + ∑ m, q m * coords (point h c) m))
      (by fun_prop) (3 * ε * h) fun l hl =>
        ⟨⟨fun m => (abs_le.1 (hl.1 m)).1, fun m => (abs_le.1 (hl.1 m)).2⟩, hl.2⟩).trans ?_
    rw [Real.volume_Icc_pi, Fin.prod_univ_three, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by ring_nf)
  have hcover : crossingTilts f W b i h ∩ {l | |l.1| ≤ ε ∧ ∀ m, |l.2 m| ≤ ε} ⊆
      ⋃ c ∈ S, event c := by
    rintro l ⟨⟨c, d, hc, hd, hlay, hcW, hdW, hcP, hdP⟩, ht, hq⟩
    simp only [sampled, mem_ofPred_eq, not_lt, tilt] at hcP hdP
    have hlay' : f (point h d) = f (point h c) :=
      hflat _ hdW _ hcW (by rw [coords_point, coords_point, hlay])
    have hdiff : |∑ m, l.2 m * (coords (point h d) m - coords (point h c) m)| ≤ 3 * ε * h := by
      refine abs_sum_mul_le hq fun m => ?_
      rw [coords_point, coords_point, ← mul_sub, abs_mul, abs_of_pos hh₀]
      refine mul_le_of_le_one_right hh₀.le ?_
      by_cases hm : m = i
      · subst hm
        rw [hlay]
        simp
      · rw [abs_le]
        rcases hc m hm with e | e <;> rcases hd m hm with e' | e' <;> rw [e, e'] <;>
          push_cast <;> constructor <;> linarith
    simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
    have hsmall : |f (point h c) +
        (l.1 + ∑ m, l.2 m * coords (point h c) m)| ≤ 3 * ε * h := by
      rw [hlay'] at hdP
      obtain ⟨k₁, k₂⟩ := abs_le.1 hdiff
      rw [abs_le]
      constructor <;> linarith
    refine mem_biUnion (hS c hc hcW ?_) ⟨hq, ?_⟩
    · have hX : |∑ m, l.2 m * coords (point h c) m| ≤ 3 * ε * R' :=
        abs_sum_mul_le hq fun m => (abs_coords_le _ m).trans
          ((mem_closedBall_zero_iff.1 (hR hcW)).trans (le_max_left _ _))
      have hεh : ε * h ≤ ε := mul_le_of_le_one_right hε hh₁
      obtain ⟨k₁, k₂⟩ := abs_le.1 hsmall
      obtain ⟨k₃, k₄⟩ := abs_le.1 hX
      obtain ⟨k₅, k₆⟩ := abs_le.1 ht
      rw [abs_le]
      constructor <;> nlinarith
    · rw [sub_neg_eq_add, show l.1 + (f (point h c) +
          ∑ m, l.2 m * coords (point h c) m) = f (point h c) +
          (l.1 + ∑ m, l.2 m * coords (point h c) m) by ring]
      exact hsmall
  calc volume (crossingTilts f W b i h ∩ {l | |l.1| ≤ ε ∧ ∀ m, |l.2 m| ≤ ε})
      ≤ ∑ c ∈ S, volume (event c) := (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ S.card • ENNReal.ofReal (48 * ε ^ 4 * h) :=
        Finset.sum_le_card_nsmul _ _ _ fun c _ => hone c
    _ ≤ ENNReal.ofReal (192 * (4 * (3 * R' + 4) / κ + 1) * ε ^ 4 * (ε + h)) := by
        rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        apply ENNReal.ofReal_le_ofReal
        calc (S.card : ℝ) * (48 * ε ^ 4 * h)
            ≤ 4 * (4 * (ε * (3 * R' + 4)) / (κ * h) + 1) * (48 * ε ^ 4 * h) := by gcongr
          _ = 192 * ε ^ 4 * (4 * (3 * R' + 4) / κ * ε + h) := by
              field_simp
              ring
          _ ≤ _ := by
              have : 0 ≤ 4 * (3 * R' + 4) / κ := by positivity
              have : 0 ≤ ε ^ 4 := by positivity
              nlinarith [hh₀, hε, mul_nonneg (mul_nonneg this ‹0 ≤ 4 * (3 * R' + 4) / κ›) hh₀.le,
                mul_nonneg this hε]

/-- **One tilt for a whole step.**  For finitely many functions of class `C²` on compact sets and
finitely many straightened crossings: every small size, then every small mesh, then every choice of
the columns, leaves a tilt of that size that spoils none of them. -/
theorem exists_goodTilt_family {ι κι : Type*} [Finite ι] [Finite κι]
    {f : ι → ℝ × ℝ × ℝ → ℝ} {U K : ι → Set (ℝ × ℝ × ℝ)} (hU : ∀ j, IsOpen (U j))
    (hf : ∀ j, ContDiffOn ℝ 2 (f j) (U j)) (hK : ∀ j, IsCompact (K j)) (hKU : ∀ j, K j ⊆ U j)
    {g : κι → ℝ × ℝ × ℝ → ℝ} {W : κι → Set (ℝ × ℝ × ℝ)} {i : κι → Fin 3} {κ : κι → ℝ}
    (hW : ∀ k, Bornology.IsBounded (W k)) (hκ : ∀ k, 0 < κ k)
    (hflat : ∀ k, ∀ x ∈ W k, ∀ y ∈ W k, coords x (i k) = coords y (i k) → g k x = g k y)
    (hg : ∀ k, ∀ x ∈ W k, ∀ y ∈ W k,
      κ k * |coords x (i k) - coords y (i k)| ≤ |g k x - g k y|) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ h₀, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ b : κι → Vertex,
      ∃ l, |l.1| ≤ ε ∧ (∀ m, |l.2 m| ≤ ε) ∧ (∀ j, l ∉ badTilts (f j) (K j) h) ∧
        ∀ k, l ∉ crossingTilts (g k) (W k) (b k) (i k) h := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κι
  choose C₁ h₁ hh₁ hC₁ hbad using fun j => exists_volume_badTilts_le (hU j) (hf j) (hK j) (hKU j)
  choose C₂ hC₂ hcross using fun k => exists_volume_crossingTilts_le (hW k) (hκ k) (hflat k) (hg k)
  set A := ∑ j, C₁ j
  set B := ∑ k, C₂ k
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hC₁ j
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => hC₂ k
  refine ⟨1 / (B + 1), by positivity, fun ε hε => ?_⟩
  obtain ⟨h₂, hh₂, hle⟩ : ∃ h₂, 0 < h₂ ∧ ∀ j, h₂ ≤ h₁ j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min h₁
      exact ⟨h₁ j₀, hh₁ j₀, hj₀⟩
  refine ⟨min (min 1 h₂) (min ε (ε ^ 3 / (A + 1))), by
    refine lt_min (lt_min one_pos hh₂) (lt_min hε.1 ?_)
    exact div_pos (pow_pos hε.1 3) (by positivity), fun h hh b => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hh
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := hh
  set Box : Set (ℝ × (Fin 3 → ℝ)) := Icc (-ε) ε ×ˢ Icc (fun _ => -ε) fun _ => ε
  have hBox : volume Box = ENNReal.ofReal (16 * ε ^ 4) := by
    have := hε.1
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc_pi,
      Fin.prod_univ_three, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  by_contra hno
  push Not at hno
  have hsub : Box ⊆ (⋃ j, badTilts (f j) (K j) h ∩ {l | ∀ m, |l.2 m| ≤ ε}) ∪
      ⋃ k, crossingTilts (g k) (W k) (b k) (i k) h ∩ {l | |l.1| ≤ ε ∧ ∀ m, |l.2 m| ≤ ε} := by
    intro l ⟨ht, hq⟩
    have hq' : ∀ m, |l.2 m| ≤ ε := fun m => abs_le.2 ⟨hq.1 m, hq.2 m⟩
    by_cases hj : ∃ j, l ∈ badTilts (f j) (K j) h
    · obtain ⟨j, hj⟩ := hj
      exact Or.inl (mem_iUnion.2 ⟨j, hj, hq'⟩)
    · push Not at hj
      obtain ⟨k, hk⟩ := hno l (abs_le.2 ht) hq' hj
      exact Or.inr (mem_iUnion.2 ⟨k, hk, abs_le.2 ht, hq'⟩)
  have hvol : volume Box ≤ ENNReal.ofReal (A * h * ε) + ENNReal.ofReal (B * ε ^ 4 * (ε + h)) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · refine (measure_iUnion_fintype_le _ _).trans ?_
      rw [show A * h * ε = ∑ j, C₁ j * h * ε by rw [Finset.sum_mul, Finset.sum_mul],
        ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (hC₁ j) h0.le) hε.1.le]
      exact Finset.sum_le_sum fun j _ => hbad j h ⟨h0, h2.trans_le (hle j)⟩ ε hε.1.le
    · refine (measure_iUnion_fintype_le _ _).trans ?_
      rw [show B * ε ^ 4 * (ε + h) = ∑ k, C₂ k * ε ^ 4 * (ε + h) by
          rw [Finset.sum_mul, Finset.sum_mul],
        ENNReal.ofReal_sum_of_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (hC₂ k) (pow_nonneg hε.1.le 4)) (add_nonneg hε.1.le h0.le)]
      exact Finset.sum_le_sum fun k _ => hcross k h ⟨h0, h1.le⟩ ε hε.1.le (b k)
  have n₁ : 0 ≤ A * h * ε := mul_nonneg (mul_nonneg hA h0.le) hε.1.le
  have n₂ : 0 ≤ B * ε ^ 4 * (ε + h) :=
    mul_nonneg (mul_nonneg hB (pow_nonneg hε.1.le 4)) (add_nonneg hε.1.le h0.le)
  rw [hBox, ← ENNReal.ofReal_add n₁ n₂, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol
  have k₁ : A * h * ε ≤ ε ^ 4 := by
    rw [lt_div_iff₀ (by linarith)] at h4
    nlinarith [hε.1]
  have k₂ : B * ε ^ 4 * (ε + h) ≤ 2 * ε ^ 4 := by
    have hb : B * ε ≤ 1 := by
      have := hε.2.le
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith [hε.1]
    have hbh : B * h ≤ 1 := (mul_le_mul_of_nonneg_left h3.le hB).trans hb
    nlinarith [pow_nonneg hε.1.le 4]
  nlinarith [pow_pos hε.1 4]

end FloerLinks.Sampling
