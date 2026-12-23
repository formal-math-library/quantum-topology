/-
Sums of angles over a set of vertices when that set shrinks.
-/
import Canon.Lemmas.Geometry.CirclePattern.Corner

/-!
# The angles at a set of vertices of a circle pattern

For a set `M` of vertices, `share M θ r t` is the part of the angle sum `π` of the triangle `t`
sitting at vertices of `M`. When the radii on `M` shrink relative to the others it increases to
`shrinkLimit M θ t`: `π` if two or three vertices are in `M`, the supplement of the angle of the
opposite pair if exactly one is. Hence the angle sum over `M` is below `maxAngle` and, applied to
the complement, above `minAngle`.

## Main results

* `CirclePattern.angleTotal_le`, `CirclePattern.angleTotal_lt`: monotonicity.
* `CirclePattern.tendsto_angleTotal`: the limit when `M` shrinks.
* `CirclePattern.angleTotal_lt_maxAngle`, `CirclePattern.minAngle_lt_angleTotal`: the two bounds.
* `CirclePattern.angleSum_eq_angleTotal`: the link with `CirclePacking.angleSum`.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace CirclePattern

variable {V : Type*} [DecidableEq V]

/-- The part of the angle sum of the triangle `t` at vertices in `M`. -/
def share (M : Finset V) (θ : V → V → ℝ) (r : V → ℝ) (t : V × V × V) : ℝ :=
  let a := cos (θ t.2.1 t.2.2)
  let b := cos (θ t.1 t.2.2)
  let c := cos (θ t.1 t.2.1)
  (if t.1 ∈ M then corner a b c (r t.1) (r t.2.1) (r t.2.2) else 0) +
  (if t.2.1 ∈ M then corner b c a (r t.2.1) (r t.2.2) (r t.1) else 0) +
  (if t.2.2 ∈ M then corner c a b (r t.2.2) (r t.1) (r t.2.1) else 0)

/-- The limit of `share` when the radii on `M` shrink relative to the others. -/
def shrinkLimit (M : Finset V) (θ : V → V → ℝ) (t : V × V × V) : ℝ :=
  if t.1 ∈ M then
    if t.2.1 ∈ M ∨ t.2.2 ∈ M then π else π - θ t.2.1 t.2.2
  else if t.2.1 ∈ M then
    if t.2.2 ∈ M then π else π - θ t.1 t.2.2
  else if t.2.2 ∈ M then π - θ t.1 t.2.1 else 0

/-- The sum of the angles at the vertices in `M`, over all triangles. -/
def angleTotal (T : Finset (V × V × V)) (θ : V → V → ℝ) (r : V → ℝ) (M : Finset V) : ℝ :=
  ∑ t ∈ T, share M θ r t

/-- The supremum of the angle total at `M`, reached as the circles of `M` shrink. -/
def maxAngle (T : Finset (V × V × V)) (θ : V → V → ℝ) (M : Finset V) : ℝ :=
  ∑ t ∈ T, shrinkLimit M θ t

/-- The infimum of the angle total at `M`, reached as the other circles shrink. -/
def minAngle [Fintype V] (T : Finset (V × V × V)) (θ : V → V → ℝ) (M : Finset V) : ℝ :=
  π * T.card - maxAngle T θ Mᶜ

/-- The triangle `t` has a vertex in `M` and a vertex outside. -/
def IsCrossing (M : Finset V) (t : V × V × V) : Prop :=
  (t.1 ∈ M ∨ t.2.1 ∈ M ∨ t.2.2 ∈ M) ∧ ¬(t.1 ∈ M ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M)

variable {T : Finset (V × V × V)} {θ : V → V → ℝ} {M : Finset V} {r r' : V → ℝ}

/-- The cosine of an angle in `[0, π/2]` lies in `[0, 1]`. -/
theorem cos_mem_Icc {s : ℝ} (h : s ∈ Icc 0 (π / 2)) : cos s ∈ Icc (0 : ℝ) 1 :=
  ⟨cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩, cos_le_one s⟩

/-- In each triangle, growing the radii outside `M` does not decrease the angles at `M`, and
increases them strictly if the triangle crosses and the growth is strict. -/
theorem share_le_and_lt (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (heq : ∀ v ∈ M, r v = r' v) (hle : ∀ v ∉ M, r v ≤ r' v) (t : V × V × V) :
    share M θ r t ≤ share M θ r' t ∧
      (IsCrossing M t → (∀ v ∉ M, r v < r' v) → share M θ r t < share M θ r' t) := by
  obtain ⟨i, j, k⟩ := t
  have hr' : ∀ v, 0 < r' v := fun v => by
    by_cases hv : v ∈ M
    · exact heq v hv ▸ hr v
    · exact (hr v).trans_le (hle v hv)
  have ha := cos_mem_Icc (hθ j k)
  have hb := cos_mem_Icc (hθ i k)
  have hc := cos_mem_Icc (hθ i j)
  simp only [share, IsCrossing]
  by_cases h1 : i ∈ M <;> by_cases h2 : j ∈ M <;> by_cases h3 : k ∈ M <;>
    simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add, and_true, and_false,
      or_true, or_false, not_true, not_false_iff, IsEmpty.forall_iff, forall_const]
  · rw [heq i h1, heq j h2, heq k h3]
  · rw [← heq i h1, ← heq j h2]
    have m1 := corner_mono ha hb hc (hr i) (hr j) (hr k) le_rfl (hle k h3)
    have m2 := corner_mono hb hc ha (hr j) (hr k) (hr i) (hle k h3) le_rfl
    refine ⟨add_le_add m1 m2, fun hs => ?_⟩
    rcases corner_lt_or_next ha hb hc (hr i) (hr j) (hr k) (hs k h3) with h | h
    · linarith
    · linarith
  · rw [← heq i h1, ← heq k h3]
    have m1 := corner_mono hc ha hb (hr k) (hr i) (hr j) le_rfl (hle j h2)
    have m2 := corner_mono ha hb hc (hr i) (hr j) (hr k) (hle j h2) le_rfl
    refine ⟨add_le_add m2 m1, fun hs => ?_⟩
    rcases corner_lt_or_next hc ha hb (hr k) (hr i) (hr j) (hs j h2) with h | h
    · linarith
    · linarith
  · rw [← heq i h1]
    exact ⟨corner_mono ha hb hc (hr i) (hr j) (hr k) (hle j h2) (hle k h3), fun hs =>
      corner_lt_of_lt_lt ha hb hc (hr i) (hr j) (hr k) (hs j h2) (hs k h3)⟩
  · rw [← heq j h2, ← heq k h3]
    have m1 := corner_mono hb hc ha (hr j) (hr k) (hr i) le_rfl (hle i h1)
    have m2 := corner_mono hc ha hb (hr k) (hr i) (hr j) (hle i h1) le_rfl
    refine ⟨add_le_add m1 m2, fun hs => ?_⟩
    rcases corner_lt_or_next hb hc ha (hr j) (hr k) (hr i) (hs i h1) with h | h
    · linarith
    · linarith
  · rw [← heq j h2]
    exact ⟨corner_mono hb hc ha (hr j) (hr k) (hr i) (hle k h3) (hle i h1), fun hs =>
      corner_lt_of_lt_lt hb hc ha (hr j) (hr k) (hr i) (hs k h3) (hs i h1)⟩
  · rw [← heq k h3]
    exact ⟨corner_mono hc ha hb (hr k) (hr i) (hr j) (hle i h1) (hle j h2), fun hs =>
      corner_lt_of_lt_lt hc ha hb (hr k) (hr i) (hr j) (hs i h1) (hs j h2)⟩
  · exact le_rfl

/-- Growing the radii outside `M` does not decrease the angle total at `M`. -/
theorem angleTotal_le (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (heq : ∀ v ∈ M, r v = r' v) (hle : ∀ v ∉ M, r v ≤ r' v) :
    angleTotal T θ r M ≤ angleTotal T θ r' M :=
  Finset.sum_le_sum fun t _ => (share_le_and_lt hθ hr heq hle t).1

/-- Growing the radii outside `M` strictly increases the angle total at `M` if some triangle
crosses. -/
theorem angleTotal_lt (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (heq : ∀ v ∈ M, r v = r' v) (hlt : ∀ v ∉ M, r v < r' v) (hM : ∃ t ∈ T, IsCrossing M t) :
    angleTotal T θ r M < angleTotal T θ r' M := by
  obtain ⟨t, ht, hcr⟩ := hM
  have h := share_le_and_lt hθ hr heq (fun v hv => (hlt v hv).le)
  exact Finset.sum_lt_sum (fun t _ => (h t).1) ⟨t, ht, (h t).2 hcr hlt⟩

/-- A common factor of all radii changes no angle. -/
theorem angleTotal_smul {s : ℝ} (hs : 0 < s) :
    angleTotal T θ (fun v => s * r v) M = angleTotal T θ r M := by
  simp only [angleTotal, share, corner_smul hs]

/-- When the radii on `M` shrink relative to the others, each share tends to its limit. -/
theorem tendsto_share {ι : Type*} {l : Filter ι} {θs : ι → V → V → ℝ} {rs : ι → V → ℝ}
    (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hθs : ∀ n u v, θs n u v ∈ Icc 0 (π / 2))
    (hlim : ∀ u v, Tendsto (fun n => θs n u v) l (𝓝 (θ u v))) (hr : ∀ n v, 0 < rs n v)
    (h : ∀ u ∈ M, ∀ v ∉ M, Tendsto (fun n => rs n u / rs n v) l (𝓝 0)) (t : V × V × V) :
    Tendsto (fun n => share M (θs n) (rs n) t) l (𝓝 (shrinkLimit M θ t)) := by
  obtain ⟨i, j, k⟩ := t
  have hcs : ∀ u v, Tendsto (fun n => cos (θs n u v)) l (𝓝 (cos (θ u v))) := fun u v =>
    (continuous_cos.tendsto _).comp (hlim u v)
  have hsum : ∀ n, corner (cos (θs n j k)) (cos (θs n i k)) (cos (θs n i j)) (rs n i) (rs n j)
        (rs n k) +
      corner (cos (θs n i k)) (cos (θs n i j)) (cos (θs n j k)) (rs n j) (rs n k) (rs n i) +
      corner (cos (θs n i j)) (cos (θs n j k)) (cos (θs n i k)) (rs n k) (rs n i) (rs n j) = π :=
    fun n => corner_add_corner_add_corner (cos_mem_Icc (hθs n j k)) (cos_mem_Icc (hθs n i k))
      (cos_mem_Icc (hθs n i j)) (hr n i) (hr n j) (hr n k)
  have hacos : ∀ u v, arccos (cos (θ u v)) = θ u v := fun u v =>
    arccos_cos (hθ u v).1 (by linarith [(hθ u v).2, pi_pos])
  simp only [share, shrinkLimit]
  by_cases h1 : i ∈ M <;> by_cases h2 : j ∈ M <;> by_cases h3 : k ∈ M <;>
    simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add, or_self, true_or, or_true]
  · exact (tendsto_congr hsum).2 tendsto_const_nhds
  · have := (tendsto_corner_grow (hcs i j) (hcs j k) (hcs i k)
      (fun n => hr n k) (h i h1 k h3) (h j h2 k h3)).const_sub π
    rw [sub_zero] at this
    exact this.congr fun n => by linarith [hsum n]
  · have := (tendsto_corner_grow (hcs i k) (hcs i j) (hcs j k)
      (fun n => hr n j) (h k h3 j h2) (h i h1 j h2)).const_sub π
    rw [sub_zero] at this
    exact this.congr fun n => by linarith [hsum n]
  · have := tendsto_corner_shrink (hcs j k) (hcs i k) (hcs i j)
      (fun n => hr n j) (fun n => hr n k) (h i h1 j h2) (h i h1 k h3)
    rwa [hacos] at this
  · have := (tendsto_corner_grow (hcs j k) (hcs i k) (hcs i j)
      (fun n => hr n i) (h j h2 i h1) (h k h3 i h1)).const_sub π
    rw [sub_zero] at this
    exact this.congr fun n => by linarith [hsum n]
  · have := tendsto_corner_shrink (hcs i k) (hcs i j) (hcs j k)
      (fun n => hr n k) (fun n => hr n i) (h j h2 k h3) (h j h2 i h1)
    rwa [hacos] at this
  · have := tendsto_corner_shrink (hcs i j) (hcs j k) (hcs i k)
      (fun n => hr n i) (fun n => hr n j) (h k h3 i h1) (h k h3 j h2)
    rwa [hacos] at this
  · exact tendsto_const_nhds

/-- When the radii on `M` shrink relative to the others, the angle total tends to `maxAngle`. -/
theorem tendsto_angleTotal {ι : Type*} {l : Filter ι} {θs : ι → V → V → ℝ} {rs : ι → V → ℝ}
    (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hθs : ∀ n u v, θs n u v ∈ Icc 0 (π / 2))
    (hlim : ∀ u v, Tendsto (fun n => θs n u v) l (𝓝 (θ u v))) (hr : ∀ n v, 0 < rs n v)
    (h : ∀ u ∈ M, ∀ v ∉ M, Tendsto (fun n => rs n u / rs n v) l (𝓝 0)) :
    Tendsto (fun n => angleTotal T (θs n) (rs n) M) l (𝓝 (maxAngle T θ M)) :=
  tendsto_finsetSum _ fun t _ => tendsto_share hθ hθs hlim hr h t

/-- The angle total depends continuously on the radii and the intersection angles. -/
theorem continuousAt_angleTotal {ι : Type*} {l : Filter ι} {θs : ι → V → V → ℝ}
    {rs : ι → V → ℝ} (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2))
    (hlim : ∀ u v, Tendsto (fun n => θs n u v) l (𝓝 (θ u v))) (hr : ∀ v, 0 < r v)
    (h : ∀ v, Tendsto (fun n => rs n v) l (𝓝 (r v))) :
    Tendsto (fun n => angleTotal T (θs n) (rs n) M) l (𝓝 (angleTotal T θ r M)) := by
  have hcs : ∀ u v, Tendsto (fun n => cos (θs n u v)) l (𝓝 (cos (θ u v))) := fun u v =>
    (continuous_cos.tendsto _).comp (hlim u v)
  have key : ∀ (u v w : V) (i j k l' m n' : V) (p : Prop) [Decidable p],
      Tendsto (fun n => if p then corner (cos (θs n i j)) (cos (θs n k l')) (cos (θs n m n'))
        (rs n u) (rs n v) (rs n w) else 0) l (𝓝 (if p then corner (cos (θ i j)) (cos (θ k l'))
        (cos (θ m n')) (r u) (r v) (r w) else 0)) := by
    intro u v w i j k l' m n' p _
    split_ifs
    · exact tendsto_corner (cos_mem_Icc (hθ _ _)).1 (cos_mem_Icc (hθ _ _)).1 (hr u) (hr v).le
        (hr w).le (h u) (h v) (h w) (hcs i j) (hcs k l') (hcs m n')
    · exact tendsto_const_nhds
  exact tendsto_finsetSum _ fun t _ =>
    ((key _ _ _ _ _ _ _ _ _ _).add (key _ _ _ _ _ _ _ _ _ _)).add (key _ _ _ _ _ _ _ _ _ _)

/-- The angle total at `M` stays below `maxAngle` if a triangle crosses `M`. -/
theorem angleTotal_lt_maxAngle (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (hM : ∃ t ∈ T, IsCrossing M t) : angleTotal T θ r M < maxAngle T θ M := by
  let s : ℕ → V → ℝ := fun n v => if v ∈ M then r v else 2 ^ n * r v
  have hs : ∀ n v, 0 < s n v := fun n v => by
    dsimp only [s]; split_ifs <;> [exact hr v; exact mul_pos (pow_pos two_pos n) (hr v)]
  have hseq : ∀ (m n : ℕ) v, v ∈ M → s m v = s n v := fun m n v hv => by simp [s, hv]
  have h0 : s 0 = r := funext fun v => by simp [s]
  have h01 : angleTotal T θ (s 0) M < angleTotal T θ (s 1) M :=
    angleTotal_lt hθ (hs 0) (hseq 0 1) (fun v hv => by simp [s, hv]; linarith [hr v]) hM
  have hlim : Tendsto (fun n => angleTotal T θ (s n) M) atTop (𝓝 (maxAngle T θ M)) := by
    refine tendsto_angleTotal hθ (fun _ => hθ) (fun _ _ => tendsto_const_nhds) hs
      fun u hu v hv => ?_
    have : Tendsto (fun n : ℕ => r u / r v * (1 / 2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (r u / r v)
    exact this.congr fun n => by simp [s, hu, hv, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [h0] at h01
  refine h01.trans_le (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  refine angleTotal_le hθ (hs 1) (hseq 1 n) fun v hv => ?_
  simp only [s, hv, ↓reduceIte]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (hr v).le

/-- The angle total is the sum over its vertices. -/
theorem sum_angleTotal_singleton (r : V → ℝ) :
    ∑ v ∈ M, angleTotal T θ r {v} = angleTotal T θ r M := by
  simp only [angleTotal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [share, Finset.mem_singleton, Finset.sum_add_distrib, Finset.sum_ite_eq]

/-- `CirclePacking.angleSum` for symmetric angles is the angle total at one vertex. -/
theorem angleSum_eq_angleTotal (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2))
    (hsymm : ∀ u v, θ u v = θ v u) (hr : ∀ v, 0 < r v) (v : V) :
    CirclePacking.angleSum 0 T θ r v = angleTotal T θ r {v} := by
  have hc := fun u w => (cos_mem_Icc (hθ u w)).1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [share, Finset.mem_singleton, triangleAngle_zero_eq (hc _ _) (hc _ _) (hc _ _) (hr _)
    (hr _) (hr _)]
  rw [hsymm t.2.2 t.1, hsymm t.2.1 t.1, hsymm t.2.2 t.2.1]

variable [Fintype V]

/-- The shares of a set and of its complement fill the triangle. -/
theorem share_add_share_compl (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (t : V × V × V) : share M θ r t + share Mᶜ θ r t = π := by
  rw [← corner_add_corner_add_corner (cos_mem_Icc (hθ t.2.1 t.2.2)) (cos_mem_Icc (hθ t.1 t.2.2))
    (cos_mem_Icc (hθ t.1 t.2.1)) (hr t.1) (hr t.2.1) (hr t.2.2)]
  simp only [share, Finset.mem_compl]
  split_ifs <;> ring

/-- The angle totals of a set and of its complement fill all triangles. -/
theorem angleTotal_compl (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v) :
    angleTotal T θ r M = π * T.card - angleTotal T θ r Mᶜ := by
  rw [eq_sub_iff_add_eq, angleTotal, angleTotal, ← Finset.sum_add_distrib]
  simp only [share_add_share_compl hθ hr, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The angle total at `M` stays above `minAngle` if a triangle crosses `M`. -/
theorem minAngle_lt_angleTotal (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v)
    (hM : ∃ t ∈ T, IsCrossing M t) : minAngle T θ M < angleTotal T θ r M := by
  rw [minAngle, angleTotal_compl hθ hr]
  refine sub_lt_sub_left (angleTotal_lt_maxAngle hθ hr ?_) _
  obtain ⟨t, ht, h1, h2⟩ := hM
  refine ⟨t, ht, ?_⟩
  simp only [IsCrossing, Finset.mem_compl]
  tauto

end CirclePattern
