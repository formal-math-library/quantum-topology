/-
Pieces, perturbations and combinations of transverse polygonal paths.
-/
import Canon.Lemmas.Knot.Transverse.RadialChords
import Canon.Lemmas.Knot.Polygon.Move

/-!
# Pieces, perturbations and combinations of transverse polygonal paths

* `Knot.IsTransPath.cross2_of_gap`, `Knot.IsTransPath.contactIncrement_of_gap`: on a part of an
  edge both quantities scale with the length.
* `Knot.IsTransPath.exists_bounds_of_close`: a small displacement of the vertices keeps bounds
  and the sense of rotation of every edge that is not radial.
* `Knot.IsTransPath.combination`: combinations of two families which, on every edge, share an end
  point.
-/

open PolyLink

noncomputable section

namespace Knot

variable {n : ℕ}

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- The cross product of two points of an edge. -/
theorem cross2_of_gap (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    cross2 (q i s) (q i t) = (t - s) / (b - a) * cross2 (q i a) (q i b) := by
  simp only [cross2, h.apply_of_gap' hg hs, h.apply_of_gap' hg ht]
  rw [show (t - s) / (b - a) = (t - a) / (b - a) - (s - a) / (b - a) by rw [← sub_div]; ring]
  ring

/-- The contact increment between two points of an edge. -/
theorem contactIncrement_of_gap (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ}
    (hg : IsGap (B i) a b) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    contactIncrement (q i s) (q i t) = (t - s) / (b - a) * contactIncrement (q i a) (q i b) := by
  rw [contactIncrement, h.cross2_of_gap hg hs ht, contactIncrement, h.apply_of_gap' hg hs,
    h.apply_of_gap' hg ht,
    show (t - s) / (b - a) = (t - a) / (b - a) - (s - a) / (b - a) by rw [← sub_div]; ring]
  ring

/-- The speed bound between two points of an edge. -/
theorem norm_sub_of_gap (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ}
    (hg : IsGap (B i) a b) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : s ≤ t) : ‖q i t - q i s‖ = (t - s) / (b - a) * ‖q i b - q i a‖ := by
  rw [(h.pl i).chord hg.2.2.1 hg.2.2.2 hs.1 hst ht.2, norm_smul, Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.2 hst) (sub_pos.2 hg.2.2.1).le)]

end IsTransPath

/-- Two closed piecewise linear paths with the same break points are as close as at the break
points. -/
theorem IsPLPath.norm_sub_le_of_breaks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set ℝ} {γ : ℝ} (hB : IsBreakSet B γ) {q q' : ℝ → E} (hq : IsPLPath B γ q)
    (hq' : IsPLPath B γ q') {η : ℝ} (h : ∀ x ∈ B, ‖q' x - q x‖ ≤ η) (t : ℝ) :
    ‖q' t - q t‖ ≤ η := by
  obtain ⟨a, b, hg, hat, htb⟩ := hB.exists_gap t
  have hd := sub_pos.2 hg.2.2.1
  have hl0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) hd.le
  have hl1 : (t - a) / (b - a) ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : q' t - q t =
      (1 - (t - a) / (b - a)) • (q' a - q a) + ((t - a) / (b - a)) • (q' b - q b) := by
    rw [hq.2 a b hg.2.2.1 hg.2.2.2 t ⟨hat, htb.le⟩, hq'.2 a b hg.2.2.1 hg.2.2.2 t ⟨hat, htb.le⟩]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0, Real.norm_of_nonneg (sub_nonneg.2 hl1)]
  have h1 := mul_le_mul_of_nonneg_left (h a hg.1) (sub_nonneg.2 hl1)
  have h2 := mul_le_mul_of_nonneg_left (h b hg.2.1) hl0
  linarith

/-- The cross products of nearby pairs of points of bounded norm. -/
theorem abs_cross2_sub_le {p p' v v' : R3} {η R : ℝ} (hp : ‖p' - p‖ ≤ η) (hv : ‖v' - v‖ ≤ η)
    (hpR : ‖p‖ ≤ R) (hvR : ‖v‖ ≤ R) :
    |cross2 p' v' - cross2 p v| ≤ η * (4 * R + 2 * η) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have key : ∀ k l : Fin 3, |p' k * v' l - p k * v l| ≤ η * (2 * R + η) := by
    intro k l
    have h1 := (abs_apply_le_norm (p' - p) k).trans hp
    have h2 := (abs_apply_le_norm (v' - v) l).trans hv
    simp only [PiLp.sub_apply] at h1 h2
    have h3 := (abs_apply_le_norm p k).trans hpR
    have h4 := (abs_apply_le_norm v l).trans hvR
    have e : p' k * v' l - p k * v l =
        ((p' k - p k) * (v' l - v l) + (p' k - p k) * v l) + p k * (v' l - v l) := by ring
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) hη
    have := mul_le_mul h1 h4 (abs_nonneg _) hη
    have := mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)
    linarith
  have h01 := key 0 1
  have h10 := key 1 0
  rw [cross2, cross2, show p' 0 * v' 1 - p' 1 * v' 0 - (p 0 * v 1 - p 1 * v 0) =
    (p' 0 * v' 1 - p 0 * v 1) - (p' 1 * v' 0 - p 1 * v 0) by ring]
  refine (abs_sub _ _).trans ?_
  linarith

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **Small displacements.**  Moving the vertices of a family of transverse polygonal paths
slightly keeps half the rate, a slightly larger speed, and the sense of rotation of every edge
that is not radial. -/
theorem exists_bounds_of_close (h : IsTransPath B γ μ C q) :
    ∃ η, 0 < η ∧ ∀ q' : Fin n → ℝ → R3, (∀ i, Function.Periodic (q' i) (2 * Real.pi)) →
      (∀ i, IsPLPath (B i) γ (q' i)) → (∀ i, ∀ x ∈ B i, ‖q' i x - q i x‖ ≤ η) →
      IsTransPath B γ (μ / 2) (C + 1) q' ∧
        ∀ i a b, IsGap (B i) a b →
          (0 < cross2 (q i a) (q i b) → 0 < cross2 (q' i a) (q' i b)) ∧
          (cross2 (q i a) (q i b) < 0 → cross2 (q' i a) (q' i b) < 0) := by
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun q' _ _ _ => ⟨⟨half_pos h.rate_pos, by linarith [h.speed_pos],
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩⟩
  have hγ : 0 < γ := (h.breaks ⟨0, hn⟩).pos
  have hμ := h.rate_pos
  -- the smallest cross product of an edge that is not radial
  have hm : ∀ i, ∃ m, 0 < m ∧ ∀ a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0 →
      m ≤ |cross2 (q i a) (q i b)| := fun i =>
    (h.breaks i).exists_pos_forall_le_gap
      (fun a b k hab => by rwa [(h.periodic i).int_mul k, (h.periodic i).int_mul k])
      (fun a b k => by rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k])
      fun a b _ hab => abs_pos.2 hab
  choose m hm0 hm using hm
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  set η := min (γ / 2) (min 1 (min (μ * γ / (2 * (6 * R + 4))) (m₀ / (2 * (4 * R + 2)))))
  have hη : 0 < η := lt_min (half_pos hγ)
    (lt_min one_pos (lt_min (by positivity) (by positivity)))
  refine ⟨η, hη, fun q' hper hpl hclose => ?_⟩
  have hη1 : η ≤ γ / 2 := min_le_left _ _
  have hη2 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ μ * γ / (2 * (6 * R + 4)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη4 : η ≤ m₀ / (2 * (4 * R + 2)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hη3 hη4
  have hcross : ∀ i a b, IsGap (B i) a b →
      |cross2 (q' i a) (q' i b) - cross2 (q i a) (q i b)| ≤ η * (4 * R + 2) := fun i a b hg =>
    (abs_cross2_sub_le (hclose i a hg.1) (hclose i b hg.2.1) (hRle i a) (hRle i b)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hη.le)
  refine ⟨⟨half_pos hμ, by linarith [h.speed_pos], h.breaks, hpl, hper, fun i a b hg => ?_,
    fun i a b hg => ?_⟩, fun i a b hg => ?_⟩
  · have h1 := h.rate i a b hg
    have h2 := hg.gap_le (h.breaks i)
    have h3 := hcross i a b hg
    have ha := (abs_apply_le_norm (q' i a - q i a) 2).trans (hclose i a hg.1)
    have hb := (abs_apply_le_norm (q' i b - q i b) 2).trans (hclose i b hg.2.1)
    simp only [PiLp.sub_apply] at ha hb
    rw [abs_le] at ha hb h3
    have h4 := mul_le_mul_of_nonneg_left h2 hμ.le
    have h5 : 0 ≤ η * R := mul_nonneg hη.le (by linarith)
    unfold contactIncrement at h1 ⊢
    linarith
  · have h2 := hg.gap_le (h.breaks i)
    have e : q' i b - q' i a = (q i b - q i a) + ((q' i b - q i b) - (q' i a - q i a)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 := norm_sub_le (q' i b - q i b) (q' i a - q i a)
    linarith [h.speed i a b hg, hclose i a hg.1, hclose i b hg.2.1]
  · have h3 := abs_le.1 (hcross i a b hg)
    constructor
    · intro hc
      have h4 := (hm₀le i).trans (hm i a b hg hc.ne')
      rw [abs_of_pos hc] at h4
      linarith
    · intro hc
      have h4 := (hm₀le i).trans (hm i a b hg hc.ne)
      rw [abs_of_neg hc] at h4
      linarith

/-- **Combinations.**  Two families of transverse polygonal paths which share an end point on
every edge have transverse combinations. -/
theorem combination {q' : Fin n → ℝ → R3} (h : IsTransPath B γ μ C q)
    (h' : IsTransPath B γ μ C q')
    (hfix : ∀ i a b, IsGap (B i) a b → q' i a = q i a ∨ q' i b = q i b) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsTransPath B γ μ C fun i t => (1 - u) • q i t + u • q' i t := by
  refine ⟨h.rate_pos, h.speed_pos, h.breaks, fun i => ?_, fun i x => ?_, fun i a b hg => ?_,
    fun i a b hg => ?_⟩
  · refine (h.breaks i).isPLPath_of_gaps fun a b hg x hx => ?_
    rw [(h.pl i).2 a b hg.2.2.1 hg.2.2.2 x hx, (h'.pl i).2 a b hg.2.2.1 hg.2.2.2 x hx]
    module
  · show (1 - u) • q i (x + 2 * Real.pi) + u • q' i (x + 2 * Real.pi) = _
    rw [h.periodic i x, h'.periodic i x]
  · have e : contactIncrement ((1 - u) • q i a + u • q' i a) ((1 - u) • q i b + u • q' i b) =
        (1 - u) * contactIncrement (q i a) (q i b) + u * contactIncrement (q' i a) (q' i b) := by
      simp only [contactIncrement, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases hfix i a b hg with he | he <;> rw [he] <;> ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (h.rate i a b hg) (sub_nonneg.2 hu.2)
    have h2 := mul_le_mul_of_nonneg_left (h'.rate i a b hg) hu.1
    linarith
  · have e : (1 - u) • q i b + u • q' i b - ((1 - u) • q i a + u • q' i a) =
        (1 - u) • (q i b - q i a) + u • (q' i b - q' i a) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
    have h1 := mul_le_mul_of_nonneg_left (h.speed i a b hg) (sub_nonneg.2 hu.2)
    have h2 := mul_le_mul_of_nonneg_left (h'.speed i a b hg) hu.1
    linarith

/-- **More break points.**  A family of transverse polygonal paths with more break points keeps
its bounds and the sense of rotation of its edges. -/
theorem subdivide (h : IsTransPath B γ μ C q) {B' : Fin n → Set ℝ} {γ' : ℝ}
    (hB' : ∀ i, IsBreakSet (B' i) γ') (hsub : ∀ i, B i ⊆ B' i) :
    IsTransPath B' γ' μ C q ∧ ∀ i x y, IsGap (B' i) x y → ∃ a b, IsGap (B i) a b ∧ a ≤ x ∧ y ≤ b ∧
      cross2 (q i x) (q i y) = (y - x) / (b - a) * cross2 (q i a) (q i b) := by
  have hgap : ∀ i x y, IsGap (B' i) x y → ∃ a b, IsGap (B i) a b ∧ a ≤ x ∧ y ≤ b :=
    fun i x y hg => (h.breaks i).exists_gap_of_inter_eq_empty
      (Set.eq_empty_of_subset_empty (hg.2.2.2 ▸ Set.inter_subset_inter_right _ (hsub i)))
  refine ⟨⟨h.rate_pos, h.speed_pos, hB', fun i => (h.pl i).superset (hsub i) (hB' i).gap,
    h.periodic, fun i x y hxy => ?_, fun i x y hxy => ?_⟩, fun i x y hxy => ?_⟩
  all_goals
    obtain ⟨a, b, hg, hax, hyb⟩ := hgap i x y hxy
    have hlt := hxy.2.2.1
    have hx : x ∈ Set.Icc a b := ⟨hax, by linarith⟩
    have hy : y ∈ Set.Icc a b := ⟨by linarith, hyb⟩
    have hd := sub_pos.2 hg.2.2.1
    have hfrac : 0 ≤ (y - x) / (b - a) := div_nonneg (by linarith) hd.le
  · rw [h.contactIncrement_of_gap hg hx hy]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.rate i a b hg) hfrac)
    field_simp
  · rw [h.norm_sub_of_gap hg hx hy hlt.le]
    refine (mul_le_mul_of_nonneg_left (h.speed i a b hg) hfrac).trans_eq ?_
    field_simp
  · exact ⟨a, b, hg, hax, hyb, h.cross2_of_gap hg hx hy⟩

/-- A family of transverse polygonal paths takes different values on two consecutive edges,
except at equal parameters. -/
theorem ne_of_two_gaps (h : IsTransPath B γ μ C q) {i : Fin n} {a m b : ℝ}
    (hg₁ : IsGap (B i) a m) (hg₂ : IsGap (B i) m b) {x y : ℝ} (hax : a ≤ x) (hxy : x < y)
    (hyb : y ≤ b) : q i x ≠ q i y := by
  intro heq
  have p1 : 0 < contactIncrement (q i a) (q i m) :=
    lt_of_lt_of_le (mul_pos h.rate_pos (sub_pos.2 hg₁.2.2.1)) (h.rate i a m hg₁)
  have p2 : 0 < contactIncrement (q i m) (q i b) :=
    lt_of_lt_of_le (mul_pos h.rate_pos (sub_pos.2 hg₂.2.2.1)) (h.rate i m b hg₂)
  have e1 : inner ℝ (q i m - q i a) (contactDir (q i m)) = contactIncrement (q i a) (q i m) := by
    rw [inner_contactDir, contactIncrement, cross2]
    simp only [PiLp.sub_apply]
    ring
  have e2 := inner_sub_contactDir (q i m) (q i b)
  have left : ∀ s t, a ≤ s → s < t → t ≤ m →
      0 < inner ℝ (q i t - q i s) (contactDir (q i m)) := by
    intro s t has hst htm
    rw [(h.pl i).chord hg₁.2.2.1 hg₁.2.2.2 has hst.le htm, real_inner_smul_left, e1]
    exact mul_pos (div_pos (sub_pos.2 hst) (sub_pos.2 hg₁.2.2.1)) p1
  have right : ∀ s t, m ≤ s → s < t → t ≤ b →
      0 < inner ℝ (q i t - q i s) (contactDir (q i m)) := by
    intro s t hms hst htb
    rw [(h.pl i).chord hg₂.2.2.1 hg₂.2.2.2 hms hst.le htb, real_inner_smul_left, e2]
    exact mul_pos (div_pos (sub_pos.2 hst) (sub_pos.2 hg₂.2.2.1)) p2
  have hz : inner ℝ (q i y - q i x) (contactDir (q i m)) = 0 := by
    rw [heq, sub_self, inner_zero_left]
  rcases le_or_gt y m with hym | hmy
  · exact (left x y hax hxy hym).ne' hz
  rcases le_or_gt m x with hmx | hxm
  · exact (right x y hmx hxy hyb).ne' hz
  have := left x m hax hxm le_rfl
  have := right m y le_rfl hmy hyb
  rw [show q i y - q i x = (q i y - q i m) + (q i m - q i x) by abel, inner_add_left] at hz
  linarith

end IsTransPath

end Knot
