/-
Bending the clockwise edges of a transverse polygon to their right.
-/
import Canon.Lemmas.Knot.Transverse.ContactBounds
import Canon.Lemmas.Knot.Transverse.NearClass
import Canon.Lemmas.Knot.Filling.Basic

/-!
# Bends

The three steps of Bennequin's braiding replace clockwise edges from `A` to `E` by edges through
a point `D` on their right, at a height between those of `A` and `E`.

* `Knot.IsBendVertex δ A E D`: such a point, where a new clockwise edge turns by less than the
  slope `δ` from the old one.
* `Knot.bendPoint`: a point next to an end of the edge, moved a little to the right and
  counterclockwise, and `Knot.eventually_isBendVertex_left`, `Knot.eventually_isBendVertex_right`.
* `Knot.IsBend B B' δ q q'`: the family `q'` bends each clockwise edge of `q` once.
* `Knot.mixPath q q' θ`: combinations with a weight that is constant on each edge of `q`, and
  `Knot.IsTransPath.mixture`: they are transverse polygons with the common bounds.
-/

open PolyLink Filter Topology

noncomputable section

namespace Knot

/-! ### One edge -/

/-- `D` is on the right of the edge from `A` to `E`, at a height between theirs, the two new edges
are not radial, and a clockwise one turns by less than the slope `δ` from the old edge. -/
structure IsBendVertex (δ : ℝ) (A E D : R3) : Prop where
  /-- The point is on the right. -/
  area : area2 A E D < 0
  /-- The point is above the start. -/
  lt_apex : A 2 < D 2
  /-- The point is below the end. -/
  apex_lt : D 2 < E 2
  /-- The first new edge is not radial. -/
  ne_left : cross2 A D ≠ 0
  /-- The second new edge is not radial. -/
  ne_right : cross2 D E ≠ 0
  /-- A clockwise first new edge turns little. -/
  turn_left : cross2 A D < 0 → -area2 A E D < δ * Filling.along A E A D
  /-- A clockwise second new edge turns little. -/
  turn_right : cross2 D E < 0 → -area2 A E D < δ * Filling.along A E D E

/-- The slope against the radius with which `bendPoint` moves. -/
def bendSlope (A E P : R3) : ℝ :=
  (|(E 0 - A 0) * P 0 + (E 1 - A 1) * P 1| + 1) / -cross2 A E

/-- The point at the height `h` next to the vertical line through `P`, moved by `e` times
`σ` times the quarter turn of `P` and `bendSlope A E P` times the way to the axis. -/
def bendPoint (A E P : R3) (σ h e : ℝ) : R3 :=
  !₂[P 0 - e * (σ * P 1 + bendSlope A E P * P 0), P 1 + e * (σ * P 0 - bendSlope A E P * P 1), h]

@[simp] theorem bendPoint_apply_two (A E P : R3) (σ h e : ℝ) : bendPoint A E P σ h e 2 = h := by
  simp [bendPoint]

/-- Without a move `bendPoint` is on the vertical line through `P`. -/
theorem bendPoint_zero (A E P : R3) (σ h : ℝ) : bendPoint A E P σ h 0 = !₂[P 0, P 1, h] := by
  simp [bendPoint]

/-- The bend depends continuously on the move. -/
theorem continuous_bendPoint (A E P : R3) (σ h : ℝ) : Continuous (bendPoint A E P σ h) := by
  unfold bendPoint
  fun_prop

/-- A quantity that is negative at `e = 0` and depends continuously on the bend is negative for
small bends. -/
theorem eventually_bendPoint_neg {A E P : R3} {σ h : ℝ} {f : R3 → ℝ} (hf : Continuous f)
    (h0 : f !₂[P 0, P 1, h] < 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), f (bendPoint A E P σ h e) < 0 :=
  ((hf.comp (continuous_bendPoint A E P σ h)).continuousAt.eventually_lt continuousAt_const
    (by simpa [bendPoint_zero] using h0)).filter_mono nhdsWithin_le_nhds

/-- The squared length of the projection of a clockwise edge is positive. -/
theorem along_self_pos {A E : R3} (hc : cross2 A E < 0) : 0 < Filling.along A E A E := by
  refine (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).lt_of_ne fun h0 => hc.ne ?_
  obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h0.symm
  rw [mul_self_eq_zero, sub_eq_zero] at e0 e1
  simp [cross2, e0, e1, mul_comm]

/-- **A bend next to the start** makes the first new edge counterclockwise and the second one
clockwise and nearly parallel to the old edge. -/
theorem eventually_isBendVertex_left {A E : R3} {h δ : ℝ} (hc : cross2 A E < 0) (h1 : A 2 < h)
    (h2 : h < E 2) (hδ : 0 < δ) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsBendVertex δ A E (bendPoint A E A 1 h e) ∧ 0 < cross2 A (bendPoint A E A 1 h e) ∧
        cross2 (bendPoint A E A 1 h e) E < 0 := by
  have hv0 : area2 A E !₂[A 0, A 1, h] = 0 := by simp [area2]
  have ev1 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => cross2 D E) (by unfold cross2; fun_prop) (by simpa [cross2] using hc)
  have ev2 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => -area2 A E D - δ * Filling.along A E D E)
    (by unfold area2 Filling.along; fun_prop) (by
      rw [hv0]
      have e : Filling.along A E !₂[A 0, A 1, h] E = Filling.along A E A E := by
        simp [Filling.along]
      rw [e]
      linarith [mul_pos hδ (along_self_pos hc)])
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with e g1 g2 (g0 : (0 : ℝ) < e)
  have hl : cross2 A (bendPoint A E A 1 h e) = e * (A 0 ^ 2 + A 1 ^ 2) := by
    simp [cross2, bendPoint]
    ring
  have hA : 0 < A 0 ^ 2 + A 1 ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h0 => hc.ne ?_
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
    simp [cross2, sq_eq_zero_iff.1 e0, sq_eq_zero_iff.1 e1]
  have hpos : 0 < cross2 A (bendPoint A E A 1 h e) := hl ▸ mul_pos g0 hA
  refine ⟨⟨?_, by simpa, by simpa, hpos.ne', g1.ne, fun hneg => absurd hneg hpos.le.not_gt,
    fun _ => by linarith⟩, hpos, g1⟩
  set d := (E 0 - A 0) * A 0 + (E 1 - A 1) * A 1 with hd
  have hΛ : bendSlope A E A * cross2 A E = -(|d| + 1) := by
    rw [bendSlope, ← hd, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    ring
  have ha : area2 A E (bendPoint A E A 1 h e) = e * (d + bendSlope A E A * cross2 A E) := by
    simp [area2, bendPoint, cross2, hd]
    ring
  rw [ha, hΛ]
  exact mul_neg_of_pos_of_neg g0 (by linarith [le_abs_self d])

/-- **A bend next to the end** makes the second new edge counterclockwise and the first one
clockwise and nearly parallel to the old edge. -/
theorem eventually_isBendVertex_right {A E : R3} {h δ : ℝ} (hc : cross2 A E < 0) (h1 : A 2 < h)
    (h2 : h < E 2) (hδ : 0 < δ) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsBendVertex δ A E (bendPoint A E E (-1) h e) ∧ cross2 A (bendPoint A E E (-1) h e) < 0 ∧
        0 < cross2 (bendPoint A E E (-1) h e) E := by
  have hv0 : area2 A E !₂[E 0, E 1, h] = 0 := by
    simp [area2]
    ring
  have ev1 := eventually_bendPoint_neg (A := A) (E := E) (P := E) (σ := -1) (h := h)
    (f := fun D => cross2 A D) (by unfold cross2; fun_prop) (by simpa [cross2] using hc)
  have ev2 := eventually_bendPoint_neg (A := A) (E := E) (P := E) (σ := -1) (h := h)
    (f := fun D => -area2 A E D - δ * Filling.along A E A D)
    (by unfold area2 Filling.along; fun_prop) (by
      rw [hv0]
      have e : Filling.along A E A !₂[E 0, E 1, h] = Filling.along A E A E := by
        simp [Filling.along]
      rw [e]
      linarith [mul_pos hδ (along_self_pos hc)])
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with e g1 g2 (g0 : (0 : ℝ) < e)
  have hl : cross2 (bendPoint A E E (-1) h e) E = e * (E 0 ^ 2 + E 1 ^ 2) := by
    simp [cross2, bendPoint]
    ring
  have hE : 0 < E 0 ^ 2 + E 1 ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h0 => hc.ne ?_
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
    simp [cross2, sq_eq_zero_iff.1 e0, sq_eq_zero_iff.1 e1]
  have hpos : 0 < cross2 (bendPoint A E E (-1) h e) E := hl ▸ mul_pos g0 hE
  refine ⟨⟨?_, by simpa, by simpa, g1.ne, hpos.ne', fun _ => by linarith,
    fun hneg => absurd hneg hpos.le.not_gt⟩, g1, hpos⟩
  set d := (E 0 - A 0) * E 0 + (E 1 - A 1) * E 1 with hd
  have hΛ : bendSlope A E E * cross2 A E = -(|d| + 1) := by
    rw [bendSlope, ← hd, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    ring
  have ha : area2 A E (bendPoint A E E (-1) h e) = e * (-d + bendSlope A E E * cross2 A E) := by
    simp [area2, bendPoint, cross2, hd]
    ring
  rw [ha, hΛ]
  exact mul_neg_of_pos_of_neg g0 (by linarith [neg_le_abs d])

/-! ### Families -/

variable {n : ℕ}

/-- The family `q'` agrees with `q` at the break points of `B`, keeps the edges that are not
clockwise, and replaces each clockwise edge by the edges through one bend vertex. -/
structure IsBend (B B' : Fin n → Set ℝ) (δ : ℝ) (q q' : Fin n → ℝ → R3) : Prop where
  /-- The old break points stay. -/
  subset : ∀ i, B i ⊆ B' i
  /-- The old vertices stay. -/
  eq : ∀ i, ∀ x ∈ B i, q' i x = q i x
  /-- The edges that are not clockwise stay. -/
  keep : ∀ i a b, IsGap (B i) a b → ¬cross2 (q i a) (q i b) < 0 → ∀ x ∈ B' i,
    x ∈ Set.Icc a b → q' i x = q i x
  /-- Each clockwise edge gets one bend vertex. -/
  bend : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
    ∃ m, IsGap (B' i) a m ∧ IsGap (B' i) m b ∧ IsBendVertex δ (q i a) (q i b) (q' i m)

/-- The combinations of `q` and `q'` with the weights `θ`. -/
def mixPath (q q' : Fin n → ℝ → R3) (θ : Fin n → ℝ → ℝ) : Fin n → ℝ → R3 :=
  fun i t => q i t + θ i t • (q' i t - q i t)

/-- Periodic weights between `0` and `1` that are constant from one point of `B` to the next. -/
structure IsWeight (B : Fin n → Set ℝ) (θ : Fin n → ℝ → ℝ) : Prop where
  /-- The weights are between `0` and `1`. -/
  mem : ∀ i t, θ i t ∈ Set.Icc (0 : ℝ) 1
  /-- The weights are periodic. -/
  periodic : ∀ i, Function.Periodic (θ i) (2 * Real.pi)
  /-- The weights are constant on each gap. -/
  const : ∀ i a b, IsGap (B i) a b → ∀ t ∈ Set.Ico a b, θ i t = θ i a

/-- All combinations with such weights are injective. -/
def MixInjective (B : Fin n → Set ℝ) (q q' : Fin n → ℝ → R3) : Prop :=
  ∀ θ, IsWeight B θ → ∀ i j s t, mixPath q q' θ i s = mixPath q q' θ j t →
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- A constant weight. -/
theorem isWeight_const (B : Fin n → Set ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsWeight B fun _ _ => u :=
  ⟨fun _ _ => hu, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The weights form a compact space. -/
theorem isCompact_setOf_isWeight (B : Fin n → Set ℝ) :
    IsCompact {θ : Fin n → ℝ → ℝ | IsWeight B θ} := by
  have e : {θ : Fin n → ℝ → ℝ | IsWeight B θ} =
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩
        ((⋂ (i) (t : ℝ), {θ : Fin n → ℝ → ℝ | θ i (t + 2 * Real.pi) = θ i t}) ∩
          ⋂ (i) (a) (b) (_ : IsGap (B i) a b) (t) (_ : t ∈ Set.Ico a b),
            {θ : Fin n → ℝ → ℝ | θ i t = θ i a}) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.mem, h.periodic, h.const⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    ((isClosed_iInter fun i => isClosed_iInter fun t =>
        isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_eq (by fun_prop) (by fun_prop)))

/-- With the weight `1` the combination is the second family. -/
theorem mixPath_one (q q' : Fin n → ℝ → R3) : mixPath q q' (fun _ _ => 1) = q' := by
  funext i t
  simp [mixPath]

/-- If all combinations are injective, so is the second family. -/
theorem MixInjective.injective {B : Fin n → Set ℝ} {q q' : Fin n → ℝ → R3}
    (h : MixInjective B q q') :
    ∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t he =>
  h _ (isWeight_const B ⟨zero_le_one, le_rfl⟩) i j s t (by rwa [mixPath_one])

/-- A combination stays as close to a point as both families. -/
theorem norm_mixPath_sub_le {q q' : Fin n → ℝ → R3} {θ : Fin n → ℝ → ℝ} {i : Fin n} {t T : ℝ}
    {X : R3} (hθ : θ i t ∈ Set.Icc (0 : ℝ) 1) (h : ‖q i t - X‖ ≤ T) (h' : ‖q' i t - X‖ ≤ T) :
    ‖mixPath q q' θ i t - X‖ ≤ T := by
  have e : mixPath q q' θ i t - X = (1 - θ i t) • (q i t - X) + θ i t • (q' i t - X) := by
    simp only [mixPath]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hθ.2), mul_le_mul_of_nonneg_left h' hθ.1]

/-- Combinations depend continuously on the weight and the parameter. -/
theorem continuous_mixPath {B : Fin n → Set ℝ} {γ : ℝ} (hB : ∀ i, IsBreakSet (B i) γ)
    {q q' : Fin n → ℝ → R3} (hq : ∀ i, Continuous (q i)) (hq' : ∀ i, Continuous (q' i))
    (heq : ∀ i, ∀ x ∈ B i, q' i x = q i x) (i : Fin n) :
    Continuous fun x : {θ : Fin n → ℝ → ℝ | IsWeight B θ} × ℝ => mixPath q q' x.1.1 i x.2 := by
  set d : {θ : Fin n → ℝ → ℝ | IsWeight B θ} × ℝ → R3 := fun x => q' i x.2 - q i x.2
  have hd : Continuous d := ((hq' i).comp continuous_snd).sub ((hq i).comp continuous_snd)
  refine ((hq i).comp continuous_snd).add (continuous_iff_continuousAt.2 fun x₀ => ?_)
  obtain ⟨a, b, hg, hat, htb⟩ := (hB i).exists_gap x₀.2
  rcases hat.eq_or_lt with ha | ha
  · -- at a break point the difference vanishes
    have h0 : d x₀ = 0 := by simp [d, ← ha, heq i a hg.1]
    show Tendsto _ _ (𝓝 (x₀.1.1 i x₀.2 • d x₀))
    rw [h0, smul_zero]
    refine squeeze_zero_norm (fun x => ?_) (by simpa [h0] using (hd.tendsto x₀).norm)
    rw [norm_smul, Real.norm_of_nonneg (x.1.2.mem i x.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (x.1.2.mem i x.2).2
  · -- inside a gap the weight is that of its first point
    have hc : Continuous fun x : {θ : Fin n → ℝ → ℝ | IsWeight B θ} × ℝ => x.1.1 i a • d x :=
      ((((continuous_apply a).comp (continuous_apply i)).comp continuous_subtype_val).comp
        continuous_fst).smul hd
    refine hc.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha htb)] with x hx
    rw [x.1.2.const i a b hg x.2 ⟨hx.1.le, hx.2⟩]

/-- **Mixtures.**  Combinations of two families with common bounds, which agree at the points of
`B` and share an end on every edge, are transverse polygons with these bounds. -/
theorem IsTransPath.mixture {B B' : Fin n → Set ℝ} {γ γ' μ C : ℝ} {q q' : Fin n → ℝ → R3}
    (h : IsTransPath B' γ' μ C q) (h' : IsTransPath B' γ' μ C q')
    (hB : ∀ i, IsBreakSet (B i) γ) (hsub : ∀ i, B i ⊆ B' i)
    (heq : ∀ i, ∀ x ∈ B i, q' i x = q i x)
    (hfix : ∀ i x y, IsGap (B' i) x y → q' i x = q i x ∨ q' i y = q i y) {θ : Fin n → ℝ → ℝ}
    (hθ : IsWeight B θ) : IsTransPath B' γ' μ C (mixPath q q' θ) := by
  -- on a gap the combination has one weight
  have key : ∀ i x y, IsGap (B' i) x y → ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc x y,
      mixPath q q' θ i t = (1 - u) • q i t + u • q' i t := by
    intro i x y hxy
    obtain ⟨a, b, hg, hax, hyb⟩ := (hB i).exists_gap_of_inter_eq_empty
      (Set.eq_empty_of_subset_empty (hxy.2.2.2 ▸ Set.inter_subset_inter_right _ (hsub i)))
    refine ⟨θ i a, hθ.mem i a, fun t ht => ?_⟩
    rcases (ht.2.trans hyb).eq_or_lt with rfl | htb
    · simp only [mixPath, heq i _ hg.2.1]
      module
    · simp only [mixPath, hθ.const i a b hg t ⟨hax.trans ht.1, htb⟩]
      module
  refine ⟨h.rate_pos, h.speed_pos, h.breaks, fun i => (h.breaks i).isPLPath_of_gaps ?_,
    fun i t => ?_, fun i x y hxy => ?_, fun i x y hxy => ?_⟩
  · intro x y hxy t ht
    obtain ⟨u, hu, he⟩ := key i x y hxy
    rw [he t ht, he x ⟨le_rfl, hxy.2.2.1.le⟩, he y ⟨hxy.2.2.1.le, le_rfl⟩]
    exact (h.combination h' hfix hu).apply_of_gap hxy ht
  · simp only [mixPath, h.periodic i t, h'.periodic i t, hθ.periodic i t]
  all_goals
    obtain ⟨u, hu, he⟩ := key i x y hxy
    rw [he x ⟨le_rfl, hxy.2.2.1.le⟩, he y ⟨hxy.2.2.1.le, le_rfl⟩]
  · exact (h.combination h' hfix hu).rate i x y hxy
  · exact (h.combination h' hfix hu).speed i x y hxy

namespace IsBend

variable {B B' : Fin n → Set ℝ} {γ γ' δ μ C : ℝ} {q q' : Fin n → ℝ → R3}

/-- The gaps of a bent family. -/
theorem gap_cases (hb : IsBend B B' δ q q') (hB : ∀ i, IsBreakSet (B i) γ) {i : Fin n} {x y : ℝ}
    (hxy : IsGap (B' i) x y) :
    ∃ a b, IsGap (B i) a b ∧ a ≤ x ∧ y ≤ b ∧
      ((¬cross2 (q i a) (q i b) < 0 ∧ q' i x = q i x ∧ q' i y = q i y) ∨
        (cross2 (q i a) (q i b) < 0 ∧ ∃ m, IsGap (B' i) a m ∧ IsGap (B' i) m b ∧
          IsBendVertex δ (q i a) (q i b) (q' i m) ∧ ((x = a ∧ y = m) ∨ (x = m ∧ y = b)))) := by
  obtain ⟨a, b, hg, hax, hyb⟩ := (hB i).exists_gap_of_inter_eq_empty
    (Set.eq_empty_of_subset_empty (hxy.2.2.2 ▸ Set.inter_subset_inter_right _ (hb.subset i)))
  refine ⟨a, b, hg, hax, hyb, ?_⟩
  have hlt := hxy.2.2.1
  by_cases hc : cross2 (q i a) (q i b) < 0
  swap
  · exact Or.inl ⟨hc, hb.keep i a b hg hc x hxy.1 ⟨hax, by linarith⟩,
      hb.keep i a b hg hc y hxy.2.1 ⟨by linarith, hyb⟩⟩
  obtain ⟨m, h1, h2, hv⟩ := hb.bend i a b hg hc
  refine Or.inr ⟨hc, m, h1, h2, hv, ?_⟩
  rcases lt_trichotomy ((x + y) / 2) m with hm | hm | hm
  · exact Or.inl (hxy.eq_of_mem_Ioo h1 ⟨by linarith, by linarith⟩ ⟨by linarith, hm⟩)
  · exact (hxy.notMem h1.2.1 (by linarith) (by linarith)).elim
  · exact Or.inr (hxy.eq_of_mem_Ioo h2 ⟨by linarith, by linarith⟩ ⟨hm, by linarith⟩)

/-- No edge of a bent family is radial if none of the old one is. -/
theorem cross2_ne (hb : IsBend B B' δ q q') (h : IsTransPath B γ μ C q)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) {i : Fin n} {x y : ℝ}
    (hxy : IsGap (B' i) x y) : cross2 (q' i x) (q' i y) ≠ 0 := by
  obtain ⟨a, b, hg, hax, hyb, hcase⟩ := hb.gap_cases h.breaks hxy
  have hlt := hxy.2.2.1
  rcases hcase with ⟨-, ex, ey⟩ | ⟨-, m, -, -, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [ex, ey, h.cross2_of_gap hg ⟨hax, by linarith⟩ ⟨by linarith, hyb⟩]
    exact mul_ne_zero (div_pos (sub_pos.2 hlt) (sub_pos.2 hg.2.2.1)).ne' (hne i a b hg)
  · rw [hb.eq i _ hg.1]
    exact hv.ne_left
  · rw [hb.eq i _ hg.2.1]
    exact hv.ne_right

/-- **Mixtures.**  The combinations of two families with common bounds, one a bend of the other,
are transverse polygons with these bounds. -/
theorem mixture (hb : IsBend B B' δ q q') (hB : ∀ i, IsBreakSet (B i) γ)
    (h : IsTransPath B' γ' μ C q) (h' : IsTransPath B' γ' μ C q') {θ : Fin n → ℝ → ℝ}
    (hθ : IsWeight B θ) : IsTransPath B' γ' μ C (mixPath q q' θ) := by
  have hfix : ∀ i x y, IsGap (B' i) x y → q' i x = q i x ∨ q' i y = q i y := fun i x y hxy => by
    obtain ⟨a, b, hg, -, -, hcase⟩ := hb.gap_cases hB hxy
    rcases hcase with ⟨-, ex, -⟩ | ⟨-, m, -, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ex
    · exact Or.inl (hb.eq i _ hg.1)
    · exact Or.inr (hb.eq i _ hg.2.1)
  exact h.mixture h' hB hb.subset hb.eq hfix hθ

/-- **Close bends have injective mixtures.**  If two families with common bounds, one a bend of
the other, are close to a far separated one, all mixtures are injective. -/
theorem mixInjective_of_close (hb : IsBend B B' δ q q') (hB : ∀ i, IsBreakSet (B i) γ)
    (h : IsTransPath B' γ' μ C q) (h' : IsTransPath B' γ' μ C q') {B₀ : Fin n → Set ℝ} {γ₀ c T : ℝ}
    {r : Fin n → ℝ → R3} (hr : IsTransPath B₀ γ₀ μ C r) (hfar : FarSep r (μ / (8 * C ^ 2)) c)
    (hT : T < c / 2) (hq : ∀ i t, ‖q i t - r i t‖ ≤ T) (hq' : ∀ i t, ‖q' i t - r i t‖ ≤ T) :
    MixInjective B q q' := fun _ hθ =>
  hr.injective_of_close (hb.mixture hB h h' hθ) hfar fun i t =>
    (norm_mixPath_sub_le (hθ.mem i t) (hq i t) (hq' i t)).trans_lt hT

end IsBend

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- A property of the ends and the length of an edge that holds eventually for each edge holds
eventually for all edges at once. -/
theorem eventually_forall_gap (h : IsTransPath B γ μ C q) {X : Type*} {l : Filter X}
    {P : R3 → R3 → ℝ → X → Prop}
    (hP : ∀ i a b, IsGap (B i) a b → ∀ᶠ x in l, P (q i a) (q i b) (b - a) x) :
    ∀ᶠ x in l, ∀ i a b, IsGap (B i) a b → P (q i a) (q i b) (b - a) x := by
  refine eventually_all.2 fun i => ?_
  have h1 := ((h.breaks i).finite_gaps.eventually_all (l := l)
    (p := fun p x => P (q i p.1) (q i p.2) (p.2 - p.1) x)).2 fun p hp => hP i p.1 p.2 hp.1
  filter_upwards [h1] with x hx a b hg
  obtain ⟨k, hk, hk'⟩ := (h.breaks i).exists_shift_mem hg
  have h2 := hx (a + k * (2 * Real.pi), b + k * (2 * Real.pi)) ⟨hk, hk'⟩
  simp only [(h.periodic i).int_mul k _] at h2
  rwa [show b + k * (2 * Real.pi) - (a + k * (2 * Real.pi)) = b - a by ring] at h2

end IsTransPath

end Knot
