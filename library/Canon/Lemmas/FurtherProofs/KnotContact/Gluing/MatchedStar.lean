/-
The motions of the maps near a building of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMotion

/-!
# Motions near a building

The motions of a map near a building of framed discs are those of the upper disc and, at the scales
of the lower discs, theirs.  With small parameters they carry the punctures of the map to those of a
disc near the building.

## Main definitions

* `KnotContact.Gluing.starParameters`: the parameters, from those of the discs.
* `KnotContact.Gluing.starMark`: the punctures.
* `KnotContact.Gluing.IsSmallStar`: small scales and parameters.
* `KnotContact.Gluing.IsStarMotion`: parameters that carry punctures to punctures.
-/

open Set Filter Topology Metric Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Cylinders Target)

variable {ι : Type} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {δ r C : ℝ} {lam : ι → ℝ} {T : Target}
  {u : ℂ → Phase} {θ : Fin k × Fin 2 ⊕ Unit → ℝ} {θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ} {z : ℂ}

/-- The parameters of a motion near a building, from those of the motions of its discs. -/
def starParameters (δ : ℝ) (lam : ι → ℝ) (θ : Fin k × Fin 2 ⊕ Unit → ℝ)
    (θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ) : StarParameter k k' → ℝ :=
  Sum.elim θ fun x => (lam x.1 ^ δ)⁻¹ * θ' x.1 x.2

theorem rpow_mul_starParameters (hl : ∀ i, 0 < lam i) (i : ι) :
    (fun j => lam i ^ δ * starParameters δ lam θ θ' (.inr ⟨i, j⟩)) = θ' i := by
  ext j
  exact mul_inv_cancel_left₀ (Real.rpow_pos_of_pos (hl i) δ).ne' _

/-- The lower discs of a building are put in at small scales, and the parameters of their motions
are small. -/
structure IsSmallStar (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k)
    (r C : ℝ) (lam : ι → ℝ) (θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ) : Prop where
  isSpread : D.IsSpread
  isSpread_lower : ∀ i, (E i).IsSpread
  isNest : IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C
  radius_pos : 0 < r ∧ 4 * r ≤ D.radius
  scale_pos : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r
  isSmall : ∀ i, (E i).openPiece.motion.IsSmall (θ' i)
  moved_le : ∀ i ζ, lam i * ‖(E i).openPiece.motion.map (θ' i) ζ - ζ‖ ≤ r

theorem IsSmallStar.size_mul_le (h : IsSmallStar D E p r C lam θ') (i : ι) : C * lam i ≤ r := by
  linarith [h.radius_pos.1, (h.scale_pos i).2]

variable [Fintype ι] [DecidableEq ι]

theorem starPiece_part_apply (hl : ∀ i, 0 < lam i) (z : ℂ) :
    (starPiece D E p δ lam T u).motion.part z (starParameters δ lam θ θ') =
      D.closedPiece.motion.part z θ +
        ∑ i, (E i).openPiece.motion.part ((z - D.point (p i)) / lam i) (θ' i) := by
  refine (Motion.glue_part_apply _ _).trans ?_
  simp only [rpow_mul_starParameters hl]
  rfl

namespace IsSmallStar

variable (h : IsSmallStar D E p r C lam θ')
include h

/-- The motions away from the lower discs. -/
theorem map_of_le (hz : ∀ i, C * lam i ≤ ‖z - D.point (p i)‖) :
    (starPiece D E p δ lam T u).motion.map (starParameters δ lam θ θ') z =
      D.closedPiece.motion.map θ z :=
  h.isNest.map_glue_of_le (fun i => (h.scale_pos i).1) (fun i => by
    rw [rpow_mul_starParameters fun i => (h.scale_pos i).1]
    exact h.isSmall i) hz

/-- The motions near a lower disc. -/
theorem map_of_norm_le {i : ι} (hz : ‖z - D.point (p i)‖ ≤ r) :
    (starPiece D E p δ lam T u).motion.map (starParameters δ lam θ θ') z =
      D.point (p i) + D.radius * θ (.inl (p i, 0)) + (1 + θ (.inl (p i, 1))) * (lam i *
        (E i).openPiece.motion.map (θ' i) ((z - D.point (p i)) / lam i)) := by
  have hl := (h.scale_pos i).1
  have hr := h.radius_pos
  have hn : lam i * ‖(z - D.point (p i)) / lam i‖ = ‖z - D.point (p i)‖ := by
    rw [norm_div, Complex.norm_of_nonneg hl.le, mul_div_cancel₀ _ hl.ne']
  have h1 := h.isNest.map_glue_of_mul_le (δ := δ) (T := T) (u := u) hr.1 h.scale_pos
    (q := starParameters δ lam θ θ') (fun i => by
      rw [rpow_mul_starParameters fun i => (h.scale_pos i).1]
      exact h.isSmall i) (hn.trans_le hz)
  rw [rpow_mul_starParameters fun i => (h.scale_pos i).1,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hl.ne'), add_sub_cancel] at h1
  refine h1.trans ((MarkedDisc.closedPiece_map_eq (j := p i) h.isSpread θ ?_).trans ?_)
  · have h2 := norm_le_norm_sub_add ((E i).openPiece.motion.map (θ' i)
      ((z - D.point (p i)) / lam i)) ((z - D.point (p i)) / lam i)
    have h3 := mul_le_mul_of_nonneg_left h2 hl.le
    rw [mul_add, hn] at h3
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le]
    linarith [h.moved_le i ((z - D.point (p i)) / lam i)]
  · rw [add_sub_cancel_left]

end IsSmallStar

/-- Parameters of motions that carry the punctures of maps near a building to those of discs near
it, if these have the coordinates `(z - q m (p i)) / t m (p i)` near the lower discs. -/
structure IsStarMotion (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k)
    (lam : ℕ → ι → ℝ) (a : ℕ → StarIndex p k' → ℝ) (q t : ℕ → Fin k → ℝ)
    (θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ) (θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ) : Prop where
  tendsto : Tendsto θ atTop (𝓝 0)
  tendsto_lower : ∀ i, Tendsto (θ' i) atTop (𝓝 0)
  shift : ∀ m j, D.radius * θ m (.inl (j, 0)) = q m j - D.point j
  dilation : ∀ m i, 1 + θ m (.inl (p i, 1)) = t m (p i) / lam m i
  shift_lower : ∀ i m l, (E i).radius * θ' i m (l, 0) =
    (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) - (E i).point l

variable {ν : Type} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {N : Phase → Phase}
  {δ₀ : ℝ} {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}
  {a : ℕ → StarIndex p k' → ℝ} {q t : ℕ → Fin k → ℝ} {θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ}
  {θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ} {s : ℕ → ℝ}

/-- The parts of the motions tend to zero. -/
theorem IsStar.eventually_norm_part_le (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (hθ : IsStarMotion D E p (fun m => M.scale (s m)) a q t θ θ') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, (∀ i z, ‖(E i).openPiece.motion.part z (θ' i m)‖ ≤ η) ∧ ∀ z,
      ‖(starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))).motion.part z
        (starParameters δ (M.scale (s m)) (θ m) fun i => θ' i m)‖ ≤ η := by
  obtain ⟨_, C, _, hF⟩ := h.isFramed
  choose _ C' _ hF' using h.isFramed_lower
  have h1 : Tendsto (fun m => C * ‖θ m‖ + ∑ i, C' i * ‖θ' i m‖) atTop (𝓝 0) := by
    simpa using (hθ.tendsto.norm.const_mul C).add
      (tendsto_finsetSum Finset.univ fun i _ => (hθ.tendsto_lower i).norm.const_mul (C' i))
  have hC (i : ι) (m : ℕ) : 0 ≤ C' i * ‖θ' i m‖ :=
    mul_nonneg ((norm_nonneg _).trans ((hF' i).norm_part_le 0)) (norm_nonneg _)
  have hC0 (m : ℕ) : 0 ≤ C * ‖θ m‖ :=
    mul_nonneg ((norm_nonneg _).trans (hF.norm_part_le 0)) (norm_nonneg _)
  filter_upwards [h1.eventually_le_const hη] with m hm
  have h2 (i : ι) (z : ℂ) : ‖(E i).openPiece.motion.part z (θ' i m)‖ ≤ C' i * ‖θ' i m‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((hF' i).norm_part_le z) _
  refine ⟨fun i z => (h2 i z).trans (le_trans ?_ hm), fun z => ?_⟩
  · exact (Finset.single_le_sum (f := fun i => C' i * ‖θ' i m‖) (fun i _ => hC i m)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hC0 m))
  · rw [starPiece_part_apply (M.scale_pos (s m))]
    exact (norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hF.norm_part_le z) _)
      (norm_sum_le_of_le _ fun i _ => h2 i _)).trans hm

/-- For large indices the scales and the parameters are small. -/
theorem IsStar.eventually_isSmallStar (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T) (hs : Tendsto s atTop atTop)
    (hθ : IsStarMotion D E p (fun m => M.scale (s m)) a q t θ θ') :
    ∀ᶠ m in atTop, IsSmallStar D E p M.radius M.size (M.scale (s m)) fun i => θ' i m := by
  have h1 (i : ι) : Tendsto (fun m => M.scale (s m) i) atTop (𝓝 0) := (M.tendsto_scale i).comp hs
  have h2 : ∀ᶠ m in atTop, ∀ i, 2 * (M.size * M.scale (s m) i) ≤ M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_le_const M.radius_pos.1
      (by simpa using ((h1 i).const_mul M.size).const_mul 2)
  have h3 : ∀ᶠ m in atTop, ∀ i,
      M.scale (s m) i * (2 * (E i).radius * ∑ j, |θ' i m j|) ≤ M.radius := by
    refine eventually_all.2 fun i => Tendsto.eventually_le_const M.radius_pos.1 ?_
    have h4 : Tendsto (fun m => ∑ j, |θ' i m j|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_pi_nhds.1 (hθ.tendsto_lower i) j).abs
    simpa using (h1 i).mul (h4.const_mul (2 * (E i).radius))
  filter_upwards [h2, h3, h.eventually_norm_part_le M hθ (by norm_num : (0 : ℝ) < 1 / 4)]
    with m hm hm' hm''
  exact ⟨h.isSpread.1, fun i => (h.isSpread_lower i).1, M.isNest, M.radius_pos,
    fun i => ⟨M.scale_pos (s m) i, hm i⟩, hm''.1, fun i ζ => (mul_le_mul_of_nonneg_left
      (norm_endMotion_map_sub_le (h.isSpread_lower i).1.radius_pos _ ζ)
        (M.scale_pos (s m) i).le).trans (hm' i)⟩

section Marks

variable {a : ℕ → StarIndex p k' → ℝ} {q t : ℕ → Fin k → ℝ} {θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ}
  {θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ} {T : Target} {lam : ℕ → ι → ℝ} {m : ℕ} {i : ι}

/-- The punctures of maps near a building. -/
def starMark (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k)
    (lam : ι → ℝ) : StarIndex p k' → ℝ :=
  Sum.elim (fun j => D.point j) fun x => D.point (p x.1) + lam x.1 * (E x.1).point x.2

theorem ofReal_mem_marks_starPiece (hb : Function.Injective D.point) {lam : ι → ℝ}
    (hl : ∀ i, 0 < lam i) {b : ℝ} : (b : ℂ) ∈ (starPiece D E p δ lam T u).marks ↔
      ∃ j, starMark D E p lam j = b := by
  have hm {k n : ℕ} {D : MarkedDisc k n} {b : ℝ} (hbD : (b : ℂ) ∈ D.marks) :
      ∃ j, D.point j = b := by
    obtain h | ⟨j, h⟩ := MarkedDisc.im_neg_or_eq_of_mem_marks hbD
    · exact absurd h (by simp)
    · exact ⟨j, (Complex.ofReal_injective h).symm⟩
  refine Piece.mem_marks_glue.trans ⟨?_, ?_⟩
  · rintro (⟨hbD, hbp⟩ | ⟨i, hbi⟩)
    · obtain ⟨j, rfl⟩ := hm hbD
      exact ⟨.inl ⟨j, fun ⟨i, hi⟩ => hbp i (by rw [hi])⟩, rfl⟩
    · obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 hbi
      obtain h | ⟨l, rfl⟩ := MarkedDisc.im_neg_or_eq_of_mem_marks hy
      · have h1 := congrArg Complex.im hyb
        simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at h1
        exact absurd h1 (mul_neg_of_pos_of_neg (hl i) h).ne
      · refine ⟨.inr ⟨i, l⟩, Complex.ofReal_injective (Eq.trans ?_ hyb)⟩
        simp [starMark, add_comm]
  · rintro ⟨j | ⟨i, l⟩, rfl⟩
    · exact .inl ⟨MarkedDisc.point_mem_marks _, fun i hi =>
        j.2 ⟨i, (hb (Complex.ofReal_injective hi)).symm⟩⟩
    · exact .inr ⟨i, Finset.mem_image.2 ⟨(E i).point l, MarkedDisc.point_mem_marks l, by
        simp [starMark, add_comm]⟩⟩

namespace IsStarMotion

variable (hθ : IsStarMotion D E p lam a q t θ θ')
  (h : IsSmallStar D E p r C (lam m) fun i => θ' i m)
include hθ h

/-- The motions near a lower disc are its motions, in its coordinates. -/
theorem map_of_norm_le (hz : ‖z - D.point (p i)‖ ≤ r) :
    (starPiece D E p δ (lam m) T u).motion.map (starParameters δ (lam m) (θ m) fun i => θ' i m) z =
      q m (p i) + t m (p i) *
        (E i).openPiece.motion.map (θ' i m) ((z - D.point (p i)) / lam m i) := by
  have hl := Complex.ofReal_ne_zero.2 (h.scale_pos i).1.ne'
  have h1 : (1 + θ m (.inl (p i, 1)) : ℂ) = t m (p i) / lam m i := by
    exact_mod_cast hθ.dilation m i
  rw [h.map_of_norm_le hz, h1, ← Complex.ofReal_mul, hθ.shift, Complex.ofReal_sub, add_sub_cancel,
    ← mul_assoc, div_mul_cancel₀ _ hl]

/-- The motions near the punctures of the lower discs. -/
theorem map_of_norm_sub_le {l : Fin (k' i)}
    (hz : ‖(z - D.point (p i)) / lam m i - (E i).point l‖ ≤ (E i).radius)
    (hzr : ‖z - D.point (p i)‖ ≤ r) :
    (starPiece D E p δ (lam m) T u).motion.map (starParameters δ (lam m) (θ m) fun i => θ' i m) z =
      q m (p i) + t m (p i) * (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) +
        (1 + θ' i m (l, 1) : ℝ) * ((z - D.point (p i)) / lam m i - (E i).point l)) := by
  rw [hθ.map_of_norm_le h hzr, MarkedDisc.openPiece_map_eq (h.isSpread_lower i) _ hz,
    ← Complex.ofReal_mul, hθ.shift_lower, Complex.ofReal_sub, add_sub_cancel]
  push_cast
  rfl

/-- The motions carry punctures to punctures. -/
theorem map_starMark (hb : Function.Injective D.point) (ht : ∀ i, 0 < t m (p i))
    (hq : ∀ j : {j // j ∉ range p}, q m j = a m (.inl j)) (j : StarIndex p k') :
    (starPiece D E p δ (lam m) T u).motion.map (starParameters δ (lam m) (θ m) fun i => θ' i m)
      (starMark D E p (lam m) j) = a m j := by
  obtain j | ⟨i, l⟩ := j
  · have h1 : starMark D E p (lam m) (.inl j) = D.point j := rfl
    rw [h1, h.map_of_le fun i => ?_, MarkedDisc.closedPiece_map_eq (j := j) h.isSpread _ (by
      rw [sub_self, norm_zero]
      exact h.isSpread.radius_pos.le), sub_self, mul_zero, add_zero, ← Complex.ofReal_mul, hθ.shift,
      Complex.ofReal_sub, add_sub_cancel, hq]
    have h2 := h.isNest.apart i (D.point j) (MarkedDisc.point_mem_marks _) fun h3 =>
      j.2 ⟨i, (hb (Complex.ofReal_injective h3)).symm⟩
    linarith [h.size_mul_le i, h.radius_pos.1]
  · have hl := (h.scale_pos i).1
    have h1 : (starMark D E p (lam m) (.inr ⟨i, l⟩) : ℂ) =
        D.point (p i) + lam m i * (E i).point l := by
      simp [starMark]
    have h2 : ((D.point (p i) + lam m i * (E i).point l - D.point (p i)) / lam m i : ℂ) =
        (E i).point l := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]
    have h3 := h.isNest.norm_le_marks i _ (MarkedDisc.point_mem_marks l)
    rw [h1, hθ.map_of_norm_sub_le h (l := l) (by
      rw [h2, sub_self, norm_zero]
      exact (h.isSpread_lower i).radius_pos.le) (by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_comm]
        exact (mul_le_mul_of_nonneg_right h3 hl.le).trans (h.size_mul_le i)), h2, sub_self,
      mul_zero, add_zero, ← Complex.ofReal_mul, mul_div_cancel₀ _ (ht i).ne', Complex.ofReal_sub,
      add_sub_cancel]

end IsStarMotion

end Marks

section Rates

variable {T : Target} {lam cc : ι → ℝ} {θ : Fin k × Fin 2 ⊕ Unit → ℝ}
  {θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ} {v u : ℂ → Phase} {Λ η : ℝ} {f : ℂ → ℝ} {g : ℂ → ℂ}

/-- At the punctures of the upper disc where nothing hangs a glued map and its motions are those of
the upper disc. -/
theorem IsSmallStar.isBigO_jetDist (h : IsSmallStar D E p r C lam θ')
    (hv : IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) lam cc r C
      Λ η δ T v) (hb : Function.Injective D.point) {j : Fin k} (hj : j ∉ range p)
    (hg : ∀ y : ℂ, ‖y - D.point j‖ ≤ D.radius → D.closedPiece.motion.map θ y = g y)
    (hf : (fun z : ℂ => jetDist ‖z - D.point j‖ D.map (fun y => u (g y)) z)
      =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] f) :
    (fun z : ℂ => jetDist ‖z - D.point j‖ v (fun y =>
      u ((starPiece D E p δ lam T v).motion.map (starParameters δ lam θ θ') y)) z)
      =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] f := by
  have hr := h.radius_pos
  have h1 : ∀ y ∈ ball (D.point j : ℂ) r, ∀ i, r ≤ ‖y - D.point (p i)‖ := fun y hy i => by
    have h2 := h.isNest.apart i (D.point j) (MarkedDisc.point_mem_marks j) fun h3 =>
      hj ⟨i, (hb (Complex.ofReal_injective h3)).symm⟩
    have h3 := _root_.norm_sub_le (y - D.point (p i) : ℂ) (y - D.point j)
    rw [sub_sub_sub_cancel_left] at h3
    linarith [mem_ball_iff_norm.1 hy]
  refine hf.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hr.1)] with z hz hzr
  refine jetDist_congr hz.1 ?_ ?_ <;>
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzr)] with y hy
  · rw [h.map_of_le fun i => (h.size_mul_le i).trans (h1 y hy i),
      hg y (by linarith [mem_ball_iff_norm.1 hy])]
  · exact (hv.eq_outer y (h1 y hy)).symm

/-- The same at infinity. -/
theorem IsSmallStar.isBigO_jetDist_top (h : IsSmallStar D E p r C lam θ')
    (hv : IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) lam cc r C
      Λ η δ T v)
    (hg : ∀ y : ℂ, 2 * D.radius⁻¹ ≤ ‖y‖ → D.closedPiece.motion.map θ y = g y)
    (hf : (fun z : ℂ => jetDist ‖z‖ D.map (fun y => u (g y)) z) =O[cobounded ℂ ⊓ 𝓟 upperHalf] f) :
    (fun z : ℂ => jetDist ‖z‖ v (fun y =>
      u ((starPiece D E p δ lam T v).motion.map (starParameters δ lam θ θ') y)) z)
      =O[cobounded ℂ ⊓ 𝓟 upperHalf] f := by
  have h1 : ∀ᶠ z : ℂ in cobounded ℂ, ∀ i, r < ‖z - D.point (p i)‖ := eventually_all.2 fun i =>
    (tendsto_norm_cobounded_atTop.comp
      (tendsto_sub_const_cobounded (D.point (p i) : ℂ))).eventually_gt_atTop r
  refine hf.congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
    Eventually.filter_mono inf_le_left (h1.and
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 * D.radius⁻¹)))] with z hz hzr
  have h2 : ∀ᶠ y : ℂ in 𝓝 z, (∀ i, r < ‖y - D.point (p i)‖) ∧ 2 * D.radius⁻¹ < ‖y‖ :=
    (eventually_all.2 fun i => (by fun_prop : Continuous fun y : ℂ =>
      ‖y - D.point (p i)‖).continuousAt.eventually_const_lt (hzr.1 i)).and
        (continuous_norm.continuousAt.eventually_const_lt hzr.2)
  refine jetDist_congr hz ?_ ?_ <;> filter_upwards [nhdsWithin_le_nhds h2] with y hy
  · rw [h.map_of_le fun i => (h.size_mul_le i).trans (hy.1 i).le, hg y hy.2.le]
  · exact (hv.eq_outer y fun i => (hy.1 i).le).symm

end Rates

omit [Fintype ι] [DecidableEq ι] in
/-- The punctures of the lower discs lie within the distance at which their motions end. -/
theorem IsStar.norm_point_lt (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hn : IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C) (i : ι)
    (l : Fin (k' i)) : ‖((E i).point l : ℂ)‖ < C := by
  obtain ⟨_, C', _, hF⟩ := h.isFramed_lower i
  have hEs := (h.isSpread_lower i).1
  have hC' := (norm_nonneg _).trans (hF.norm_part_le 0)
  have hε : 0 < 1 / (4 * (C' + 1)) := by positivity
  by_contra h0
  have h1 := hn.map_eq i (Pi.single (l, 0) (1 / (4 * (C' + 1)))) (fun z => by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hF.norm_part_le z) _).trans ?_
    rw [Pi.norm_single, Real.norm_of_nonneg hε.le, mul_one_div, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    linarith) _ (not_lt.1 h0)
  rw [MarkedDisc.openPiece_map_eq (j := l) hEs _ (by
    rw [sub_self, norm_zero]
    exact hEs.radius_pos.le), sub_self, mul_zero, add_zero, Pi.single_eq_same, add_eq_left,
    ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h1
  exact (mul_pos hEs.radius_pos hε).ne' h1

end KnotContact.Gluing
