/-
A complete hyperbolic 3-manifold with a cusp has volume at least `π / 32`: the inequality of
Shimizu and Leutbecher and a horoball that the group moves off itself.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.MoebiusHeight

/-!
# The volume of a cusp is at least `π / 32`

Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates, and let `Γ` contain a parabolic element,
say the translation `τ : (z, t) ↦ (z + w, t)` with `w ≠ 0`, after a conjugation. This file proves
that a region of hyperbolic volume `π / 32` is moved off itself by every nontrivial element of
`Γ`, so that the quotient has volume at least `π / 32`.

* `Hyperbolic.lower_left_eq_zero_or_one_le_norm_mul`: the inequality of Shimizu and Leutbecher.
  If `Γ` contains the Möbius transformation of a matrix `M` with lower left entry `c`, then
  `c = 0` or `|c w| ≥ 1`. Otherwise the matrices `M₀ = M`, `Mₙ₊₁ = Mₙ T Mₙ⁻¹`, where `T` is the
  matrix of `τ`, have bounded entries and pairwise different lower left entries `cₙ`, with
  `cₙ₊₁ w = -(cₙ w)²`, so that infinitely many elements of `Γ` move the point `(0, 1)` by a
  bounded distance. `Hyperbolic.lower_left_eq_zero_or_one_le_norm_mul_of_mul_reflection` is the
  same inequality for the isometries that reverse the orientation.
* `Hyperbolic.exists_shortest_translation`: `Γ` contains a shortest nontrivial translation, by
  `w₀`.
* `Hyperbolic.smul_t_lt_or_exists_affine`: an element of `Γ` maps the horoball above the height
  `|w₀|` below that height, or fixes the point at infinity.
* `Hyperbolic.norm_eq_one_of_affine`, `Hyperbolic.half_norm_le_norm_apply_z_sub`: an element of
  `Γ` that fixes the point at infinity preserves heights, and if it is not the identity it moves
  every complex coordinate by at least `|w₀| / 2`.
* `Hyperbolic.exists_measurableSet_volume_eq_of_translation_mem`,
  `Hyperbolic.exists_measurableSet_volume_eq_of_conj_translation_mem`: the region above the height
  `|w₀|` over the disc of radius `|w₀| / 4`, of hyperbolic volume `π / 32`, is disjoint from its
  images under the nontrivial elements of `Γ`.
* `Hyperbolic.CompleteStructure.le_volume_of_conj_translation_mem`: a complete hyperbolic
  structure whose group contains a parabolic isometry has volume at least `π / 32`.

The constant `π / 32` is not optimal.
-/

open Complex ComplexConjugate MeasureTheory Metric Set Matrix
open scoped ENNReal

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-! ### Conjugates of a translation -/

/-- The matrix of the translation `z ↦ z + w`. -/
def translationMatrix (w : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `translationMatrix w` acts as the horizontal translation by `w`. -/
theorem moebius_translationMatrix (w : ℂ) : moebius (translationMatrix w) = translation w :=
  moebius_translation w

/-- Translations compose by adding. -/
theorem translationMatrix_add_eq_mul (v w : ℂ) :
    translationMatrix (v + w) = translationMatrix v * translationMatrix w :=
  Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    show (!![1, v + w; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = !![1, v; 0, 1] * !![1, w; 0, 1]
    rw [Matrix.mul_fin_two]
    simp [add_comm])

/-- The translation by zero is the identity. -/
theorem translationMatrix_zero_eq : translationMatrix 0 = 1 :=
  Subtype.ext (by simp [translationMatrix, ← Matrix.one_fin_two])

/-- The entries of the conjugate `A T A⁻¹` of the matrix `T` of the translation by `w` by a
matrix `A` with first column `(a, c)`: it is `!![1 - a c w, a² w; -c² w, 1 + a c w]`. -/
theorem conj_translationMatrix_apply (A : SpecialLinearGroup (Fin 2) ℂ) (w : ℂ) :
    (A * translationMatrix w * A⁻¹) 0 0 = 1 - A 0 0 * A 1 0 * w ∧
      (A * translationMatrix w * A⁻¹) 0 1 = A 0 0 ^ 2 * w ∧
      (A * translationMatrix w * A⁻¹) 1 0 = -(A 1 0 ^ 2 * w) ∧
      (A * translationMatrix w * A⁻¹) 1 1 = 1 + A 0 0 * A 1 0 * w := by
  have hdet := Geodesic.det_eq A
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = !![A 0 0, A 0 1; A 1 0, A 1 1] :=
    Matrix.eta_fin_two _
  have h : ((A * translationMatrix w * A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      !![A 0 0, A 0 1; A 1 0, A 1 1] * !![1, w; 0, 1] * !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two, ← hA]
    rfl
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h
  rw [h]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hdet
  · ring
  · ring
  · linear_combination hdet

/-! ### The inequality of Shimizu and Leutbecher -/

/-- The sequence of Shimizu and Leutbecher: a matrix `M`, then the conjugates of the matrix `T`
of the translation by `w` by the previous matrix, `A ↦ A T A⁻¹`. -/
def shimizuSeq (M : SpecialLinearGroup (Fin 2) ℂ) (w : ℂ) : ℕ → SpecialLinearGroup (Fin 2) ℂ
  | 0 => M
  | n + 1 => shimizuSeq M w n * translationMatrix w * (shimizuSeq M w n)⁻¹

/-- The points that a matrix of `SL(2, ℂ)` moves the base point `(0, 1)` to lie at a distance
from it at most half the sum of the squared absolute values of the entries. -/
theorem dist_basePoint_smul_le (g : SpecialLinearGroup (Fin 2) ℂ) :
    dist basePoint (g • basePoint) ≤
      (normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1)) / 2 := by
  rw [normSq_entries_eq, mul_div_cancel_left₀ _ two_ne_zero]
  exact (Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le

/-- **The inequality of Shimizu and Leutbecher.** Let `Γ` be a group of isometries of hyperbolic
3-space such that every closed ball meets only finitely many of its translates. If `Γ` contains
the translation by `w ≠ 0` and the Möbius transformation of a matrix with lower left entry `c`,
then `c = 0` or `|c w| ≥ 1`. -/
theorem lower_left_eq_zero_or_one_le_norm_mul {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {w : ℂ} (hw0 : w ≠ 0) (hw : translation w ∈ Γ) {M : SpecialLinearGroup (Fin 2) ℂ}
    (hM : moebius M ∈ Γ) : M 1 0 = 0 ∨ 1 ≤ ‖M 1 0 * w‖ := by
  by_contra hcon
  rw [not_or, not_le] at hcon
  obtain ⟨hc, hlt⟩ := hcon
  set A := shimizuSeq M w with hA
  set σ : ℝ := ‖M 1 0 * w‖ with hσ
  have hσ0 : 0 < σ := norm_pos_iff.2 (mul_ne_zero hc hw0)
  set K : ℝ := max ‖M 0 0‖ (1 / (1 - σ)) with hK
  have hK1 : 1 / (1 - σ) ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le (one_div_pos.2 (by linarith)) hK1
  have hKσ : 1 + K * σ ≤ K := by
    rw [div_le_iff₀ (by linarith)] at hK1
    linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsucc : ∀ n, A (n + 1) = A n * translationMatrix w * (A n)⁻¹ := fun n => rfl
  -- the matrices of the sequence give elements of the group
  have hmem : ∀ n, moebius (A n) ∈ Γ := by
    intro n
    induction n with
    | zero => exact hM
    | succ n ih =>
      rw [hsucc, map_mul, map_mul, map_inv, moebius_translationMatrix]
      exact Γ.mul_mem (Γ.mul_mem ih hw) (Γ.inv_mem ih)
  -- the lower left entries shrink
  have hsq : ∀ n, ‖A (n + 1) 1 0 * w‖ = ‖A n 1 0 * w‖ ^ 2 := by
    intro n
    rw [hsucc, (conj_translationMatrix_apply (A n) w).2.2.1, norm_mul, norm_neg, norm_mul,
      norm_pow, norm_mul]
    ring
  have hbd : ∀ n, ‖A n 0 0‖ ≤ K ∧ ‖A n 1 0 * w‖ ≤ σ ∧ 0 < ‖A n 1 0 * w‖ := by
    intro n
    induction n with
    | zero => exact ⟨le_max_left _ _, le_refl _, hσ0⟩
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc, (conj_translationMatrix_apply (A n) w).1]
        calc ‖1 - A n 0 0 * A n 1 0 * w‖ ≤ ‖(1 : ℂ)‖ + ‖A n 0 0 * A n 1 0 * w‖ := norm_sub_le _ _
          _ = 1 + ‖A n 0 0‖ * ‖A n 1 0 * w‖ := by rw [norm_one, mul_assoc, norm_mul]
          _ ≤ 1 + K * σ := by gcongr
          _ ≤ K := hKσ
      · rw [hsq]
        nlinarith
      · rw [hsq]
        positivity
  have hanti : StrictAnti fun n => ‖A n 1 0 * w‖ := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    obtain ⟨-, h2, h3⟩ := hbd n
    rw [hsq]
    nlinarith
  -- so the isometries of the sequence are pairwise distinct
  have hinj : Function.Injective fun n => moebius (A (n + 1)) := by
    intro m n hmn
    have h1 : ∀ p : UpperHalfSpace, A (m + 1) • p = A (n + 1) • p := fun p =>
      DFunLike.congr_fun hmn p
    have h2 : ‖A (m + 1) 1 0 * w‖ = ‖A (n + 1) 1 0 * w‖ := by
      rcases eq_or_eq_neg_of_forall_smul_eq _ _ h1 with h | h
      · rw [h]
      · rw [h, Matrix.neg_apply, neg_mul, norm_neg]
    exact Nat.succ_injective (hanti.injective h2)
  -- and all of them move the base point by a bounded distance
  set C : ℝ := (K ^ 2 + (K ^ 2 * ‖w‖) ^ 2 + (1 / ‖w‖) ^ 2 + K ^ 2) / 2 with hC
  have hdist : ∀ n, dist basePoint (A (n + 1) • basePoint) ≤ C := by
    intro n
    refine (dist_basePoint_smul_le _).trans ?_
    obtain ⟨h1, h2, h3⟩ := hbd n
    obtain ⟨h1', h2', h3'⟩ := hbd (n + 1)
    have e00 : ‖A (n + 1) 0 0‖ ≤ K := h1'
    have e01 : ‖A (n + 1) 0 1‖ ≤ K ^ 2 * ‖w‖ := by
      rw [hsucc, (conj_translationMatrix_apply (A n) w).2.1, norm_mul, norm_pow]
      gcongr
    have e10 : ‖A (n + 1) 1 0‖ ≤ 1 / ‖w‖ := by
      rw [le_div_iff₀ hwn, ← norm_mul]
      linarith
    have e11 : ‖A (n + 1) 1 1‖ ≤ K := by
      rw [hsucc, (conj_translationMatrix_apply (A n) w).2.2.2]
      calc ‖1 + A n 0 0 * A n 1 0 * w‖ ≤ ‖(1 : ℂ)‖ + ‖A n 0 0 * A n 1 0 * w‖ := norm_add_le _ _
        _ = 1 + ‖A n 0 0‖ * ‖A n 1 0 * w‖ := by rw [norm_one, mul_assoc, norm_mul]
        _ ≤ 1 + K * σ := by gcongr
        _ ≤ K := hKσ
    rw [hC, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    gcongr
  have hC0 : 0 ≤ C := dist_nonneg.trans (hdist 0)
  refine (Set.infinite_range_of_injective hinj) ((hpd basePoint C).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨hmem (n + 1), A (n + 1) • basePoint, ⟨basePoint, mem_closedBall_self hC0, rfl⟩, ?_⟩
  rw [mem_closedBall, dist_comm]
  exact hdist n

/-- The reflection `(z, t) ↦ (conj z, t)` conjugates the translation by `w` to the translation by
`conj w`. -/
theorem reflection_mul_translation_mul_reflection (w : ℂ) :
    reflection * translation w * reflection = translation (conj w) :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext
    (by simp only [IsometryEquiv.mul_apply, reflection_apply_z, translation_apply_z, map_add,
      Complex.conj_conj]) rfl

/-- The inequality of Shimizu and Leutbecher for the isometries that reverse the orientation: if
the group contains the translation by `w ≠ 0` and the composite of the reflection
`(z, t) ↦ (conj z, t)` with the Möbius transformation of a matrix with lower left entry `c`, then
`c = 0` or `|c w| ≥ 1`. -/
theorem lower_left_eq_zero_or_one_le_norm_mul_of_mul_reflection
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {w : ℂ} (hw0 : w ≠ 0) (hw : translation w ∈ Γ) {M : SpecialLinearGroup (Fin 2) ℂ}
    (hM : moebius M * reflection ∈ Γ) : M 1 0 = 0 ∨ 1 ≤ ‖M 1 0 * w‖ := by
  have hinv : (moebius M * reflection)⁻¹ = reflection * (moebius M)⁻¹ := by
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right reflection_mul_reflection]
  have h1 : moebius (M * translationMatrix (conj w) * M⁻¹) ∈ Γ := by
    have h2 := Γ.mul_mem (Γ.mul_mem hM hw) (Γ.inv_mem hM)
    have h3 : moebius M * reflection * translation w * (moebius M * reflection)⁻¹ =
        moebius (M * translationMatrix (conj w) * M⁻¹) := by
      rw [hinv, map_mul, map_mul, map_inv, moebius_translationMatrix,
        ← reflection_mul_translation_mul_reflection]
      simp only [mul_assoc]
    rwa [h3] at h2
  rcases lower_left_eq_zero_or_one_le_norm_mul hpd hw0 hw h1 with h | h
  · left
    rw [(conj_translationMatrix_apply M (conj w)).2.2.1, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · exact absurd ((map_eq_zero _).1 h) hw0
  · right
    rw [(conj_translationMatrix_apply M (conj w)).2.2.1, norm_mul, norm_neg, norm_mul, norm_pow,
      Complex.norm_conj] at h
    rw [norm_mul]
    have h0 : 0 ≤ ‖M 1 0‖ * ‖w‖ := by positivity
    nlinarith

/-! ### Heights -/

/-- A matrix of `SL(2, ℂ)` with lower left entry `c`, where `|c w| ≥ 1`, maps the horoball of the
points above the height `|w|` below that height. -/
theorem smul_t_lt_of_one_le_norm_mul {M : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : 1 ≤ ‖M 1 0 * w‖) {p : UpperHalfSpace} (hp : ‖w‖ < p.t) : (M • p).t < ‖w‖ := by
  rw [norm_mul] at h
  have hc : 0 < ‖M 1 0‖ := by
    by_contra h0
    have : ‖M 1 0‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, zero_mul] at h
    linarith
  have hw : 0 < ‖w‖ := by
    by_contra h0
    have : ‖w‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at h
    linarith
  have hpt := p.t_pos
  have hnn := Complex.normSq_nonneg (M 1 0 * p.z + M 1 1)
  have h1 : 0 < ‖M 1 0‖ ^ 2 * p.t ^ 2 := by positivity
  rw [smul_t_eq, Complex.normSq_eq_norm_sq (M 1 0), div_lt_iff₀ (by linarith)]
  have h2 : 1 ≤ (‖M 1 0‖ * ‖w‖) ^ 2 := one_le_pow₀ h
  have h3 : ‖w‖ * p.t < p.t ^ 2 := by nlinarith
  have h4 : p.t ≤ ‖w‖ * (‖M 1 0‖ ^ 2 * (‖w‖ * p.t)) := by nlinarith
  have h5 : ‖w‖ * (‖M 1 0‖ ^ 2 * (‖w‖ * p.t)) < ‖w‖ * (‖M 1 0‖ ^ 2 * p.t ^ 2) := by
    have : 0 < ‖w‖ * ‖M 1 0‖ ^ 2 := by positivity
    nlinarith
  nlinarith

/-! ### The shortest translation -/

/-- The translations by distinct complex numbers are distinct. -/
theorem translation_injective : Function.Injective translation := fun u v h => by
  have h1 := congrArg UpperHalfSpace.z (DFunLike.congr_fun h basePoint)
  simpa using h1

/-- A group of isometries of hyperbolic 3-space such that every closed ball meets only finitely
many of its translates, and that contains a nontrivial translation, contains a shortest nontrivial
translation. -/
theorem exists_shortest_translation {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {w : ℂ} (hw0 : w ≠ 0) (hw : translation w ∈ Γ) :
    ∃ w₀ : ℂ, w₀ ≠ 0 ∧ translation w₀ ∈ Γ ∧
      ∀ u : ℂ, u ≠ 0 → translation u ∈ Γ → ‖w₀‖ ≤ ‖u‖ := by
  set R : ℝ := (2 + ‖w‖ ^ 2) / 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hfin : {u : ℂ | u ≠ 0 ∧ translation u ∈ Γ ∧ ‖u‖ ≤ ‖w‖}.Finite := by
    refine ((hpd basePoint R).preimage translation_injective.injOn).subset ?_
    rintro u ⟨-, hu, hle⟩
    refine ⟨hu, translation u basePoint, ⟨basePoint, mem_closedBall_self hR0, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_comm, ← moebius_translationMatrix]
    refine (dist_basePoint_smul_le (translationMatrix u)).trans ?_
    have e : normSq (translationMatrix u 0 0) + normSq (translationMatrix u 0 1) +
        normSq (translationMatrix u 1 0) + normSq (translationMatrix u 1 1) = 2 + ‖u‖ ^ 2 := by
      simp [translationMatrix, Complex.normSq_eq_norm_sq]
      ring
    rw [e, hR]
    gcongr
  obtain ⟨w₀, ⟨h1, h2, -⟩, hmin⟩ := Set.exists_min_image _ (fun u : ℂ => ‖u‖) hfin
    ⟨w, hw0, hw, le_refl _⟩
  refine ⟨w₀, h1, h2, fun u hu0 hu => ?_⟩
  rcases le_or_gt ‖u‖ ‖w‖ with h | h
  · exact hmin u ⟨hu0, hu, h⟩
  · exact (hmin w ⟨hw0, hw, le_refl _⟩).trans h.le

/-! ### The isometries that fix the point at infinity -/

/-- An isometry that acts on the complex coordinate by `z ↦ α L z + β`, for an `ℝ`-linear
isometry `L` of the plane, and multiplies heights by `|α|`, conjugates the translation by `u` to
the translation by `α L u`. -/
theorem mul_translation_mul_inv_of_affine {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {L : ℂ ≃ₗᵢ[ℝ] ℂ} {α β : ℂ} (hz : ∀ p, (g p).z = α * L p.z + β)
    (ht : ∀ p, (g p).t = ‖α‖ * p.t) (u : ℂ) :
    g * translation u * g⁻¹ = translation (α * L u) := by
  refine IsometryEquiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ := g.surjective p
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [hz, translation_apply_z, translation_apply_z, hz, map_add]
    ring
  · rw [ht, translation_apply_t, translation_apply_t, ht]

/-- In a group with a shortest nontrivial translation, an isometry that acts on the complex
coordinate by `z ↦ α L z + β`, for an `ℝ`-linear isometry `L` of the plane, and multiplies
heights by `|α|`, has `|α| = 1`: it preserves heights. -/
theorem norm_eq_one_of_affine {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) (hw₀Γ : translation w₀ ∈ Γ)
    (hmin : ∀ u : ℂ, u ≠ 0 → translation u ∈ Γ → ‖w₀‖ ≤ ‖u‖)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ Γ) {L : ℂ ≃ₗᵢ[ℝ] ℂ} {α β : ℂ} (hα : α ≠ 0)
    (hz : ∀ p, (g p).z = α * L p.z + β) (ht : ∀ p, (g p).t = ‖α‖ * p.t) : ‖α‖ = 1 := by
  have hwn : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  refine le_antisymm ?_ ?_
  · have h1 := mul_translation_mul_inv_of_affine hz ht (L.symm (w₀ / α))
    rw [L.apply_symm_apply, mul_div_cancel₀ _ hα] at h1
    have h2 : translation (L.symm (w₀ / α)) ∈ Γ := by
      have e : translation (L.symm (w₀ / α)) = g⁻¹ * translation w₀ * g := by
        rw [← h1]
        group
      rw [e]
      exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hw₀Γ) hg
    have h3 : L.symm (w₀ / α) ≠ 0 := by
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      exact div_ne_zero hw₀ hα
    have h4 := hmin _ h3 h2
    rw [LinearIsometryEquiv.norm_map, norm_div, le_div_iff₀ hαn] at h4
    nlinarith
  · have h1 := mul_translation_mul_inv_of_affine hz ht w₀
    have h2 : translation (α * L w₀) ∈ Γ :=
      h1 ▸ Γ.mul_mem (Γ.mul_mem hg hw₀Γ) (Γ.inv_mem hg)
    have h3 : α * L w₀ ≠ 0 :=
      mul_ne_zero hα (by rwa [Ne, LinearIsometryEquiv.map_eq_zero_iff])
    have h4 := hmin _ h3 h2
    rw [norm_mul, LinearIsometryEquiv.norm_map] at h4
    nlinarith

/-- In a group that acts freely and has a shortest nontrivial translation, by `w₀`, a nontrivial
isometry that preserves heights and acts on the complex coordinate by `z ↦ α z + β` or by
`z ↦ α conj z + β`, where `|α| = 1`, moves every complex coordinate by at least `|w₀| / 2`: it is
a translation, or its square is one. -/
theorem half_norm_le_norm_apply_z_sub {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1) {w₀ : ℂ}
    (hmin : ∀ u : ℂ, u ≠ 0 → translation u ∈ Γ → ‖w₀‖ ≤ ‖u‖)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ Γ) (hg1 : g ≠ 1) {L : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hL : L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = conjLIE) {α β : ℂ} (hα : ‖α‖ = 1)
    (hz : ∀ p, (g p).z = α * L p.z + β) (ht : ∀ p, (g p).t = p.t) (p : UpperHalfSpace) :
    ‖w₀‖ / 2 ≤ ‖(g p).z - p.z‖ := by
  have hnofix : ∀ z : ℂ, α * L z + β ≠ z := fun z hfix =>
    hg1 (hfree g hg (UpperHalfSpace.mk z 1 one_pos)
      (UpperHalfSpace.ext (by rw [hz]; exact hfix) (ht _)))
  rcases hL with rfl | rfl
  · simp only [LinearIsometryEquiv.coe_refl, id] at hz hnofix
    have hα1 : α = 1 := by
      by_contra h
      have h1 : (1 - α) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      refine hnofix (β / (1 - α)) ?_
      field_simp
      ring
    have hβ : β ≠ 0 := fun h => hnofix 0 (by rw [h]; ring)
    have hgT : g = translation β := IsometryEquiv.ext fun q => UpperHalfSpace.ext
      (by rw [hz, translation_apply_z, hα1, one_mul]) (by rw [ht, translation_apply_t])
    have h1 := hmin β hβ (hgT ▸ hg)
    have h2 : (g p).z - p.z = β := by
      rw [hz, hα1]
      ring
    rw [h2]
    linarith [norm_nonneg w₀]
  · simp only [conjLIE_apply] at hz hnofix
    have hαα : α * conj α = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
      norm_num
    have hl : α * conj β + β ≠ 0 := by
      intro h
      refine hnofix (β / 2) ?_
      rw [map_div₀, Complex.conj_ofNat]
      linear_combination h / 2
    have hgg : g * g = translation (α * conj β + β) := IsometryEquiv.ext fun q =>
      UpperHalfSpace.ext
        (by
          rw [IsometryEquiv.mul_apply, hz, hz, translation_apply_z, map_add, map_mul,
            Complex.conj_conj]
          linear_combination q.z * hαα)
        (by rw [IsometryEquiv.mul_apply, ht, ht, translation_apply_t])
    have h1 := hmin _ hl (hgg ▸ Γ.mul_mem hg hg)
    have h2 : (g (g p)).z - p.z = α * conj β + β := by
      have h := congrArg UpperHalfSpace.z (DFunLike.congr_fun hgg p)
      rw [IsometryEquiv.mul_apply, translation_apply_z] at h
      rw [h]
      ring
    have h3 : ‖(g (g p)).z - (g p).z‖ = ‖(g p).z - p.z‖ := by
      have e : (g (g p)).z - (g p).z = α * conj ((g p).z - p.z) := by
        rw [hz (g p), map_sub]
        nth_rewrite 2 [hz p]
        ring
      rw [e, norm_mul, hα, one_mul, Complex.norm_conj]
    have h4 : ‖α * conj β + β‖ ≤ ‖(g (g p)).z - (g p).z‖ + ‖(g p).z - p.z‖ := by
      rw [← h2]
      have e : (g (g p)).z - p.z = ((g (g p)).z - (g p).z) + ((g p).z - p.z) := by ring
      rw [e]
      exact norm_add_le _ _
    linarith

/-- **Isometries and a cusp.** Let `Γ` be a group of isometries of hyperbolic 3-space such that
every closed ball meets only finitely many of its translates, and let `Γ` contain the translation
by `w₀ ≠ 0`. Every element of `Γ` either maps the horoball of the points above the height `|w₀|`
below that height, or fixes the point at infinity: it acts on the complex coordinate by
`z ↦ α z + β` or by `z ↦ α conj z + β`, and multiplies heights by `|α|`. -/
theorem smul_t_lt_or_exists_affine {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hw₀Γ : translation w₀ ∈ Γ)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ Γ) :
    (∀ p : UpperHalfSpace, ‖w₀‖ < p.t → (g p).t < ‖w₀‖) ∨
      ∃ (L : ℂ ≃ₗᵢ[ℝ] ℂ) (α β : ℂ), (L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = conjLIE) ∧ α ≠ 0 ∧
        (∀ p, (g p).z = α * L p.z + β) ∧ ∀ p, (g p).t = ‖α‖ * p.t := by
  have haff : ∀ M : SpecialLinearGroup (Fin 2) ℂ, M 1 0 = 0 →
      M 0 0 ^ 2 ≠ 0 ∧ Complex.normSq (M 0 0) = ‖M 0 0 ^ 2‖ := fun M hc => by
    have h1 := diag_mul_eq_one_of_lower_left_eq_zero M hc
    refine ⟨pow_ne_zero 2 fun h0 => ?_, by rw [norm_pow, Complex.normSq_eq_norm_sq]⟩
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨M, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · rcases lower_left_eq_zero_or_one_le_norm_mul hpd hw₀ hw₀Γ hg with hc | hc
    · refine Or.inr ⟨LinearIsometryEquiv.refl ℝ ℂ, M 0 0 ^ 2, M 0 0 * M 0 1, Or.inl rfl,
        (haff M hc).1, fun p => ?_, fun p => ?_⟩
      · exact smul_z_of_lower_left_eq_zero M hc p
      · rw [← (haff M hc).2]
        exact smul_t_of_lower_left_eq_zero M hc p
    · exact Or.inl fun p hp => smul_t_lt_of_one_le_norm_mul hc hp
  · rcases lower_left_eq_zero_or_one_le_norm_mul_of_mul_reflection hpd hw₀ hw₀Γ hg with hc | hc
    · refine Or.inr ⟨conjLIE, M 0 0 ^ 2, M 0 0 * M 0 1, Or.inr rfl, (haff M hc).1,
        fun p => ?_, fun p => ?_⟩
      · exact smul_z_of_lower_left_eq_zero M hc (reflection p)
      · rw [← (haff M hc).2]
        exact smul_t_of_lower_left_eq_zero M hc (reflection p)
    · exact Or.inl fun p hp =>
        smul_t_lt_of_one_le_norm_mul hc (p := reflection p) hp

/-! ### The volume of a cusp -/

/-- **A cusp has volume at least `π / 32`.** Let `Γ` be a group of isometries of hyperbolic
3-space that acts freely and such that every closed ball meets only finitely many of its
translates. If `Γ` contains a nontrivial translation, then there is a measurable set of
hyperbolic volume `π / 32` that every nontrivial element of `Γ` moves off itself: the region
above the height `|w₀|` over the disc of radius `|w₀| / 4`, where `w₀` is a shortest nontrivial
translation in `Γ`. -/
theorem exists_measurableSet_volume_eq_of_translation_mem
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {w : ℂ} (hw0 : w ≠ 0) (hw : translation w ∈ Γ) :
    ∃ B : Set UpperHalfSpace, MeasurableSet B ∧ volume B = ENNReal.ofReal (Real.pi / 32) ∧
      ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B := by
  obtain ⟨w₀, hw₀, hw₀Γ, hmin⟩ := exists_shortest_translation hpd hw0 hw
  have hwn : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  refine ⟨{p : UpperHalfSpace | p.z ∈ ball (0 : ℂ) (‖w₀‖ / 4) ∧ ‖w₀‖ < p.t},
    measurableSet_setOf_z_mem_and_lt_t measurableSet_ball _, ?_, fun g hg hg1 => ?_⟩
  · rw [volume_setOf_z_mem_and_lt_t measurableSet_ball hwn, Complex.volume_ball,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpz, hpt⟩, rfl⟩ ⟨hgz, hgt⟩
    rcases smul_t_lt_or_exists_affine hpd hw₀ hw₀Γ hg with h | ⟨L, α, β, hL, hα, hz, ht⟩
    · exact lt_irrefl _ (hgt.trans (h p hpt))
    · have hα1 := norm_eq_one_of_affine hw₀ hw₀Γ hmin hg hα hz ht
      have ht' : ∀ q, (g q).t = q.t := fun q => by rw [ht, hα1, one_mul]
      have h1 := half_norm_le_norm_apply_z_sub hfree hmin hg hg1 hL hα1 hz ht' p
      rw [mem_ball_zero_iff] at hpz hgz
      have h2 := norm_sub_le (g p).z p.z
      linarith

/-- **A cusp has volume at least `π / 32`**, for a parabolic fixed point anywhere on the sphere
at infinity. Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such
that every closed ball meets only finitely many of its translates. If `Γ` contains a conjugate
`h⁻¹ τ h` of a nontrivial translation `τ` by an isometry `h`, then there is a measurable set of
hyperbolic volume `π / 32` that every nontrivial element of `Γ` moves off itself. -/
theorem exists_measurableSet_volume_eq_of_conj_translation_mem
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) {w : ℂ} (hw0 : w ≠ 0)
    (hw : h⁻¹ * translation w * h ∈ Γ) :
    ∃ B : Set UpperHalfSpace, MeasurableSet B ∧ volume B = ENNReal.ofReal (Real.pi / 32) ∧
      ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B := by
  have hconj : ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (MulAut.conj h).toMonoidHom g = h * g * h⁻¹ := fun g => rfl
  have hfree' : ∀ g ∈ Γ.map (MulAut.conj h).toMonoidHom, ∀ p : UpperHalfSpace, g p = p → g = 1 := by
    rintro _ ⟨g, hg, rfl⟩ p hp
    rw [hconj, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at hp
    have h1 : g (h⁻¹ p) = h⁻¹ p := by
      nth_rewrite 2 [← hp]
      rw [IsometryEquiv.inv_apply_self]
    rw [hfree g hg _ h1, map_one]
  have hpd' : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ.map (MulAut.conj h).toMonoidHom ∧
        (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
    intro c r
    refine ((hpd (h⁻¹ c) r).image (MulAut.conj h).toMonoidHom).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, _, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨g, ⟨hg, g (h⁻¹ x), ⟨h⁻¹ x, ?_, rfl⟩, ?_⟩, rfl⟩
    · rw [mem_closedBall] at hx ⊢
      rwa [IsometryEquiv.dist_eq]
    · rw [hconj, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, mem_closedBall] at hy
      rw [mem_closedBall, ← h.dist_eq, IsometryEquiv.apply_inv_self]
      exact hy
  have hw' : translation w ∈ Γ.map (MulAut.conj h).toMonoidHom :=
    ⟨_, hw, by rw [hconj]; group⟩
  obtain ⟨B, hBm, hBv, hB⟩ :=
    exists_measurableSet_volume_eq_of_translation_mem hfree' hpd' hw0 hw'
  refine ⟨(h⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' B, measurableSet_image_isometryEquiv _ hBm,
    (volume_image_isometryEquiv _ B).trans hBv, fun g hg hg1 => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨b₁, hb₁, rfl⟩, rfl⟩ ⟨b₂, hb₂, hb⟩
  have hg' : h * g * h⁻¹ ≠ 1 := fun h1 => hg1 (by
    have : g = h⁻¹ * (h * g * h⁻¹) * h := by group
    rw [this, h1]
    group)
  refine Set.disjoint_left.1 (hB (h * g * h⁻¹) ⟨g, hg, hconj g⟩ hg') ⟨b₁, hb₁, rfl⟩ ?_
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← hb, IsometryEquiv.apply_inv_self]
  exact hb₂

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- **The volume of a cusped hyperbolic manifold is at least `π / 32`.** A complete hyperbolic
structure whose group contains a parabolic isometry, that is, a conjugate `h⁻¹ τ h` of a
nontrivial translation `τ` by an isometry `h` of hyperbolic 3-space, has volume at least
`π / 32`. -/
theorem le_volume_of_conj_translation_mem (S : CompleteStructure X)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) {w : ℂ} (hw0 : w ≠ 0)
    (hw : h⁻¹ * translation w * h ∈ S.Γ) : ENNReal.ofReal (Real.pi / 32) ≤ S.volume := by
  obtain ⟨B, hBm, hBv, hB⟩ := exists_measurableSet_volume_eq_of_conj_translation_mem S.free
    S.properlyDiscontinuous h hw0 hw
  rw [← hBv]
  exact le_iSup₂ (f := fun B _ => MeasureTheory.volume B) B ⟨hBm, hB⟩

end CompleteStructure

end Hyperbolic
