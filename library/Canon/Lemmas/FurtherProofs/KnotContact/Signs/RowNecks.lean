/-
The necks of discs near a row, from the signs of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowDeterminant
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowSigns

/-!
# The necks of discs near a row

Discs with one parameter near a row of discs have necks of one length.  The equations of the first
two discs of the row are zero on the velocity of an arc of such discs, up to velocities of
symmetries, and these differ by how fast the necks get longer.  So the signs of the discs tell
whether they do.

## Main results

* `KnotContact.IsSignedRow.eventually_pos`: the sign of the growth of the necks.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- The fields of a disc that hangs at the disc before it, with one more field. -/
private theorem det_level_three {D : ℕ} (hD : D = 3) (F : FramedTarget) {K : ℕ} {x : Fin K → ℝ}
    {u : ℂ → Phase} (Q : Fin D → (ℂ → Vec) →ₗ[ℝ] ℝ) {ξ Θ₀ Θ₁ : ℂ → Vec} {a b ρ κ t y : ℝ}
    (ht : 0 < t)
    (hξ : ∀ i, Q i (ξ + a • F.scalingField x u + b • F.translationField x u +
      ρ • F.radialField x u) = 0)
    (hΘ : ∀ i, Q i Θ₀ = κ * Q i (F.motionField x u fun z => z - y) ∧
      Q i Θ₁ = Q i (F.translationField x u)) :
    (Matrix.of fun i j => Q i (![ξ, Θ₀, Θ₁] (Fin.cast hD j))).det = ρ * (κ / t) *
      (Matrix.of fun i j => Q i (F.levelSymmetries x u t y D j)).det := by
  subst hD
  simp only [Fin.cast_refl, id]
  rw [det_eq_mul Q (U := F.radialField x u) (ρ := ρ) (a := a) (b := b + a * y) (fun i => ?_) hΘ]
  · have h6 : F.levelSymmetries x u t y 3 =
        ![t • F.translationField x u, F.motionField x u fun z => z - y, F.radialField x u] := by
      funext i
      fin_cases i <;> rfl
    rw [h6]
    simp [Matrix.det_fin_three]
    field_simp
  · rw [← hξ i, F.motionField_sub]
    congr 1
    module

/-- The fields of a disc that hangs at the disc before it. -/
private theorem det_level_two {D : ℕ} (hD : D = 2) (F : FramedTarget) {K : ℕ} {x : Fin K → ℝ}
    {u : ℂ → Phase} (Q : Fin D → (ℂ → Vec) →ₗ[ℝ] ℝ) {Θ : Fin 2 → ℂ → Vec} {κ t y : ℝ} (ht : 0 < t)
    (hΘ : ∀ i, Q i (Θ 0) = κ * Q i (F.motionField x u fun z => z - y) ∧
      Q i (Θ 1) = Q i (F.translationField x u)) :
    (Matrix.of fun i j => Q i (Θ (Fin.cast hD j))).det = κ / t *
      (Matrix.of fun i j => Q i (F.levelSymmetries x u t y D j)).det := by
  subst hD
  simp only [Matrix.det_fin_two, Matrix.of_apply, FramedTarget.levelSymmetries, Fin.cast_refl, id,
    hΘ]
  simp
  field_simp

/-- Combinations of the velocities of symmetries. -/
private theorem exists_sum_symmetries {D : ℕ} (hD : D = 2 ∨ D = 3) (F : FramedTarget) {K : ℕ}
    (x : Fin K → ℝ) (u : ℂ → Phase) : (∃ i, F.symmetries x u D i = F.scalingField x u) ∧
      ∀ a b χ : ℝ, (D = 2 → χ = 0) → ∃ y : Fin D → ℝ, ∑ i, y i • F.symmetries x u D i =
        a • F.scalingField x u + b • F.translationField x u + χ • F.radialField x u := by
  obtain rfl | rfl := hD
  · exact ⟨⟨0, rfl⟩, fun a b χ hχ => ⟨![a, b], by simp [hχ rfl, FramedTarget.symmetries]⟩⟩
  · refine ⟨⟨1, rfl⟩, fun a b χ _ => ⟨![b, a, χ], ?_⟩⟩
    simp [Fin.sum_univ_three, FramedTarget.symmetries]
    abel

variable {ν : Type*} {m K : ℕ} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {T : Target} {F : FramedTarget} {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase}
  {W : Fin (m + 1 + 1) → RowDisc ν} {r : Fin (m + 1 + 1) → Vec}
  {r' : ∀ i, Fin (W i).arity → Vec} {C₀ : Fin (m + 1 + 1) → EndOperator}
  {C : ∀ i, Fin (W i).arity → EndOperator} {σ : Fin (m + 1 + 1) → ℤˣ}
  {s : Fin K → Σ i, Fin (W i).arity} {c y t : ℕ → Fin (m + 1 + 1) → ℝ} {w : ℕ → Fin (m + 1) → ℝ}
  {b : ℕ → ∀ i, Fin (W i).arity → ℝ} {v : ℕ → Fin (m + 1 + 1) → ℂ → Vec}

/-- **The necks of a disc near a row.** -/
theorem IsSignedRow.eventually_pos (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ)
    (h0 : (W 0).dim = 2 ∨ (W 0).dim = 3) (h1 : (W 1).dim = 3)
    (h2 : ∀ i : Fin m, (W i.succ.succ).dim = 2) (hF : F.IsTame L ∧ F.SpansVelocities L)
    (hT : T ∈ 𝒯) (hu : IsNearRow T L R V W s F x u c y t w b)
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last _ ∨ (x.2 : ℕ) + 1 < (W x.1).arity})
    (hv : ∀ i, ∀ z ∈ (W i).disc.readPoints, Tendsto (fun n => v n i z) atTop (𝓝 0))
    {ω : Fin (m + 1) → ℤˣ} (hω : ∀ j, 0 < ((ω j : ℤ) : ℝ) * V.action (W j.succ).top) :
    ∀ᶠ n in atTop,
      let Q i := (W i).disc.levelForm N (W i).target (v n i) (u n) (t n i) (y n i) (c n i)
      ∀ (ξ : ℂ → Vec) (τ : ℤˣ) (α β α' β' χ ρ : ℝ), ((W 0).dim = 2 → χ = 0) →
        (∀ i, Q 0 i (ξ + α • F.scalingField (x n) (u n) + β • F.translationField (x n) (u n) +
          χ • F.radialField (x n) (u n)) = 0) →
        (∀ i, Q 1 i (ξ + α' • F.scalingField (x n) (u n) + β' • F.translationField (x n) (u n) +
          (χ + ρ) • F.radialField (x n) (u n)) = 0) →
        let C₁ a := C (s a).1 (s a).2
        F.HasSign (x n) (u n) (r 0) (Fin.snoc (α := fun _ => ℂ → Vec)
          (F.symmetries (x n) (u n) (W 0).dim) ξ) (C₀ 0) C₁ τ →
        (F.problem (x n) (u n) (r 0)).HasIndex ((W 0).dim + 1) →
        (F.problem (x n) (u n) (r 0)).HasEnds (C₀ 0) C₁ →
        (∀ i, F.IsSolution (x n) (u n) (r 0) (F.symmetries (x n) (u n) (W 0).dim i)) →
        F.IsSolution (x n) (u n) (r 0) ξ →
        0 < (((-1) ^ (∑ a with (s a).1 = 0, (C₁ a).index) * (∏ i, σ i) * (∏ j, ω j) * τ : ℤˣ) : ℝ) *
          ρ := by
  choose τ₀ hτ₀ using fun i => exists_units_mul_pos (h.det_ne_zero i)
  filter_upwards [h.exists_sign_eq hF hT hu hs hs' hv hτ₀, eventually_all.2 fun i =>
    ((h.tendsto_det hF.1.toIsComplex hu hv i).const_mul _).eventually_const_lt (hτ₀ i)]
    with n hn hdet
  intro Q ξ τ α β α' β' χ ρ hχ hξ hξ' C₁ hsgn hind hends hsym hsol
  obtain ⟨Θ, hΘ, hκ, hmain⟩ := hn
  choose κ hκ₀ hκ using hκ
  obtain ⟨⟨i₀, hi₀⟩, hsum⟩ := exists_sum_symmetries h0 F (x n) (u n)
  obtain ⟨z, hz⟩ := hsum α β χ hχ
  have hM : ∑ i, (W i).dim = (W 0).dim + 1 + (m + 1) * 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [h1, h2]
    ring
  obtain ⟨h3, h4⟩ := hmain _ (Fin.snoc (α := fun _ => ℂ → Vec)
    (F.symmetries (x n) (u n) (W 0).dim) ξ) τ hM hsgn hind hends
      (Fin.lastCases (by rwa [Fin.snoc_last]) fun i => by
        rw [Fin.snoc_castSucc]
        exact hsym i) (hi₀ ▸ hsym i₀)
  rw [det_row (n := fun i => (W i).dim) h1 h2 Q _ ξ Θ z
    (fun i => by rw [hz, ← add_assoc, ← add_assoc]; exact hξ i) hΘ] at h3 h4
  have ht i : 0 < t n i := ((hu.level i).pos n).1
  let A (i) : ℝ := (Matrix.of fun a b =>
    Q i a (F.levelSymmetries (x n) (u n) (t n i) (y n i) (W i).dim b)).det
  have h5 : (Matrix.of fun i j => Q 0 i (F.symmetries (x n) (u n) (W 0).dim j)).det = A 0 := by
    simp only [A, (hu.zero n).1, (hu.zero n).2, F.levelSymmetries_one_zero]
  have h6 : (Matrix.of fun i j => Q 1 i (![ξ + ∑ l, z l • F.symmetries (x n) (u n) (W 0).dim l,
      Θ 0 0, Θ 0 1] (Fin.cast h1 j))).det = ρ * (κ 0 / t n 1) * A 1 :=
    det_level_three h1 F (Q 1) (a := α' - α) (b := β' - β) (ht 1)
      (fun i => by rw [← hξ' i, hz]; congr 1; module) (hκ 0)
  have h7 k : (Matrix.of fun i j => Q k.succ.succ i (Θ k.succ (Fin.cast (h2 k) j))).det =
      κ k.succ / t n k.succ.succ * A k.succ.succ :=
    det_level_two (h2 k) F (Q k.succ.succ) (ht _) (hκ k.succ)
  rw [h5, h6, Finset.prod_congr rfl fun k _ => h7 k] at h3 h4
  obtain ⟨τρ, hτρ⟩ := exists_units_mul_pos (a := ρ) fun h0 => h3 (by simp [h0])
  have h8 (j) : 0 < ((ω j : ℤ) : ℝ) * (κ j / t n j.succ) := by
    rw [← mul_div_assoc]
    refine div_pos (pos_of_mul_pos_left (b := V.action (W j.succ).top * V.action (W j.succ).top)
      ((mul_pos (hω j) (hκ₀ j)).trans_eq ?_) (mul_self_nonneg _)) (ht _)
    ring
  have h9 := h4 (τρ * (∏ j, ω j) * ∏ i, τ₀ i) <| by
    refine (mul_pos hτρ (mul_pos (Finset.prod_pos (s := Finset.univ) fun j _ => h8 j)
      (Finset.prod_pos (s := Finset.univ) fun i _ => hdet i))).trans_eq ?_
    have h10 : ∏ i, A i = A 0 * (A 1 * ∏ k : Fin m, A k.succ.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    have h11 : ∏ j, κ j / t n j.succ = κ 0 / t n 1 * ∏ k : Fin m, κ k.succ / t n k.succ.succ :=
      Fin.prod_univ_succ _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h11]
    simp only [A] at h10
    rw [h10]
    push_cast
    ring
  have h10 : (∏ i, (-1 : ℤˣ) ^ ((W i).dim * ∑ a with (s a).1 < i, (C₁ a).index)) =
      (-1) ^ (∑ a with (s a).1 = 0, (C₁ a).index) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [h2, Fin.succ_zero_eq_one, h1, pow_mul, pow_succ]
  rw [h10, Finset.prod_mul_distrib, ← mul_assoc, ← mul_assoc, mul_left_inj] at h9
  rw [h9, mul_right_comm, mul_right_comm τ, Int.units_mul_self, one_mul, mul_assoc,
    Int.units_mul_self, mul_one]
  exact hτρ

end KnotContact

end
