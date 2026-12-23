/-
The orientations of the faces of a space of times.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FrameSigns
import Canon.Lemmas.FurtherProofs.SingularCube.Gaps

/-!
# The orientations of the faces

The space of the times of finitely many events has a face for each way to cut the events into
earlier and later ones.  It is oriented by the times of the earlier events, those of the later ones,
and the distance.  Two faces meet in a corner, in two orders with opposite orientations.

## Main definitions

* `FurtherProofs.SingularCube.IsCut.sign`: the orientation of a face.

## Main results

* `FurtherProofs.SingularCube.IsCut.sign_mul_sign`: the orientations of the corners.
* `FurtherProofs.SingularCube.finrank_times`: the dimension.
-/

open Module ExteriorAlgebra

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot

variable {E : Type} [Fintype E] [DecidableEq E] {A B D C AB BD : Finset E}

/-- The orientation of the face at which the events `B` are much later than the events `A`: the
times of `A`, then those of `B`, then the distance. -/
def IsCut.sign (h : IsCut A B C) : ℤ :=
  basisSign h.equiv * (lastSign (Times A × Times B) * lastSign Unit) *
    productSign (Times A) (Times B)

theorem IsCut.sign_mul_self (h : IsCut A B C) : h.sign * h.sign = 1 := by
  have h1 := basisSign_mul_self h.equiv
  have h2 := lastSign_mul_self (Times A × Times B)
  have h3 := lastSign_mul_self Unit
  have h4 := productSign_mul_self (V := Times A) (W := Times B)
  rw [sign]
  linear_combination (lastSign (Times A × Times B) * lastSign Unit *
    productSign (Times A) (Times B)) ^ 2 * h1 + (lastSign Unit *
      productSign (Times A) (Times B)) ^ 2 * h2 + productSign (Times A) (Times B) ^ 2 * h3 + h4

omit [DecidableEq E] in
theorem times_mono (h : A ⊆ C) : Times A ≤ Times C := fun _ hτ =>
  ⟨fun i hi => hτ.1 i fun hA => hi (h hA), hτ.2⟩

/-- The times of the earlier events. -/
theorem IsCut.equiv_left (h : IsCut A B C) (τ : Times A) : (h.equiv ((τ, 0), 0)).1 = τ.1 := by
  have hA : A ⊆ C := h.union_eq ▸ Finset.subset_union_left
  have h1 : h.equiv ((τ, 0), 0) = part C ((⟨τ.1, times_mono hA τ.2⟩ : Times C).1) := by
    refine part_congr (c := 0) fun i hi => ?_
    simp
  rw [h1, part_coe]

/-- The times of the later events. -/
theorem IsCut.equiv_right (h : IsCut A B C) (τ : Times B) : (h.equiv ((0, τ), 0)).1 = τ.1 := by
  have hB : B ⊆ C := h.union_eq ▸ Finset.subset_union_right
  have h1 : h.equiv ((0, τ), 0) = part C ((⟨τ.1, times_mono hB τ.2⟩ : Times C).1) := by
    refine part_congr (c := 0) fun i hi => ?_
    simp
  rw [h1, part_coe]

/-- The times that differ in the distance of both parts only. -/
theorem IsCut.equiv_apply (h : IsCut A B C) :
    (∀ i ∈ A, (h.equiv (0, 1)).1 i = -(B.card / (A.card + B.card))) ∧
      ∀ i ∈ B, (h.equiv (0, 1)).1 i = A.card / (A.card + B.card) := by
  obtain ⟨a, h1, h2⟩ := h.exists_equiv_eq
  have h3 : ∑ i ∈ A ∪ B, (h.equiv (0, 1)).1 i = 0 := by
    rw [h.union_eq, Finset.sum_subset (Finset.subset_univ C) fun i _ hi =>
      (h.equiv (0, 1)).2.1 i hi]
    exact (h.equiv (0, 1)).2.2
  rw [Finset.sum_union h.disjoint, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at h3
  simp only [Finset.sum_const, nsmul_eq_mul] at h3
  have hA : (0 : ℝ) < A.card := by exact_mod_cast h.nonempty_left.card_pos
  have hB : (0 : ℝ) < B.card := by exact_mod_cast h.nonempty_right.card_pos
  refine ⟨fun i hi => (h1 i hi).trans ?_, fun i hi => (h2 i hi).trans ?_⟩ <;> field_simp <;>
    linarith

omit [Fintype E] in
/-- The events of three parts. -/
private theorem corner_cases (h₁ : IsCut A B AB) (h₂ : IsCut AB D C) (h₃ : IsCut B D BD)
    (h₄ : IsCut A BD C) (i : E) : (i ∈ A ∧ i ∈ AB ∧ i ∉ D ∧ i ∉ BD) ∨
      (i ∈ B ∧ i ∈ AB ∧ i ∈ BD ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ AB ∧ i ∈ BD ∧ i ∉ A) ∨
        (i ∉ C ∧ i ∉ AB ∧ i ∉ BD) := by
  have h5 : i ∈ A → i ∉ BD := fun h => Finset.disjoint_left.1 h₄.disjoint h
  have h6 : i ∈ AB → i ∉ D := fun h => Finset.disjoint_left.1 h₂.disjoint h
  have h7 : i ∈ C ↔ i ∈ AB ∨ i ∈ D := by rw [← h₂.union_eq, Finset.mem_union]
  have h8 : i ∈ AB ↔ i ∈ A ∨ i ∈ B := by rw [← h₁.union_eq, Finset.mem_union]
  have h9 : i ∈ BD ↔ i ∈ B ∨ i ∈ D := by rw [← h₃.union_eq, Finset.mem_union]
  clear h₁ h₂ h₃ h₄
  tauto

/-- **The distances at a corner.** -/
theorem IsCut.ι_mul_ι (h₁ : IsCut A B AB) (h₂ : IsCut AB D C) (h₃ : IsCut B D BD)
    (h₄ : IsCut A BD C) (hAB : AB ⊆ C) (hBD : BD ⊆ C) :
    ι ℝ (Submodule.inclusion (times_mono hBD) (h₃.equiv (0, 1))) * ι ℝ (h₄.equiv (0, 1)) =
      -(ι ℝ (Submodule.inclusion (times_mono hAB) (h₁.equiv (0, 1))) * ι ℝ (h₂.equiv (0, 1))) := by
  set x := Submodule.inclusion (times_mono hAB) (h₁.equiv (0, 1))
  set y := h₂.equiv (0, 1)
  have hA : (0 : ℝ) < A.card := by exact_mod_cast h₁.nonempty_left.card_pos
  have hB : (0 : ℝ) < B.card := by exact_mod_cast h₁.nonempty_right.card_pos
  have hD : (0 : ℝ) < D.card := by exact_mod_cast h₂.nonempty_right.card_pos
  have hAB' : (AB.card : ℝ) = A.card + B.card := by
    rw [← h₁.union_eq, Finset.card_union_of_disjoint h₁.disjoint, Nat.cast_add]
  have hBD' : (BD.card : ℝ) = B.card + D.card := by
    rw [← h₃.union_eq, Finset.card_union_of_disjoint h₃.disjoint, Nat.cast_add]
  have h1 := h₁.equiv_apply
  have h2 := h₂.equiv_apply
  have h3 := h₃.equiv_apply
  have h4 := h₄.equiv_apply
  rw [hAB'] at h2
  rw [hBD'] at h4
  generalize (A.card : ℝ) = p at *
  generalize (B.card : ℝ) = q at *
  generalize (D.card : ℝ) = s at *
  have hcases := corner_cases h₁ h₂ h₃ h₄
  have h5 : Submodule.inclusion (times_mono hBD) (h₃.equiv (0, 1)) =
      (-(s / (q + s))) • x + (q * (p + q + s) / ((q + s) * (p + q))) • y := by
    refine Subtype.ext (funext fun i => ?_)
    change (h₃.equiv (0, 1)).1 i = -(s / (q + s)) * (h₁.equiv (0, 1)).1 i +
      q * (p + q + s) / ((q + s) * (p + q)) * (h₂.equiv (0, 1)).1 i
    rcases hcases i with hi | hi | hi | hi
    · rw [(h₃.equiv (0, 1)).2.1 i hi.2.2.2, h1.1 i hi.1, h2.1 i hi.2.1]
      field_simp
      ring
    · rw [h3.1 i hi.1, h1.2 i hi.1, h2.1 i hi.2.1]
      field_simp
      ring
    · rw [h3.2 i hi.1, (h₁.equiv (0, 1)).2.1 i hi.2.1, h2.2 i hi.1]
      field_simp
      ring
    · rw [(h₃.equiv (0, 1)).2.1 i hi.2.2, (h₁.equiv (0, 1)).2.1 i hi.2.1,
        (h₂.equiv (0, 1)).2.1 i hi.1]
      ring
  have h6 : h₄.equiv (0, 1) = x + (p / (p + q)) • y := by
    refine Subtype.ext (funext fun i => ?_)
    change (h₄.equiv (0, 1)).1 i = (h₁.equiv (0, 1)).1 i + p / (p + q) * (h₂.equiv (0, 1)).1 i
    rcases hcases i with hi | hi | hi | hi
    · rw [h4.1 i hi.1, h1.1 i hi.1, h2.1 i hi.2.1]
      field_simp
      ring
    · rw [h4.2 i hi.2.2.1, h1.2 i hi.1, h2.1 i hi.2.1]
      field_simp
      ring
    · rw [h4.2 i hi.2.2.1, (h₁.equiv (0, 1)).2.1 i hi.2.1, h2.2 i hi.1]
      field_simp
      ring
    · rw [(h₄.equiv (0, 1)).2.1 i hi.1, (h₁.equiv (0, 1)).2.1 i hi.2.1,
        (h₂.equiv (0, 1)).2.1 i hi.1]
      ring
  have h7 : ι ℝ y * ι ℝ x = -(ι ℝ x * ι ℝ y) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap y x)
  have h8 (a b c : ℝ) : ι ℝ (a • x + b • y) * ι ℝ (x + c • y) = (a * c - b) • (ι ℝ x * ι ℝ y) := by
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ι_sq_zero, h7,
      smul_zero, zero_add, add_zero, smul_neg, smul_smul]
    rw [sub_smul, mul_comm c a]
    abel
  have h9 : -(s / (q + s)) * (p / (p + q)) - q * (p + q + s) / ((q + s) * (p + q)) = -1 := by
    field_simp
    ring
  rw [h5, h6, h8, h9, neg_one_smul]

/-- The sign of a face compares bases. -/
theorem IsCut.exists_basis (h : IsCut A B C) {n m : ℕ} (a : Basis (Fin n) ℝ (Times A))
    (b : Basis (Fin m) ℝ (Times B)) (hA : A ⊆ C) (hB : B ⊆ C) :
    ∃ c : Basis (Fin (n + m + 1)) ℝ (Times C),
      h.sign = lastSign Unit * (frameSign c * (frameSign a * frameSign b)) ∧
      ιMulti ℝ _ c = map (Submodule.inclusion (times_mono hA)) (ιMulti ℝ n a) *
        map (Submodule.inclusion (times_mono hB)) (ιMulti ℝ m b) * ι ℝ (h.equiv (0, 1)) := by
  obtain ⟨c, h1, h2⟩ := exists_basis_basisSign_mul h.equiv a b
  refine ⟨c, ?_, ?_⟩
  · rw [← h1, sign]
    ring
  · have h3 : (fun i => h.equiv ((a i, 0), 0)) = Submodule.inclusion (times_mono hA) ∘ a :=
      funext fun i => Subtype.ext (h.equiv_left _)
    have h4 : (fun i => h.equiv ((0, b i), 0)) = Submodule.inclusion (times_mono hB) ∘ b :=
      funext fun i => Subtype.ext (h.equiv_right _)
    rw [h2, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, map_apply_ιMulti, map_apply_ιMulti, h3, h4]
    simp

theorem finrank_times (hA : A.Nonempty) : finrank ℝ (Times A) + 1 = A.card := by
  let f : Times A × ℝ →ₗ[ℝ] A → ℝ :=
    (LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (Times A).subtype).coprod (.toSpanSingleton ℝ _ 1)
  have h1 (x : Times A × ℝ) (i : A) : f x i = x.1.1 i + x.2 := by simp [f, LinearMap.funLeft]
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun g => ?_⟩
    · have h2 : ∀ i ∈ A, x.1.1 i = (0 : E → ℝ) i + -x.2 := fun i hi => by
        have h3 := (h1 x ⟨i, hi⟩).symm.trans (congrFun hx _)
        simp only [Pi.zero_apply] at h3 ⊢
        linarith
      have h3 := mean_eq_add hA h2
      rw [mean_coe, map_zero, zero_add, eq_comm, neg_eq_zero] at h3
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) h3
      by_cases hi : i ∈ A
      · simpa [h3] using h2 i hi
      · exact x.1.2.1 i hi
    · let τ : E → ℝ := fun i => if h : i ∈ A then g ⟨i, h⟩ else 0
      refine ⟨(part A τ, mean A τ), funext fun i => ?_⟩
      rw [h1, part_apply_of_mem τ i.2, sub_add_cancel]
      exact dif_pos i.2
  have h := (LinearEquiv.ofBijective f hf).finrank_eq
  rwa [finrank_prod, finrank_self, finrank_pi, Fintype.card_coe] at h

/-- **The orientations of the corners**: two faces meet in opposite orders. -/
theorem IsCut.sign_mul_sign (h₁ : IsCut A B AB) (h₂ : IsCut AB D C) (h₃ : IsCut B D BD)
    (h₄ : IsCut A BD C) : h₄.sign * h₃.sign = (-1) ^ D.card * (h₂.sign * h₁.sign) := by
  have hA : A ⊆ AB := h₁.union_eq ▸ Finset.subset_union_left
  have hB : B ⊆ AB := h₁.union_eq ▸ Finset.subset_union_right
  have hAB : AB ⊆ C := h₂.union_eq ▸ Finset.subset_union_left
  have hD : D ⊆ C := h₂.union_eq ▸ Finset.subset_union_right
  have hB' : B ⊆ BD := h₃.union_eq ▸ Finset.subset_union_left
  have hD' : D ⊆ BD := h₃.union_eq ▸ Finset.subset_union_right
  have hBD : BD ⊆ C := h₄.union_eq ▸ Finset.subset_union_right
  obtain ⟨u, hu, hu'⟩ := h₁.exists_basis (finBasis ℝ (Times A)) (finBasis ℝ (Times B)) hA hB
  obtain ⟨v, hv, hv'⟩ := h₂.exists_basis u (finBasis ℝ (Times D)) hAB hD
  obtain ⟨w, hw, hw'⟩ := h₃.exists_basis (finBasis ℝ (Times B)) (finBasis ℝ (Times D)) hB' hD'
  obtain ⟨z, hz, hz'⟩ := h₄.exists_basis (finBasis ℝ (Times A)) w (hA.trans hAB) hBD
  have h1 : frameSign z = (-1) ^ D.card * frameSign v := by
    let a := ιMulti ℝ _ (Submodule.inclusion (times_mono (hA.trans hAB)) ∘ finBasis ℝ (Times A))
    let b := ιMulti ℝ _ (Submodule.inclusion (times_mono (hB.trans hAB)) ∘ finBasis ℝ (Times B))
    let d := ιMulti ℝ _ (Submodule.inclusion (times_mono hD) ∘ finBasis ℝ (Times D))
    let x := ι ℝ (Submodule.inclusion (times_mono hAB) (h₁.equiv (0, 1)))
    let y := ι ℝ (h₂.equiv (0, 1))
    have h1 : ιMulti ℝ _ v = a * b * x * d * y := by
      rw [hv', hu', map_mul, map_mul, map_apply_ι]
      simp only [map_apply_ιMulti]
      rfl
    have h2 : ιMulti ℝ _ z = a * (b * d * ι ℝ (Submodule.inclusion (times_mono hBD)
        (h₃.equiv (0, 1)))) * ι ℝ (h₄.equiv (0, 1)) := by
      rw [hz', hw', map_mul, map_mul, map_apply_ι]
      simp only [map_apply_ιMulti]
      rfl
    have h3 : d * x = (-1 : ℝ) ^ finrank ℝ (Times D) • (x * d) := ιMulti_mul_ι _ _
    have h4 : ιMulti ℝ _ z = (-1 : ℝ) ^ D.card • ιMulti ℝ _ v := by
      rw [h2, mul_assoc, mul_assoc (b * d), h₁.ι_mul_ι h₂ h₃ h₄ hAB hBD, mul_neg, mul_neg,
        ← finrank_times h₂.nonempty_right, pow_succ, mul_neg_one, neg_smul, h1]
      change -(a * (b * d * (x * y))) = _
      rw [mul_assoc b, ← mul_assoc d, h3]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [frameSign_eq_sign_mul h4]
    rcases D.card.even_or_odd with h | h <;> simp [h.neg_one_pow]
  have h2 := frameSign_mul_self u
  have h3 := frameSign_mul_self w
  rw [hz, hw, hv, hu, h1]
  linear_combination (-1) ^ D.card * frameSign v * lastSign Unit ^ 2 *
    (frameSign (finBasis ℝ (Times A)) * frameSign (finBasis ℝ (Times B)) *
      frameSign (finBasis ℝ (Times D))) * (h3 - h2)

end FurtherProofs.SingularCube
