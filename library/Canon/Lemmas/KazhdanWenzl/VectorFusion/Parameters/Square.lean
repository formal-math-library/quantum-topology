/-
The square of the generator of a category with labels of type D.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Parameters
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Labels
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.TypeD

/-!
# The square of the generator in type D

Let the simple objects of a semisimple braided tensor category be labelled by the weights of type
`D_n`, `3 ≤ n`, with the sum of the first two coordinates at most `M`, `3 ≤ M`.

* `TubaWenzl.IsVectorLabelling.hasThreeSummandSquare`: the square of the generator is the sum of the
  unit object and the objects of `2 ε 0` and `ε 0 + ε 1`.
* `TubaWenzl.IsVectorLabelling.eigenvalue_ne`: the braiding has different eigenvalues on these two.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe v u

namespace TubaWenzl.IsVectorLabelling

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] {m M : ℕ} {L : (Fin (m + 3) → ℤ) → C} {X : C}

/-- The generator is the object of `ε 0`. -/
theorem nonempty_iso_colWeight_one (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X)
    (hM : 2 ≤ M) : Nonempty (X ≅ L (colWeight (m + 3) 1)) := by
  obtain ⟨s, hs⟩ := h.exists_retracts h.zero_mem (J := Unit) (y := fun _ => colWeight (m + 3) 1)
    (fun _ => colWeight_mem hM _ _) (fun _ _ _ => rfl)
    (fun _ => by rw [← colWeight_zero]; exact vectorStep_colWeight (by omega))
    fun z hz hs => ⟨(), by
      rw [← colWeight_zero] at hs
      rcases eq_of_step_colWeight (Nat.zero_le _) hz hs with ⟨h0, -⟩ | h0 | h0 | ⟨h0, -⟩
      · omega
      · exact h0.symm
      · rw [h0]
        exact colWeight_succ (by omega)
      · omega⟩
  rw [Fintype.sum_unique] at hs
  obtain ⟨u⟩ := h.unit
  exact ⟨(λ_ X).symm ≪≫ whiskerRightIso u X ≪≫ ⟨(s ()).r, (s ()).i, hs, (s ()).retract⟩⟩

omit [IsTensor ℂ C] [IsSemisimple C] in
/-- Different weights have objects that are not isomorphic. -/
theorem isEmpty_iso {n : ℕ} {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → C}
    (h : IsVectorLabelling S loop L X) {x y : Fin n → ℤ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsEmpty (L x ≅ L y) :=
  ⟨fun e => hxy ((h.existsUnique _ (h.simple x hx)).unique ⟨hx, ⟨Iso.refl _⟩⟩ ⟨hy, ⟨e⟩⟩)⟩

/-- **The square of the generator** has the three summands `0`, `2 ε 0`, `ε 0 + ε 1`. -/
theorem hasThreeSummandSquare (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X) (hM : 2 ≤ M) :
    HasThreeSummandSquare X (L (rowWeight (m + 3) 2)) (L (colWeight (m + 3) 2)) := by
  obtain ⟨u⟩ := h.unit
  obtain ⟨e⟩ := h.nonempty_iso_colWeight_one hM
  have hr := (rowWeight_mem_iff (m := m)).2 hM
  have hc := colWeight_mem hM (m + 3)
  have h0 : (0 : Fin (m + 3) → ℤ) 0 = 0 := rfl
  have hr0 : rowWeight (m + 3) 2 0 = 2 := rfl
  have hc0 : colWeight (m + 3) 2 0 = 1 := rfl
  have hne1 : (0 : Fin (m + 3) → ℤ) ≠ rowWeight (m + 3) 2 := fun e => by simp [← e] at hr0
  have hne2 : (0 : Fin (m + 3) → ℤ) ≠ colWeight (m + 3) 2 := fun e => by simp [← e] at hc0
  have hne3 : rowWeight (m + 3) 2 ≠ colWeight (m + 3) 2 := fun e => by simp [← e, hr0] at hc0
  have := h.simple _ (hc 1)
  refine ⟨Simple.of_iso e, h.simple _ hr, h.simple _ (hc 2),
    ⟨fun f => (h.isEmpty_iso h.zero_mem hr hne1).false (u.symm ≪≫ f)⟩,
    ⟨fun f => (h.isEmpty_iso h.zero_mem (hc 2) hne2).false (u.symm ≪≫ f)⟩,
    h.isEmpty_iso hr (hc 2) hne3, ?_⟩
  have hmem : ∀ j, (![0, rowWeight (m + 3) 2, colWeight (m + 3) 2] j : Fin (m + 3) → ℤ) ∈
      weightsD (m + 3) M := by
    intro j
    fin_cases j
    exacts [h.zero_mem, hr, hc 2]
  have hinj : Function.Injective
      (![0, rowWeight (m + 3) 2, colWeight (m + 3) 2] : Fin 3 → Fin (m + 3) → ℤ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hne1 hij).elim
      | exact (hne1 hij.symm).elim
      | exact (hne2 hij).elim
      | exact (hne2 hij.symm).elim
      | exact (hne3 hij).elim
      | exact (hne3 hij.symm).elim
  obtain ⟨s, hs⟩ := h.exists_retracts (hc 1) hmem hinj
    (fun j => by
      fin_cases j
      · show VectorStep (colWeight (m + 3) 1) 0
        rw [← colWeight_zero]
        exact (vectorStep_colWeight (by omega)).symm
      · rw [← rowWeight_one]
        exact vectorStep_rowWeight 1
      · exact vectorStep_colWeight (by omega))
    fun z hz hs => by
      rcases eq_of_step_colWeight (by omega) hz hs with ⟨-, e⟩ | e | e | ⟨h0, -⟩
      · exact ⟨0, by rw [e, colWeight_zero]; rfl⟩
      · exact ⟨2, e.symm⟩
      · exact ⟨1, by rw [e, ← rowWeight_one, ← rowWeight_succ]; rfl⟩
      · omega
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  let b : Bicone fun j => L (![0, rowWeight (m + 3) 2, colWeight (m + 3) 2] j) :=
    { pt := L (colWeight (m + 3) 1) ⊗ X
      π := fun j => (s j).r
      ι := fun j => (s j).i
      ι_π := fun i j => by
        split_ifs with hij
        · subst hij
          exact (s i).retract
        · exact h.hom_eq_zero (hmem i) (hmem j) (hinj.ne hij) _ }
  rw [GrothendieckRing.mk_eq_of_iso (whiskerRightIso e X)]
  change (GrothendieckRing.mk b.pt : GrothendieckRing C) = _
  rw [GrothendieckRing.mk_eq_sum_of_bicone b (isBilimitOfTotal b hs), Fin.sum_univ_three,
    ← GrothendieckRing.mk_unit, GrothendieckRing.mk_eq_of_iso u]
  rfl

/-- The weights between two weights bound a multiplicity from below. -/
theorem card_le_finrank_hom {n : ℕ} {S : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → C}
    (h : IsVectorLabelling S ∅ L X) [ExactPairing X X] {x z : Fin n → ℤ} (hx : x ∈ S) (hz : z ∈ S)
    {Y : Finset (Fin n → ℤ)} (hY : ∀ y ∈ Y, y ∈ S ∧ VectorStep x y ∧ VectorStep z y) :
    Y.card ≤ finrank ℂ (L z ⟶ (L x ⊗ X) ⊗ X) := by
  classical
  rw [← finrank_hom_tensor_right ℂ (L z) X X]
  have := fun y : Y => h.simple y (hY y y.2).1
  refine le_trans ?_ (sum_mul_le_finrank_hom ℂ (S := fun y : Y => L y) (fun y y' ⟨e⟩ => ?_) _ _)
  · rw [Finset.sum_congr rfl fun y _ => by
      rw [h.finrank_hom_tensor hz (hY y y.2).1, h.finrank_hom_tensor hx (hY y y.2).1,
        if_pos (hY y y.2).2.2, if_pos (hY y y.2).2.1, mul_one]]
    simp
  · by_contra hne
    exact (h.isEmpty_iso (hY y y.2).1 (hY y' y'.2).1 fun e => hne (Subtype.ext e)).false e

variable [BraidedCategory C]

/-- **The braiding has different eigenvalues** on the two summands besides the unit object. -/
theorem eigenvalue_ne (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X) (hM : 3 ≤ M) {a b c : ℂ}
    (he : HasEigenvalues X (L (rowWeight (m + 3) 2)) (L (colWeight (m + 3) 2)) a b c) : a ≠ b := by
  have hs := h.hasThreeSummandSquare (by omega)
  obtain ⟨p⟩ := hs.nonempty_exactPairing ℂ
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, -, hc⟩ := he
  have hμ := colWeight_add_mem (m := m) hM (show 1 ≤ 3 by omega)
  have h21 := colWeight_add_mem (m := m) hM (show 1 ≤ 2 by omega)
  have hcol := colWeight_mem (show 2 ≤ M by omega) (m + 3)
  have := h.simple _ hμ
  -- the steps between the labels
  have s1 : VectorStep (colWeight (m + 3) 2) (colWeight (m + 3) 3) :=
    vectorStep_colWeight (by omega)
  have s2 : VectorStep (colWeight (m + 3) 2) (colWeight (m + 3) 2 + Pi.single 0 1) :=
    ⟨0, Or.inl rfl⟩
  have s3 : VectorStep (colWeight (m + 3) 3 + Pi.single 0 1) (colWeight (m + 3) 3) :=
    ⟨0, Or.inr (add_sub_cancel_right _ _).symm⟩
  have s4 : VectorStep (colWeight (m + 3) 3 + Pi.single 0 1)
      (colWeight (m + 3) 2 + Pi.single 0 1) :=
    ⟨⟨2, by omega⟩, Or.inr (by rw [colWeight_succ (show 2 < m + 3 by omega)]; abel)⟩
  have s5 : VectorStep (rowWeight (m + 3) 2) (colWeight (m + 3) 2 + Pi.single 0 1) :=
    ⟨⟨1, by omega⟩, Or.inl (by
      rw [colWeight_succ (show 1 < m + 3 by omega), rowWeight_succ, rowWeight_one]; abel)⟩
  have v0 : colWeight (m + 3) 3 0 = 1 := rfl
  have v1 : (colWeight (m + 3) 2 + Pi.single 0 1 : Fin (m + 3) → ℤ) 0 = 2 := rfl
  have hne : colWeight (m + 3) 3 ≠ colWeight (m + 3) 2 + Pi.single 0 1 := fun e => by
    rw [← e, v0] at v1
    omega
  refine (hs.swap.eigenvalue_ne_of_outside ℂ hb ha hc (μ := L (colWeight (m + 3) 3 + Pi.single 0 1))
    ?_ ?_ ?_ ?_).symm
  · obtain ⟨e⟩ := h.nonempty_iso_colWeight_one (by omega)
    rw [(Linear.homCongr ℂ (Iso.refl _) (whiskerRightIso e X)).finrank_eq,
      h.finrank_hom_tensor (hcol 1) hμ, if_neg]
    intro hstep
    have h01 : (0 : Fin (m + 3)) = 1 := hstep.index_eq
      (show (1 : ℤ) ≠ 2 by norm_num) (show (0 : ℤ) ≠ 1 by norm_num)
    exact zero_ne_one h01
  · refine (Finset.card_pair hne).ge.trans (h.card_le_finrank_hom (hcol 2) hμ fun y hy => ?_)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hcol 3, s1, s3⟩
    · rw [Finset.mem_singleton.1 hy]
      exact ⟨h21, s2, s4⟩
  · have := h.card_le_finrank_hom ((rowWeight_mem_iff (m := m)).2 (show 2 ≤ M by omega)) hμ
      (Y := {colWeight (m + 3) 2 + Pi.single 0 1}) fun y hy => by
        rw [Finset.mem_singleton.1 hy]
        exact ⟨h21, s5, s4⟩
    rw [Finset.card_singleton] at this
    omega
  · have h13 : colWeight (m + 3) 1 ≠ colWeight (m + 3) 3 := fun e =>
      absurd (congrFun e 1) (show (0 : ℤ) ≠ 1 by norm_num)
    have h12 : colWeight (m + 3) 1 ≠ colWeight (m + 3) 2 + Pi.single 0 1 := fun e =>
      absurd (congrFun e 0) (show (1 : ℤ) ≠ 2 by norm_num)
    have s0 : VectorStep (colWeight (m + 3) 2) (colWeight (m + 3) 1) :=
      (vectorStep_colWeight (by omega)).symm
    refine (Finset.card_eq_three.2 ⟨_, _, _, h13, h12, hne, rfl⟩).ge.trans
      (h.card_le_finrank_hom (hcol 2) (hcol 2) fun y hy => ?_)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hcol 1, s0, s0⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hcol 3, s1, s1⟩
    · rw [Finset.mem_singleton.1 hy]
      exact ⟨h21, s2, s2⟩

end TubaWenzl.IsVectorLabelling
