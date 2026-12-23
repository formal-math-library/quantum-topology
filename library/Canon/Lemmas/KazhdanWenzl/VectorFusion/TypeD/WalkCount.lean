/-
The powers of the generator of a category of type D, counted in the orthogonal fusion category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.VectorFusion.PowerCount
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.SignedWeights
import Canon.Lemmas.StatementNotions.TubaWenzl.Relabelling

/-!
# Powers in a category of type D

Let `X` generate a category whose simple objects are labelled by the weights of type `D_n` of level
`M`, and `V` the orthogonal fusion category of `O(2 n)` at level `M`.  The unit object occurs in a
power of `X` as often as the unit object and the determinant together in the same power of `V`.

The weights and the labels are non-negative weights with signs.  For a weight of type `D_n` there
are two signs when the last coordinate is not zero, for a label when it is zero.

* `TubaWenzl.finrank_unit_lpow_typeD`: the equality.
-/

open CategoryTheory MonoidalCategory TensorCat Module KazhdanWenzl YoungDiagram

universe v u v' u'

namespace TubaWenzl

variable {n M : ℕ}

/-- Adding a weight `± ε i` is a step. -/
theorem exists_single_iff_isStep {x y : Fin n → ℤ} :
    (∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1) ↔ IsStep x y := by
  refine exists_congr fun i => ⟨?_, fun ⟨hi, h⟩ => ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (by simp), fun j hj => by simp [hj]⟩
    · exact ⟨Or.inr (by simp), fun j hj => by simp [hj]⟩
  · refine hi.imp (fun hi => funext fun j => ?_) fun hi => funext fun j => ?_ <;>
      rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · simp [hj, h j hj]
    · simp [hi]
    · simp [hj, h j hj]

open Classical in
/-- Without loops tensoring with the generator makes a step. -/
theorem IsVectorLabelling.finrank_hom_step {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] {S : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → C} {X : C}
    (h : IsVectorLabelling S ∅ L X) {x y : Fin n → ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    finrank ℂ (L y ⟶ L x ⊗ X) = if IsStep x y then 1 else 0 := by
  rw [h.finrank_hom x hx y hy]
  simp only [exists_single_iff_isStep, Set.mem_empty_iff_false, if_false]
  split_ifs with h1 h2 h2
  · obtain ⟨i, hi, -⟩ := h2
    rw [h1] at hi
    omega
  all_goals rfl

/-- The signs that a step allows are as many for the two kinds of signs. -/
theorem sum_signs : ∀ b c s ε : Bool, (s = true → b = false) → (ε = true → c = true) →
    (∑ t : {t : Bool // t = true → c = false}, if b = false → c = false → s = t.1 then 1 else 0) =
      ∑ t : {t : Bool // t = true → b = true}, if b = true → c = true → t.1 = ε then 1 else 0 := by
  decide

/-- The hook that stands for the product of the row `[M]` with the determinant. -/
theorem exists_labelling_hookShape {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [MonoidalCategory C] {Y : YoungDiagram → C} {N : ℕ} (hN : 4 ≤ N) (hM : 3 ≤ M)
    (h : IsBoxRuleLabelling (completedLabels N M) Y) :
    ∃ Y' : YoungDiagram → C,
      IsBoxRuleLabelling (insert (hookShape (M - 1) (N - 2)) (orthogonalLabels N M)) Y' ∧
        ∀ μ ∈ orthogonalLabels N M, Y' μ = Y μ := by
  rw [← Set.union_singleton]
  refine StatementNotions.exists_isBoxRuleLabelling_union (by omega) hM (fun hκ => ?_)
    (fun μ hμ => ?_) h
  · have := hookShape_mem_orthogonalLabels.1 hκ
    omega
  · rw [← StatementNotions.adjacent_iff_covBy,
      ← StatementNotions.adjacent_extraLabel_iff_lengths (by omega) hM hμ]
    have h1 : Adjacent μ (extraLabel N M) ↔ μ = hookShape (M - 2) (N - 2) := by
      rw [← adjacent_extraLabel_iff (by omega) hM]
      exact ⟨fun h => ⟨orthogonalLabels_subset_completedLabels N M hμ, h.symm⟩, fun h => h.2.symm⟩
    rw [h1]
    constructor
    · intro h
      rcases adjacent_hookShape_cases h.symm with
        rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, h', -⟩ | ⟨-, -, hle, h'⟩
      · have := hookShape_mem_orthogonalLabels.1 hμ
        omega
      · have := hookShape_mem_orthogonalLabels.1 hμ
        omega
      · rw [show M - 1 - 1 = M - 2 by omega]
      · have := hookShape_mem_orthogonalLabels.1 hμ
        omega
      · omega
      · have h2 := hμ.2
        have h3 : M - 1 < μ.rowLen 0 :=
          mem_iff_lt_rowLen.1 (hle (mem_hookShape.2 (Or.inl ⟨rfl, le_rfl⟩)))
        have h4 := mem_iff_lt_rowLen.1 h'
        omega
    · rintro rfl
      have := adjacent_hookShape_right (M - 2) (N - 2)
      rwa [show M - 2 + 1 = M - 1 by omega] at this

/-- A sum over the members of one fibre. -/
theorem sum_fibre {W : Type*} [Fintype W] [DecidableEq W] {F : W → Type*} [∀ w, Fintype (F w)]
    (w : W) (f : (Σ w, F w) → ℕ) :
    ∑ a, (if a.1 = w then 1 else 0) * f a = ∑ t : F w, f ⟨w, t⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single w]
  · simp
  · exact fun w' _ h => by simp [h]
  · exact fun h => absurd (Finset.mem_univ w) h

/-- A sum over both truth values. -/
theorem sum_subtype_bool {p : Bool → Prop} [DecidablePred p] (h : ∀ b, p b)
    (f : {b // p b} → ℕ) : ∑ t, f t = f ⟨false, h _⟩ + f ⟨true, h _⟩ := by
  rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv h) f (fun b => f ⟨b, h b⟩) fun _ => rfl,
    Fintype.sum_bool, add_comm]

section Count

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] {L : (Fin n → ℤ) → C} {X : C} [ExactPairing X X]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [IsTensor ℂ Q] [IsSemisimple Q] {Y : YoungDiagram → Q} [ExactPairing (Y oneBox) (Y oneBox)]

/-- **Powers in a category of type D.**  The unit object occurs in a power of the generator as often
as the unit object and the determinant together occur in the power of the generator of the
orthogonal fusion category. -/
theorem finrank_unit_lpow_typeD (hn : 3 ≤ n) (hM : 3 ≤ M)
    (hL : IsVectorLabelling (weightsD n M) ∅ L X)
    (hY : IsBoxRuleLabelling (completedLabels (2 * n) M) Y) (m : ℕ) :
    finrank ℂ (𝟙_ C ⟶ lpow X m) = finrank ℂ (𝟙_ Q ⟶ lpow (Y oneBox) m) +
      finrank ℂ (Y (hookShape 0 (2 * n - 1)) ⟶ lpow (Y oneBox) m) := by
  classical
  obtain ⟨Y', hY', hYY'⟩ := exists_labelling_hookShape (by omega) hM hY
  have h1 : Y' oneBox = Y oneBox :=
    hYY' _ (StatementNotions.mem_orthogonalLabels_of_card_le_three (by omega) hM (by decide))
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : l.val + 1 = n := by simp only [l]; omega
  have hl' : ∀ i, i ≤ l := fun i => by simp only [l, Fin.le_def]; omega
  have := (finite_levelWeights (M := M) (show 2 ≤ n by omega)).fintype
  let I : Type := Σ w : levelWeights n M, {s : Bool // s = true → decide (w.1 l = 0) = false}
  let J : Type := Σ w : levelWeights n M, {s : Bool // s = true → decide (w.1 l = 0) = true}
  let S : I → C := fun i => L (signedWeight l i.1.1 i.2.1)
  let T : J → Q := fun j => Y' (orthDiagram j.1.1 j.1.2.1 j.2.1)
  have hsI : ∀ i : I, i.2.1 = true → i.1.1 l ≠ 0 := fun i h => of_decide_eq_false (i.2.2 h)
  have hsJ : ∀ j : J, j.2.1 = true → j.1.1 l = 0 := fun j h => of_decide_eq_true (j.2.2 h)
  have hmI : ∀ i : I, signedWeight l i.1.1 i.2.1 ∈ weightsD n M := fun i =>
    signedWeight_mem hn hl i.1.2
  have hmJ : ∀ j : J, orthDiagram j.1.1 j.1.2.1 j.2.1 ∈
      insert (hookShape (M - 1) (2 * n - 2)) (orthogonalLabels (2 * n) M) := fun j =>
    orthDiagram_mem _ (by omega) (by omega) (j.1.2.2 _ _ rfl rfl)
  have hS : ∀ i, Simple (S i) := fun i => hL.simple _ (hmI i)
  have hT : ∀ j, Simple (T j) := fun j => hY'.2.2.2.1 _ (hmJ j)
  have hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j := fun i j e => by
    obtain ⟨h2, h3⟩ := signedWeight_injective (hsI i) (hsI j)
      ((hL.existsUnique _ (hS i)).unique ⟨hmI i, ⟨Iso.refl _⟩⟩ ⟨hmI j, e⟩)
    obtain ⟨⟨w, hw⟩, ⟨s, hs⟩⟩ := i
    obtain ⟨⟨w', hw'⟩, ⟨s', hs'⟩⟩ := j
    obtain rfl : w = w' := h2
    obtain rfl : s = s' := h3
    rfl
  have hinj' : ∀ i j, Nonempty (T i ≅ T j) → i = j := fun i j e => by
    obtain ⟨h2, h3⟩ := orthDiagram_injective i.1.2.1 j.1.2.1 (hsJ i) (hsJ j)
      (hY'.label_eq (hmJ i) (hmJ j) e)
    obtain ⟨⟨w, hw⟩, ⟨s, hs⟩⟩ := i
    obtain ⟨⟨w', hw'⟩, ⟨s', hs'⟩⟩ := j
    obtain rfl : w = w' := h2
    obtain rfl : s = s' := h3
    rfl
  have hsurj : ∀ Z : C, Simple Z → ∃ i, Nonempty (Z ≅ S i) := fun Z hZ => by
    obtain ⟨x, ⟨hx, e⟩, -⟩ := hL.existsUnique Z hZ
    obtain ⟨w, hw, s, hs, rfl⟩ := exists_signedWeight_eq hn hl hx
    exact ⟨⟨⟨w, hw⟩, ⟨s, fun h => decide_eq_false (hs h)⟩⟩, e⟩
  have hsurj' : ∀ Z : Q, Simple Z → ∃ i, Nonempty (Z ≅ T i) := fun Z hZ => by
    obtain ⟨μ, ⟨hμ, e⟩, -⟩ := hY'.2.2.2.2.1 Z hZ
    obtain ⟨w, hw, ε, hε, hlev, rfl⟩ := exists_orthDiagram_eq (by omega) (by omega) hl hμ
    refine ⟨⟨⟨w, hw, fun i j hi hj => ?_⟩, ⟨ε, fun h => decide_eq_true (hε h)⟩⟩, e⟩
    rwa [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨1, by omega⟩ from Fin.ext hj]
  have h0 : (0 : Fin n → ℕ) ∈ levelWeights n M := ⟨antitone_const, fun _ _ _ _ => Nat.zero_le M⟩
  let i₀ : I := ⟨⟨0, h0⟩, ⟨false, fun h => absurd h (by decide)⟩⟩
  let a₀ : J := ⟨⟨0, h0⟩, ⟨false, fun h => absurd h (by decide)⟩⟩
  obtain ⟨e⟩ : Nonempty (𝟙_ C ≅ S i₀) := by
    obtain ⟨e⟩ := hL.unit
    have : signedWeight l 0 false = 0 := funext fun i => by simp [signedWeight]
    exact ⟨e ≪≫ eqToIso (congrArg L this.symm)⟩
  obtain ⟨e'⟩ : Nonempty (𝟙_ Q ≅ T a₀) := by
    obtain ⟨e⟩ := hY'.2.2.1
    exact ⟨e ≪≫ eqToIso (congrArg Y' (orthDiagram_zero_false antitone_const).symm)⟩
  have key := finrank_hom_lpow_eq_sum ℂ (V := X) (W := Y oneBox) hinj hsurj hinj' hsurj'
    (R := fun i a => if a.1 = i.1 then 1 else 0) ?_ ?_
  · have h2 := (key i₀ m).trans ((sum_fibre _ _).trans
      (sum_subtype_bool (fun b _ => decide_eq_true rfl) _))
    rw [(Linear.homCongr ℂ e (Iso.refl (lpow X m))).finrank_eq, h2,
      (Linear.homCongr ℂ e' (Iso.refl (lpow (Y oneBox) m))).finrank_eq]
    have h3 : hookShape 0 (2 * n - 1) ∈ orthogonalLabels (2 * n) M := by
      rw [hookShape_mem_orthogonalLabels]
      omega
    rw [← hYY' _ h3, ← orthDiagram_zero_true (by omega) antitone_const]
  · intro i
    have h2 : ∀ a, finrank ℂ (T a ⟶ 𝟙_ Q) = if a = a₀ then 1 else 0 := fun a => by
      rw [(Linear.homCongr ℂ (Iso.refl (T a)) e').finrank_eq]
      split_ifs with h
      · rw [h]
        exact finrank_end_simple ℂ _
      · exact finrank_hom_simple_eq_zero ℂ ⟨fun f => h (hinj' _ _ ⟨f⟩)⟩
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [h2, if_neg ha, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), h2, if_pos rfl, mul_one,
      (Linear.homCongr ℂ (Iso.refl (S i)) e).finrank_eq]
    split_ifs with h
    · obtain rfl : i = i₀ := by
        obtain ⟨w, s, hs⟩ := i
        obtain rfl : _ = w := h
        cases s
        · rfl
        · exact (of_decide_eq_false (hs rfl) rfl).elim
      exact finrank_end_simple ℂ _
    · exact finrank_hom_simple_eq_zero ℂ ⟨fun f => h (by rw [hinj _ _ ⟨f⟩])⟩
  · intro i a
    rw [Finset.sum_congr rfl fun j _ => by rw [mul_comm, if_congr eq_comm rfl rfl], sum_fibre,
      sum_fibre]
    have h2 : ∀ j, finrank ℂ (S j ⟶ S i ⊗ X) = if IsStep i.1.1 j.1.1 then
        if decide (i.1.1 l = 0) = false → decide (j.1.1 l = 0) = false → i.2.1 = j.2.1 then 1 else 0
        else 0 := fun j => by
      rw [← ite_and]
      refine (hL.finrank_hom_step (hmI i) (hmI j)).trans (if_congr ?_ rfl rfl)
      exact (isStep_signedWeight (hsI i) (hsI j)).trans (and_congr_right' (imp_congr
        decide_eq_false_iff_not.symm (imp_congr_left decide_eq_false_iff_not.symm)))
    have h3 : ∀ j, finrank ℂ (T a ⟶ T j ⊗ Y oneBox) = if IsStep j.1.1 a.1.1 then
        if decide (j.1.1 l = 0) = true → decide (a.1.1 l = 0) = true → j.2.1 = a.2.1 then 1 else 0
        else 0 := fun j => by
      rw [← h1, ← ite_and]
      refine (hY'.finrank_hom_box ℂ (hmJ j) (hmJ a)).trans (if_congr ?_ rfl rfl)
      exact (adjacent_orthDiagram _ _ hl' (hsJ j) (hsJ a)).trans (and_congr_right' (imp_congr
        decide_eq_true_iff.symm (imp_congr_left decide_eq_true_iff.symm)))
    simp only [h2, h3]
    split_ifs
    · exact sum_signs _ _ _ _ i.2.2 a.2.2
    · simp

end Count

end TubaWenzl
