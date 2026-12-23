/-
The eigenvalues of the braiding determine the fusion categories of type B.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Columns
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Categorification
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Descent
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Labelling
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Weights

/-!
# Fusion categories of type B

A category whose simple objects are labelled by weights of `SO(2n+1)` becomes one labelled by Young
diagrams with the one-box rule when its objects get a sign, and such categories are determined by
the eigenvalues of the braiding on the tensor square of the generator.

* `TubaWenzl.exists_equivalence_loopsB`: so are the categories labelled by weights of `SO(2n+1)`.
* `TubaWenzl.exists_equivalence_weightsB`, `TubaWenzl.exists_equivalence_weightsB_one`: the same for
  `𝔰𝔬_{2n+1}` with `n ≥ 2` and for `𝔰𝔬₃`, with the weights written out.
-/

open CategoryTheory KazhdanWenzl MonoidalCategory TensorCat TensorCat.RepParity YoungDiagram

universe w v u

namespace TubaWenzl

open BraidedCategorification

variable {n M : ℕ} {two : Bool}

/-- For `n ≥ 2` the loops are the weights whose last entry is not zero. -/
theorem last_ne_zero_iff_mem_loopsB (hn : 1 < n) {x : Fin n → ℤ} (hx : x ∈ weightsB n two M) :
    x ∈ {x : Fin n → ℤ | x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0} ↔ x ∈ loopsB n two M := by
  refine ⟨fun h0 => ⟨fun i hi => h0 ?_, fun h1 => absurd h1 hn.ne'⟩, fun h0 => h0.1 _⟩
  have := hx.1 i ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ (by rw [Fin.le_def]; simp only []; omega)
  rw [hi] at this
  exact le_antisymm this.2 this.1

/-- The loops for `𝔰𝔬₃`. -/
theorem lt_iff_mem_loopsB_one {last : Bool} {x : Fin 1 → ℤ} (hx : x ∈ weightsB 1 (!last) M) :
    x ∈ {x : Fin 1 → ℤ | 0 < x 0 ∧ (last = false → x 0 < M)} ↔ x ∈ loopsB 1 (!last) M := by
  have h0 := (hx.1 0 0 le_rfl).1
  have h1 := (hx.2 0 0 rfl).2
  simp only [loopsB, Set.mem_ofPred_eq, Fin.forall_fin_one, forall_const, Bool.not_eq_true']
  exact and_congr (by omega) (forall_congr' fun _ => by omega)

/-- The weight of a column. -/
theorem oddWeight_colDiagram (j : ℕ) (i : Fin n) : oddWeight n (colDiagram j) i =
    (if (i : ℕ) < j then 1 else 0) - if 2 * n - i < j then 1 else 0 := by
  have h : ∀ l, (colDiagram j).rowLen l = if l < j then 1 else 0 := fun l =>
    rowLen_eq_of_forall fun m => by
      rw [mem_colDiagram]
      split_ifs <;> simp only [] <;> omega
  rw [oddWeight, h, h]
  split_ifs <;> rfl

/-- The weight of the row of two boxes. -/
theorem oddWeight_twoRow (hn : 1 ≤ n) : oddWeight n twoRow = Pi.single ⟨0, hn⟩ 2 :=
  funext fun i => by
    have h : ∀ l, (colHook 0).rowLen l = if l = 0 then 2 else 0 := fun l =>
      rowLen_eq_of_forall fun m => by
        rw [mem_colHook, Prod.mk.injEq]
        split_ifs <;> simp only [] <;> omega
    rw [← colHook_zero, oddWeight, h, h, single_apply_val, if_neg (by omega : ¬2 * n - (i : ℕ) = 0)]
    split_ifs <;> rfl

/-- The eigenvalues on the diagrams of two boxes differ. -/
theorem eigenvalue_ne_of_labelSetB {S : Set YoungDiagram} (hn : 1 ≤ n)
    (hM : (if two then 3 else 2) ≤ M)
    (hS : 3 ≤ M ∧ S = completedLabels (2 * n + 1) M ∨ S = orthoSymplecticLabels (2 * n + 1) M)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C]
    [IsSemisimple C] [BraidedCategory C] {Y : YoungDiagram → C} (h : IsBoxRuleLabelling S Y)
    {a b c : ℂ} (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c) : a ≠ b := by
  have hN : 3 ≤ 2 * n + 1 := by omega
  rcases hS with ⟨hM3, rfl⟩ | rfl
  · have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) hN hM3
    have hsub : ∀ {μ}, μ ∈ labelSet true true (2 * n + 1) M → μ ∈ completedLabels (2 * n + 1) M :=
      fun h => orthogonalLabels_subset_completedLabels _ _ h
    obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
    exact h.eigenvalue_ne ℂ (hsub h₂) (hsub h₁₁) (Or.inr (Or.inr ⟨hsub (h3 _ (by decide)),
      hsub (h3 _ (by decide)), hsub (h3 _ (by decide))⟩)) he
  · rw [← labelSet_true_false] at h
    rcases eq_or_lt_of_le (show 2 ≤ M from le_trans (by split_ifs <;> decide) hM) with rfl | hM3
    · exact eigenvalue_ne_twoColumns (by omega) (fun _ => hN) h he
    · have h3 := forall_card_three_mem_labelSet (o := true) (o' := false) hN hM3
      obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
      exact h.eigenvalue_ne ℂ h₂ h₁₁ (Or.inr (Or.inr ⟨h3 _ (by decide), h3 _ (by decide),
        h3 _ (by decide)⟩)) he

variable {A : Type w} [Ring A] {B : Set A} (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B)

/-- **Type B.**  Categorifications with matching labels by weights of `SO(2n+1)` and the same
eigenvalues of the braiding are braided equivalent. -/
theorem exists_equivalence_loopsB (hn : 1 ≤ n) (hM : (if two then 3 else 2) ≤ M)
    {L : (Fin n → ℤ) → 𝒞.C} {X : 𝒞.C} [Simple X]
    (hL : IsVectorLabelling (weightsB n two M) (loopsB n two M) L X)
    {L' : (Fin n → ℤ) → 𝒞'.C} {X' : 𝒞'.C} [Simple X']
    (hL' : IsVectorLabelling (weightsB n two M) (loopsB n two M) L' X')
    (hval : ∀ x ∈ weightsB n two M, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) =
      GrothendieckRing.mk (L' x))
    {Y Z : 𝒞.C} {Y' Z' : 𝒞'.C} (hY : Nonempty (Y ≅ L (oddWeight n twoRow)))
    (hZ : Nonempty (Z ≅ L (oddWeight n twoCol))) (hY' : Nonempty (Y' ≅ L' (oddWeight n twoRow)))
    (hZ' : Nonempty (Z' ≅ L' (oddWeight n twoCol))) {a b c : ℂ} (h : HasEigenvalues X Y Z a b c)
    (h' : HasEigenvalues X' Y' Z' a b c) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  have := 𝒞'.isTensor
  have := 𝒞'.isSemisimple
  have := 𝒞.isTensor.monoidalPreadditiveB
  have := 𝒞.isTensor.monoidalLinear
  have := 𝒞'.isTensor.monoidalPreadditiveB
  have := 𝒞'.isTensor.monoidalLinear
  obtain ⟨S, σ, hS0, hS⟩ := exists_isLabelSetB hn hM
  have hlab := hL.isBoxRuleLabelling hn hS
  have hlab' := hL'.isBoxRuleLabelling hn hS
  have hook : hookThree ∈ S := colHook_one ▸ (hS.colHook (j := 1) (by omega)).1
  have hdet : IsDetermined.{w, v, max u v} (signBasis ℂ B) S :=
    isDetermined_fusion (N := 2 * n + 1) (M := M)
      (hS0.elim (fun h => Or.inr (Or.inl (h.2.trans (completedLabels_eq_union _ _))))
        fun h => Or.inr (Or.inr (Or.inl h))) hook
  have hval' : ∀ μ ∈ S, 𝒞'.withSign.iso.1 (𝒞.withSign.iso.1.symm
      (GrothendieckRing.mk (signLabel σ L μ))) = GrothendieckRing.mk (signLabel σ L' μ) :=
    fun μ hμ => by
      rw [signLabel, ← 𝒞.withSign_iso_single (RingEquiv.apply_symm_apply 𝒞.iso.1 _),
        RingEquiv.symm_apply_apply]
      exact 𝒞'.withSign_iso_single (hval _ ((hS.mem_iff μ).1 hμ).2) _
  -- the objects of the small diagrams
  have h1 : σ oneBox = oneBox := colDiagram_one ▸ (hS.colDiagram (j := 1) (by omega)).2
  have h2 : σ twoRow = twoRow := colHook_zero ▸ (hS.colHook (j := 0) (by omega)).2
  have h11 : σ twoCol = twoCol := colDiagram_two ▸ (hS.colDiagram (j := 2) (by omega)).2
  have hN := (hS.colDiagram (le_refl (2 * n + 1))).2
  have c1 : signChar ℂ = signChar ℂ ^ oneBox.card := (pow_one _).symm
  have c2 : (1 : ℤˣ →* ℂ) = signChar ℂ ^ 2 := by rw [pow_two, signChar_mul_signChar]
  have cN : signChar ℂ = signChar ℂ ^ (colDiagram (2 * n + 1)).card := by
    rw [card_colDiagram, pow_succ, pow_mul, ← c2, one_pow, one_mul]
  have e1 := nonempty_iso_signLabel (L := L) h1 c1 (oddWeight_oneBox hn ▸ hL.nonempty_iso_single hn)
  have e1' := nonempty_iso_signLabel (L := L') h1 c1
    (oddWeight_oneBox hn ▸ hL'.nonempty_iso_single hn)
  have he := h.scalarAction.of_iso e1.some (nonempty_iso_signLabel h2 c2 hY).some
    (nonempty_iso_signLabel h11 c2 hZ).some
  have he' := h'.scalarAction.of_iso e1'.some (nonempty_iso_signLabel h2 c2 hY').some
    (nonempty_iso_signLabel h11 c2 hZ').some
  have := isSemisimple_action ℂ (C := 𝒞.C)
  have := isTensor_action ℂ (C := 𝒞.C)
  have := isTensor_action ℂ (C := 𝒞'.C)
  have hab := eigenvalue_ne_of_labelSetB hn hM hS0 hlab he
  obtain ⟨F, _, hF, e⟩ := hdet 𝒞.withSign 𝒞'.withSign _ _ hlab hlab' hval' a b c he he'
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := id hF
  -- the equivalence keeps the unit with the sign, the object of the longest column
  have eN := hlab.exists_iso_colDiagram F hlab' e (fun j hj => (hS.colDiagram hj).1)
    (fun j hj => (hS.colHook (by omega)).1) he he' hab (le_refl (2 * n + 1))
  have hw : oddWeight n (colDiagram (2 * n + 1)) = 0 := funext fun i => by
    rw [oddWeight_colDiagram, if_pos (by omega), if_pos (by omega), sub_self]
    rfl
  have u := nonempty_iso_signLabel hN cN (hw.symm ▸ hL.unit)
  have u' := nonempty_iso_signLabel hN cN (hw.symm ▸ hL'.unit)
  obtain ⟨G, hG, hGE, hGX⟩ := exists_equivalence_of_sign ℂ F hF
    (F.mapIso u.some ≪≫ eN.some ≪≫ u'.some.symm)
  exact ⟨G, hG, hGE, hGX X X' ⟨F.mapIso e1.some ≪≫ e.some ≪≫ e1'.some.symm⟩⟩

variable {𝒞 𝒞'}

/-- The loops matter at labels only. -/
theorem IsVectorLabelling.congr_loop {S loop loop' : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → 𝒞.C}
    {X : 𝒞.C} (hL : IsVectorLabelling S loop L X) (h : ∀ x ∈ S, x ∈ loop ↔ x ∈ loop') :
    IsVectorLabelling S loop' L X :=
  ⟨hL.zero_mem, hL.unit, hL.simple, hL.existsUnique, fun x hx y hy => by
    classical
    rw [hL.finrank_hom x hx y hy]
    exact if_congr Iff.rfl (if_congr (h x hx) rfl rfl) rfl⟩

/-- **Type B**, the Lie algebra `𝔰𝔬_{2n+1}` for `n ≥ 2`. -/
theorem exists_equivalence_weightsB (hn : 1 < n) (hM : (if two then 3 else 2) ≤ M)
    {L : (Fin n → ℤ) → 𝒞.C} {X : 𝒞.C} [Simple X]
    (hL : IsVectorLabelling (weightsB n two M) {x | x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0} L X)
    {L' : (Fin n → ℤ) → 𝒞'.C} {X' : 𝒞'.C} [Simple X']
    (hL' : IsVectorLabelling (weightsB n two M) {x | x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0} L' X')
    (hval : ∀ x ∈ weightsB n two M, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) =
      GrothendieckRing.mk (L' x))
    {Y Z : 𝒞.C} {Y' Z' : 𝒞'.C} (hY : Nonempty (Y ≅ L (Pi.single ⟨0, hn.le⟩ 2)))
    (hZ : Nonempty (Z ≅ L (Pi.single ⟨0, hn.le⟩ 1 + Pi.single ⟨1, hn⟩ 1)))
    (hY' : Nonempty (Y' ≅ L' (Pi.single ⟨0, hn.le⟩ 2)))
    (hZ' : Nonempty (Z' ≅ L' (Pi.single ⟨0, hn.le⟩ 1 + Pi.single ⟨1, hn⟩ 1)))
    {a b c : ℂ} (h : HasEigenvalues X Y Z a b c) (h' : HasEigenvalues X' Y' Z' a b c) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  have hw : oddWeight n twoCol = Pi.single ⟨0, hn.le⟩ 1 + Pi.single ⟨1, hn⟩ 1 :=
    funext fun i => by
      rw [← colDiagram_two, oddWeight_colDiagram, Pi.add_apply, single_apply_val,
        single_apply_val, if_neg (by omega : ¬2 * n - (i : ℕ) < 2)]
      simp only []
      split_ifs <;> omega
  rw [← oddWeight_twoRow hn.le] at hY hY'
  rw [← hw] at hZ hZ'
  exact exists_equivalence_loopsB 𝒞 𝒞' hn.le hM (hL.congr_loop fun x => last_ne_zero_iff_mem_loopsB
    hn) (hL'.congr_loop fun x => last_ne_zero_iff_mem_loopsB hn) hval hY hZ hY' hZ' h h'

/-- **Type B of rank one**, the Lie algebra `𝔰𝔬₃`. -/
theorem exists_equivalence_weightsB_one {last : Bool} (hM : (if last then 2 else 3) ≤ M)
    {L : (Fin 1 → ℤ) → 𝒞.C} {X : 𝒞.C} [Simple X]
    (hL : IsVectorLabelling {x | 0 ≤ x 0 ∧ x 0 ≤ M} {x | 0 < x 0 ∧ (last = false → x 0 < M)} L X)
    {L' : (Fin 1 → ℤ) → 𝒞'.C} {X' : 𝒞'.C} [Simple X']
    (hL' : IsVectorLabelling {x | 0 ≤ x 0 ∧ x 0 ≤ M} {x | 0 < x 0 ∧ (last = false → x 0 < M)} L' X')
    (hval : ∀ x ∈ {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 ≤ M},
      𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) = GrothendieckRing.mk (L' x))
    {Y Z : 𝒞.C} {Y' Z' : 𝒞'.C} (hY : Nonempty (Y ≅ L (Pi.single 0 2)))
    (hZ : Nonempty (Z ≅ L (Pi.single 0 1))) (hY' : Nonempty (Y' ≅ L' (Pi.single 0 2)))
    (hZ' : Nonempty (Z' ≅ L' (Pi.single 0 1)))
    {a b c : ℂ} (h : HasEigenvalues X Y Z a b c) (h' : HasEigenvalues X' Y' Z' a b c) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  rw [← weightsB_one (!last)] at hL hL' hval
  have hw : oddWeight 1 twoCol = Pi.single 0 1 := funext fun i => by
    rw [← colDiagram_two, oddWeight_colDiagram, single_apply_val]
    fin_cases i
    rfl
  have hw₂ : oddWeight 1 twoRow = Pi.single 0 2 := oddWeight_twoRow le_rfl
  rw [← hw₂] at hY hY'
  rw [← hw] at hZ hZ'
  exact exists_equivalence_loopsB 𝒞 𝒞' le_rfl (by cases last <;> exact hM)
    (hL.congr_loop fun x => lt_iff_mem_loopsB_one) (hL'.congr_loop fun x => lt_iff_mem_loopsB_one)
    hval hY hZ hY' hZ' h h'

end TubaWenzl
