/-
Combinations of membranes and dots for a piece of foam in other closed webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.SurroundingRatio
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.FrameFoams
import Canon.Lemmas.FoamCategories.Sl2.Webs.Pieces

/-!
# From one closed web to others

Let two closed webs show the same web in a frame, and let both be changed there in the same way.
The entries of the matrices of a piece of foam between them and between the changed webs differ by
factors that are the same for all pieces, and so for all combinations of membranes and dots.  A
combination that gives a piece in one closed web therefore gives it in all closed webs whose pairs
of heights are seen in the first one.

* `FoamCat.Sl2.exists_hasMatrix_of_mem_frameFoams`: the matrices of a combination.
* `FoamCat.Sl2.HasMatrix.transfer`: **from one closed web to others.**
-/

open GlFoam GlFoam.Brick FoamBetween
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m L a : ℕ} {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2} {U : Set (ℝ × ℝ)}
  {H₀ H G₀ G : ℤ × ℤ →₀ ℤ}

/-- The matrices of a combination in two closed webs that show the same webs in a frame: an entry
changes like those of all pieces of foam in a disc. -/
theorem exists_hasMatrix_of_mem_frameFoams (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (hU : IsLadderDisc m L a U) (h : SameRows m L a H₀ G₀) (hG : G + H₀ = G₀ + H)
    {F : FreeAlgebra (SymPoly 2 ℤ) Move} (hF : F ∈ frameFoams m L H₀ H) :
    F ∈ frameFoams m L G₀ G ∧ ∃ (M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K)
      (M' : Matrix (HeightFamily G₀ 2) (HeightFamily G 2) K), HasMatrix φ F M ∧ HasMatrix φ F M' ∧
        (∀ c₀ c, (∀ (P : LocalTerm 2) (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U V →
          familyMatrix φ g V c₀ c = 0) → M' c₀ c = 0) ∧
        ∀ b₀ b c₀ c (k : K), (∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H))
          (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U W → P.IsRealizedBy U V →
            familyMatrix φ g V c₀ c = k * familyMatrix φ g W b₀ b) → M' c₀ c = k * M b₀ b := by
  rw [frameFoams, frameValues, Submodule.map_span] at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨_, ⟨l, T, e, s, k, hT, hl, hs, rfl⟩, rfl⟩ := hF
    obtain ⟨Q, hQ⟩ := hT.exists_piece hU subset_rfl h.straight hl
    obtain ⟨T₁, D₁, hT₁, hD₁, e₁⟩ := hQ H₀ H ⟨h.straight, h.straight, fun _ _ _ _ _ _ => rfl⟩
      (add_comm _ _)
    obtain ⟨T₂, D₂, hT₂, hD₂, e₂⟩ := hQ G₀ G h hG
    refine ⟨⟨_, Submodule.subset_span ⟨l, T₂, e, s, k, hT₂, hl, hs, rfl⟩, rfl⟩,
      φ s.1 • familyMatrix φ g D₁, φ s.1 • familyMatrix φ g D₂, (hT₁.hasMatrix hφ hg e₁).smul s,
      (hT₂.hasMatrix hφ hg e₂).smul s, fun c₀ c h => ?_, fun b₀ b c₀ c k h => ?_⟩
    · rw [Matrix.smul_apply, h Q D₂ hD₂, smul_zero]
    · rw [Matrix.smul_apply, Matrix.smul_apply, h Q D₁ D₂ hD₁ hD₂, smul_eq_mul, smul_eq_mul]
      ring
  | zero => exact ⟨zero_mem _, 0, 0, .zero, .zero, by simp, by simp⟩
  | add F F' _ _ h h' =>
    obtain ⟨hF, M, N, h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨hF', M', N', h₁', h₂', h₃', h₄'⟩ := h'
    refine ⟨add_mem hF hF', M + M', N + N', h₁.add h₁', h₂.add h₂', fun c₀ c h => ?_,
      fun b₀ b c₀ c k h => ?_⟩
    · rw [Matrix.add_apply, h₃ _ _ h, h₃' _ _ h, add_zero]
    · rw [Matrix.add_apply, Matrix.add_apply, h₄ _ _ _ _ _ h, h₄' _ _ _ _ _ h, mul_add]
  | smul t F _ h =>
    obtain ⟨hF, M, N, h₁, h₂, h₃, h₄⟩ := h
    refine ⟨Submodule.smul_mem _ t hF, t • M, t • N, h₁.zsmul t, h₂.zsmul t, fun c₀ c h => ?_,
      fun b₀ b c₀ c k h => ?_⟩
    · rw [Matrix.smul_apply, h₃ _ _ h, smul_zero]
    · rw [Matrix.smul_apply, Matrix.smul_apply, h₄ _ _ _ _ _ h, mul_smul_comm]

/-- A pair of heights that is another one outside a frame is seen in every closed web that shows the
same web there and in which the other one is seen. -/
theorem exists_family (h : SameRows m L a H G) (hH : AgreeOutside m L G₀ G) (hG : G + H₀ = G₀ + H)
    {c₀ : HeightFamily G₀ 2} {c : HeightFamily G 2} (hc : IsOutside m L c₀.1 c.1)
    {b₀ : HeightFamily H₀ 2} (hb : ∀ x (i j : ℤ), 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      b₀.1 x (i, j) - b₀.1 x (0, 0) = c₀.1 x (i, j) - c₀.1 x (0, 0)) :
    ∃ b : HeightFamily H 2, IsOutside m L b₀.1 b.1 ∧ ∀ x (i j : ℤ), 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      b.1 x (i, j) - b.1 x (0, 0) = c.1 x (i, j) - c.1 x (0, 0) := by
  have hH' : H = H₀ + (G - G₀) := by rw [← add_sub_assoc, add_comm H₀, hG, add_sub_cancel_left]
  have h00 : ∀ x, c.1 x (0, 0) = c₀.1 x (0, 0) := fun x => hc x 0 0 (by simp)
  refine ⟨⟨fun x => b₀.1 x + (c.1 x - c₀.1 x), ?_, fun x s => ?_⟩, fun x i j hij => ?_,
    fun x i j hi hi' hj hj' => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, b₀.2.1, c.2.1, c₀.2.1, hH']
  · have hs := leftBrick_cases s
    obtain ⟨⟨i, j⟩, hr⟩ : ∃ z, rightBrick s = z := ⟨_, rfl⟩
    obtain ⟨⟨i', j'⟩, hl⟩ : ∃ z, leftBrick s = z := ⟨_, rfl⟩
    rw [hr, hl] at hs
    simp only [Prod.mk.injEq] at hs
    simp only [jump, hr, hl, Finsupp.add_apply, Finsupp.sub_apply]
    by_cases hin : (0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j ≤ L) ∧ 0 ≤ i' ∧ i' ≤ m ∧ 0 ≤ j' ∧ j' ≤ L
    · have e₁ := h.sub_eq i j (by omega) (by omega) (by omega) (by omega)
      have e₂ := h.sub_eq i' j' (by omega) (by omega) (by omega) (by omega)
      have e₃ := hb x i j (by omega) (by omega) (by omega) (by omega)
      have e₄ := hb x i' j' (by omega) (by omega) (by omega) (by omega)
      have := c.2.2 x s
      simp only [jump, hr, hl] at this
      rw [show H (i', j') - H (i, j) = G (i', j') - G (i, j) by linarith]
      rcases this with this | this
      · left
        linarith
      · right
        linarith
    · have e₁ := hH i j (by omega)
      have e₂ := hH i' j' (by omega)
      have e₃ := hc x i j (by omega)
      have e₄ := hc x i' j' (by omega)
      have := b₀.2.2 x s
      simp only [jump, hr, hl] at this
      rw [hH', Finsupp.add_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.sub_apply, e₁, e₂,
        e₃, e₄]
      simpa using this
  · simp only [Finsupp.add_apply, Finsupp.sub_apply, hc x i j hij, sub_self, add_zero]
  · simp only [Finsupp.add_apply, Finsupp.sub_apply, h00]
    have := hb x i j hi hi' hj hj'
    linarith

/-- If the same change is made inside a frame to two closed webs with the same rows there, the
results have the same rows. -/
theorem SameRows.of_add_eq (h₀ : SameRows m L a H₀ G₀) (hH : AgreeOutside m L H₀ H)
    (hG : G + H₀ = G₀ + H) : AgreeOutside m L G₀ G ∧ SameRows m L a H G := by
  have hG' : G = G₀ + (H - H₀) := by rw [← add_sub_assoc, ← hG, add_sub_cancel_right]
  have hGG : AgreeOutside m L G₀ G := fun i j hij => by
    rw [hG', Finsupp.add_apply, Finsupp.sub_apply, hH i j hij, sub_self, add_zero]
  refine ⟨hGG, h₀.straight.congr hH, h₀.straight'.congr hGG, fun i j hi hi' hj hj' => ?_⟩
  have := h₀.sub_eq i j hi hi' hj hj'
  rw [hG']
  simp only [Finsupp.add_apply, Finsupp.sub_apply]
  linarith

/-- **From one closed web to others**: a combination with the matrix of a piece of foam in a closed
web to which all colourings of a second one go on has the matrix of the piece in the second one. -/
theorem HasMatrix.transfer (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (hU : IsLadderDisc m L a U)
    (h₀ : SameRows m L a H₀ G₀) (hH : AgreeOutside m L H₀ H) (hG : G + H₀ = G₀ + H)
    (hext : ∀ c₀ : HeightFamily G₀ 2, ∃ b₀ : HeightFamily H₀ 2, ∀ x (i j : ℤ), 0 ≤ i → i ≤ m →
      0 ≤ j → j ≤ L → b₀.1 x (i, j) - b₀.1 x (0, 0) = c₀.1 x (i, j) - c₀.1 x (0, 0))
    {F : FreeAlgebra (SymPoly 2 ℤ) Move} (hF : F ∈ frameFoams m L H₀ H) {P : LocalTerm 2}
    {W : FoamBetween (web H₀) (web H)} {V : FoamBetween (web G₀) (web G)} (hW : P.IsRealizedBy U W)
    (hV : P.IsRealizedBy U V) (h : HasMatrix φ F (familyMatrix φ g W)) :
    F ∈ frameFoams m L G₀ G ∧ HasMatrix φ F (familyMatrix φ g V) := by
  obtain ⟨hGG, hs⟩ := h₀.of_add_eq hH hG
  obtain ⟨hF', M, M', hM, hM', hzero, hmul⟩ := exists_hasMatrix_of_mem_frameFoams hφ hg hU h₀ hG hF
  refine ⟨hF', ?_⟩
  convert hM'
  ext c₀ c
  by_cases ho : IsOutside m L c₀.1 c.1
  · obtain ⟨b₀, hb₀⟩ := hext c₀
    obtain ⟨b, hb, hbc⟩ := exists_family hs hGG hG ho hb₀
    obtain ⟨κ, hκ, hD⟩ := SameRows.exists_ratio hU hH hGG h₀ hs hb ho hb₀ hbc
    have hφ' := injective_of_ne hφ
    have hb₁ := (hg.isSpecialUnit hφ' b₀).2
    have hb₂ := (hg.isSpecialUnit hφ' b).2
    have hD' : ∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H))
        (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U W → P.IsRealizedBy U V →
          familyMatrix φ g V c₀ c = specialValue φ κ * specialValue φ (g G c) /
            specialValue φ (g G₀ c₀) * specialValue φ (g H₀ b₀) / specialValue φ (g H b) *
              familyMatrix φ g W b₀ b := fun P W V hW hV => by
      have e : foamEntry φ V c₀ c = specialValue φ κ * foamEntry φ W b₀ b :=
        (congrArg (specialValue φ) (hD P W V hW hV)).trans
          (specialValue_mul (hκ φ hφ).1 (colourMatrix_mem_specialisable hφ' W _ _))
      rw [familyMatrix, familyMatrix, e]
      field_simp
    rw [hD' P W V hW hV, hmul b₀ b c₀ c _ hD', hM.unique h]
  · have h0 : ∀ (P : LocalTerm 2) (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U V →
        familyMatrix φ g V c₀ c = 0 := fun P V hV => by
      have e : foamEntry φ V c₀ c = 0 := (congrArg (specialValue φ) (by_contra fun hne =>
        ho (h₀.straight'.isOutside hU hGG hV hne))).trans (specialiseHom φ).map_zero
      rw [familyMatrix, e, zero_mul, zero_div]
    rw [h0 P V hV, hzero c₀ c h0]

end FoamCat.Sl2
