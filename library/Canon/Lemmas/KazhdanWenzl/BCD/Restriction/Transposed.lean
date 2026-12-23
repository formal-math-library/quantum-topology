/-
A labelled category with rows and columns of the diagrams exchanged.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Chain
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transpose

/-!
# The transposed labelling

Reading every label as its transpose gives the same category a second labelling, whose power
tower has the transposed parameters: the first rows become first columns.

* `TubaWenzl.IsBoxRuleLabelling.transpose`: the second labelling.
* `TubaWenzl.Tower.transpose`: the same tower over the transposed parameters.
* `TubaWenzl.Tower.IsLabelled.exists_transpose`: the two together.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl

/-- Transposing keeps adjacency of diagrams. -/
theorem adjacent_transpose_iff (μ ν : YoungDiagram) :
    Adjacent μ.transpose ν.transpose ↔ Adjacent μ ν := by
  simp only [Adjacent, YoungDiagram.card_transpose, YoungDiagram.transpose_le_iff]

/-- A single box is its own transpose. -/
theorem oneBox_transpose : oneBox.transpose = oneBox :=
  YoungDiagram.ext (by decide)

/-- A row of two transposes to a column of two. -/
theorem twoRow_transpose : twoRow.transpose = twoCol :=
  YoungDiagram.ext (by decide)

/-- A column of two transposes to a row of two. -/
theorem twoCol_transpose : twoCol.transpose = twoRow :=
  YoungDiagram.ext (by decide)

/-- Reading labels as transposes gives a box-rule labelling again. -/
theorem IsBoxRuleLabelling.transpose {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [MonoidalCategory C] {S : Set YoungDiagram} {Y : YoungDiagram → C}
    (h : IsBoxRuleLabelling S Y) :
    IsBoxRuleLabelling (YoungDiagram.transpose ⁻¹' S) fun μ => Y μ.transpose := by
  obtain ⟨h0, h1, ⟨u⟩, hsimple, huniq, hrule⟩ := h
  have hb : (⊥ : YoungDiagram).transpose = ⊥ :=
    YoungDiagram.eq_bot_of_card_eq_zero (by rw [YoungDiagram.card_transpose, YoungDiagram.card_bot])
  refine ⟨?_, ?_, ⟨u ≪≫ eqToIso (congrArg Y hb.symm)⟩, fun μ hμ => hsimple _ hμ,
    fun Z hZ => ?_, fun μ hμ => ?_⟩
  · show (⊥ : YoungDiagram).transpose ∈ S
    rwa [hb]
  · show oneBox.transpose ∈ S
    rwa [oneBox_transpose]
  · obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, hμu⟩ := huniq Z hZ
    refine ⟨μ.transpose, ⟨?_, ⟨e ≪≫ eqToIso (congrArg Y μ.transpose_transpose.symm)⟩⟩, ?_⟩
    · show μ.transpose.transpose ∈ S
      rwa [YoungDiagram.transpose_transpose]
    · rintro ν ⟨hν, hνe⟩
      rw [← hμu _ ⟨hν, hνe⟩, YoungDiagram.transpose_transpose]
  · obtain ⟨hb, ⟨e⟩⟩ := hrule _ hμ
    let g : {ν // ν ∈ YoungDiagram.transpose ⁻¹' S ∧ Adjacent μ ν} ≃
        {ν // ν ∈ S ∧ Adjacent μ.transpose ν} :=
      { toFun := fun ν => ⟨ν.1.transpose, ν.2.1, (adjacent_transpose_iff _ _).2 ν.2.2⟩
        invFun := fun ν => ⟨ν.1.transpose, by
          refine ⟨show ν.1.transpose.transpose ∈ S by
            rw [YoungDiagram.transpose_transpose]; exact ν.2.1, ?_⟩
          rw [← adjacent_transpose_iff, YoungDiagram.transpose_transpose]
          exact ν.2.2⟩
        left_inv := fun ν => Subtype.ext ν.1.transpose_transpose
        right_inv := fun ν => Subtype.ext ν.1.transpose_transpose }
    have hb' : HasBiproduct fun ν : {ν // ν ∈ YoungDiagram.transpose ⁻¹' S ∧ Adjacent μ ν} =>
        Y ν.1.transpose :=
      ⟨⟨⟨(getBiproductData fun ν : {ν // ν ∈ S ∧ Adjacent μ.transpose ν} =>
          Y ν.1).bicone.whisker g,
        (Bicone.whiskerIsBilimitIff _ g).symm (getBiproductData _).isBilimit⟩⟩⟩
    exact ⟨hb', ⟨whiskerLeftIso _ (eqToIso (congrArg Y oneBox_transpose)) ≪≫ e ≪≫
      (biproduct.whiskerEquiv g fun _ => Iso.refl _).symm⟩⟩

/-- The same tower over the transposed parameters. -/
def Tower.transpose {k : Type w} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
    [∀ n, Algebra k (A n)] (T : Tower P A) : Tower P.transpose A :=
  { T with skein := by simpa using T.skein }

namespace Tower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {P : Param k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A power tower is one over the transposed parameters too. -/
theorem exists_isPowerTower_transpose {X X' : C} (hX : X' = X)
    {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}
    (hT : T.IsPowerTower p γ) : ∃ (p' : ExactPairing X' X')
      (T' : Tower P.transpose fun n => End (lpow X' n)), T'.IsPowerTower p' γ := by
  subst hX
  exact ⟨p, T.transpose, hT.incl_eq, hT.g_eq, hT.e_eq, hT.loop⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The transposed labelling with its tower.** -/
theorem IsLabelled.exists_transpose {S : Set YoungDiagram} {Y : YoungDiagram → C}
    {T : Tower P fun n => End (lpow (Y oneBox) n)} {p : ExactPairing (Y oneBox) (Y oneBox)}
    {γ : k} (c : T.IsLabelled p γ S) :
    ∃ (p' : ExactPairing (Y oneBox.transpose) (Y oneBox.transpose))
      (T' : Tower P.transpose fun n => End (lpow (Y oneBox.transpose) n)),
      IsLabelled (Y := fun μ => Y μ.transpose) T' p' γ (YoungDiagram.transpose ⁻¹' S) := by
  obtain ⟨p', T', hT'⟩ := exists_isPowerTower_transpose (congrArg Y oneBox_transpose) c.power
  have hlow : IsConnectedBelow (YoungDiagram.transpose ⁻¹' S) := fun μ hμ h => by
    obtain ⟨ν, hν, hle, hc⟩ := c.lower _ hμ (by rwa [YoungDiagram.card_transpose])
    refine ⟨ν.transpose, by rwa [Set.mem_preimage, ν.transpose_transpose], ?_, ?_⟩
    · exact μ.transpose_transpose ▸ YoungDiagram.transpose_mono hle
    · rwa [YoungDiagram.card_transpose] at hc ⊢
  refine ⟨p', T', c.labelling.transpose, hlow, hT', c.scale_ne, fun h => c.q_sq_ne ?_, ?_⟩
  · rw [Param.transpose_q, neg_sq, inv_pow] at h
    rw [← inv_inv ((P.q : k) ^ 2), h]
    norm_num
  · have key : ∀ X' A B : C, X' = Y oneBox → A = Y twoCol → B = Y twoRow →
        HasEigenvalues X' A B (γ * P.transpose.q) (-γ * (P.transpose.q : k)⁻¹)
          (γ * (P.transpose.r : k)⁻¹) := by
      rintro _ _ _ rfl rfl rfl
      rw [Param.transpose_q, inv_neg, inv_inv, neg_mul_neg, mul_neg, ← neg_mul,
        Param.transpose_r]
      exact ⟨c.eigenvalues.2.1, c.eigenvalues.1, c.eigenvalues.2.2⟩
    exact key _ _ _ (congrArg Y oneBox_transpose) (congrArg Y twoRow_transpose)
      (congrArg Y twoCol_transpose)

end Tower

end TubaWenzl
