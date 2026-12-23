/-
The fusion categories of the symplectic quantum groups with two simple objects.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.OrthogonalOne
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Quotient

/-!
# The smallest fusion categories of the symplectic quantum groups

When the order of `q ^ 2` is `2N + 1`, the vector representation of `𝔰𝔭_{2N}` is invertible in the
category of the quantum group, and it generates a category with two simple objects.

* `TubaWenzl.IsVectorFusionCategory.isKauffmanQuotient_of_order`: this category is the quotient of the
  Kauffman category with loop value `1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup Tilting TensorCat

universe v u

namespace TubaWenzl

/-- At the smallest order the alcove has the labels of no box and of one box. -/
theorem alcoveLabels_two_mul_add_one {N : ℕ} (hN : 1 ≤ N) :
    alcoveLabels N (2 * N + 1) = {⊥, oneBox} := by
  have h2 : ¬ 2 ∣ 2 * N + 1 := by omega
  ext μ
  simp only [alcoveLabels, Set.mem_ofPred_eq, if_neg h2, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have h01 := μ.rowLen_anti 0 1 zero_le_one
    exact YoungDiagram.eq_bot_or_eq_box_of_le_one (YoungDiagram.colLen_le_iff.2 fun h1 => by
      have := YoungDiagram.mem_iff_lt_rowLen.1 h1
      omega) (by omega)
  · rintro (rfl | rfl)
    · simp only [YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot]
      omega
    · obtain ⟨h1, h2, h3, -⟩ := FurtherTheory.AssociatedFusion.lengths_oneBox
      rw [h1, h2, h3]
      omega

/-- A category labelled by no box and by one box has two simple objects, and the one of one box is
invertible. -/
theorem IsBoxRuleLabelling.exists_rankOne {A : Type u} [Category.{v} A] [Abelian A]
    [MonoidalCategory A] {V : A} {L : YoungDiagram → A} (hL : IsBoxRuleLabelling {⊥, oneBox} L)
    (i : L oneBox ≅ V) : Nonempty (V ⊗ V ≅ 𝟙_ A) ∧ IsEmpty (𝟙_ A ≅ V) ∧
      ∀ Y : A, Simple Y → Nonempty (Y ≅ 𝟙_ A) ∨ Nonempty (Y ≅ V) := by
  have hne : (⊥ : YoungDiagram) ≠ oneBox := fun e => by
    have := congrArg YoungDiagram.card e
    rw [YoungDiagram.card_bot] at this
    exact absurd this (by decide)
  refine ⟨?_, ⟨fun e' => ?_⟩, fun Y hY => ?_⟩
  · obtain ⟨_, ⟨j⟩⟩ := hL.2.2.2.2.2 oneBox hL.2.1
    let : Unique {ν // ν ∈ ({⊥, oneBox} : Set YoungDiagram) ∧ Adjacent oneBox ν} :=
      { default := ⟨⊥, hL.1, (YoungDiagram.oneBox_box_iff _).2 (Or.inl rfl)⟩
        uniq := by
          rintro ⟨ν, rfl | rfl, hν⟩
          · rfl
          · rcases (YoungDiagram.oneBox_box_iff _).1 hν with e | e | e
            exacts [absurd e.symm hne, absurd (congrArg YoungDiagram.card e) (by decide),
              absurd (congrArg YoungDiagram.card e) (by decide)] }
    exact ⟨(i ⊗ᵢ i).symm ≪≫ j ≪≫ biproductUniqueIso _ ≪≫ hL.2.2.1.some.symm⟩
  · exact hne (IsBoxRuleLabelling.label_eq hL hL.1 hL.2.1 ⟨hL.2.2.1.some.symm ≪≫ e' ≪≫ i.symm⟩)
  · obtain ⟨μ, ⟨rfl | rfl, ⟨e'⟩⟩, -⟩ := hL.2.2.2.2.1 Y hY
    · exact .inl ⟨e' ≪≫ hL.2.2.1.some.symm⟩
    · exact .inr ⟨e' ≪≫ i⟩

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [BraidedCategory A] [IsSemisimple A] [IsTensor ℂ A]
  {V : A}

/-- If an object with `V ⊗ V ≅ 𝟙` satisfies the Kauffman relations, the braiding of `V` with itself is
the kink value. -/
theorem braiding_eq_of_crossingData (hVV : Nonempty (V ⊗ V ≅ 𝟙_ A)) [ExactPairing V V] {a b c d : ℂ}
    (h : KazhdanWenzl.SelfDual.CrossingData V a b c d) : (β_ V V).hom = c • 𝟙 (V ⊗ V) := by
  obtain ⟨-, c', -, hc', -, -⟩ := exists_rankOne_scalars (k := ℂ) hVV
  have hV := simple_of_tensor_self (k := ℂ) hVV
  have hη : η_ V V ≠ 0 := fun h0 => id_nonzero V <| by
    rw [← KazhdanWenzl.SelfDual.capFirst_cupLast (X := V), KazhdanWenzl.SelfDual.capFirst, h0,
      MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp]
  have h1 := h.coev_braiding
  rw [hc', Linear.comp_smul, Category.comp_id] at h1
  rw [hc', smul_left_injective ℂ hη h1]

/-- The smallest category in terms of an embedding in the category of the quantum group. -/
theorem isKauffmanQuotient_of_embedding_of_order {n : ℕ} (hn : 1 ≤ n) {D : CartanDatum (Fin n)}
    (hD : D.IsSimple) (hcartan : D.cartan = (CartanMatrix.C n).transpose) {s : ℂˣ}
    (hx : Pi.single ⟨0, hn⟩ 1 ∈ D.alcove (orderOf ((s ^ D.index) ^ 2)))
    [BraidedCategory (quantumGroupCategory D (s ^ D.index))]
    {θ : 𝟭 (quantumGroupCategory D (s ^ D.index)) ≅ 𝟭 (quantumGroupCategory D (s ^ D.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon D s θ) {q : ℂ}
    (hq : q = (s ^ D.scaledWeightForm (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1) : ℂˣ))
    (hl : orderOf (q ^ 2) = 2 * n + 1) (F : A ⥤ quantumGroupCategory D (s ^ D.index)) [F.Braided]
    [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (hV : quantumGroupCategory.HasHighestWeight D (s ^ D.index) (Pi.single ⟨0, hn⟩ 1) (F.obj V))
    (hret : ∀ Y : A, ∃ (l : ℕ) (e : Fin l → ℕ) (ι : ∀ j, Y ⟶ BraidRep.tensorPow V (e j))
      (π : ∀ j, BraidRep.tensorPow V (e j) ⟶ Y), ∑ j, ι j ≫ π j = 𝟙 Y) (z : ℂ) :
    IsKauffmanQuotient ℂ V z (-q ^ (2 * n + 1)) 1 := by
  have hq2 : q ^ 2 - 1 ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0, orderOf_one] at hl
    omega
  -- the braiding
  obtain ⟨V₀, hV₀, _, h₀⟩ := exists_crossingData_vector hn hD hcartan hx hθ hq hq2
  obtain ⟨e⟩ := hV.nonempty_iso hD _ hV₀
  obtain ⟨_, h₁⟩ := h₀.exists_of_iso e
  obtain ⟨_, h₂⟩ := h₁.exists_of_map F
  -- the labels
  have hω := typeCWeight_oneBox hn
  obtain ⟨L, hL, ⟨i⟩⟩ := exists_labelling_of_functor_typeC hn hcartan hD (by rwa [hω]) F
    inferInstance inferInstance inferInstance inferInstance inferInstance (by rwa [hω]) hret
  rw [setOf_typeCWeight_mem_alcove hn hD hcartan hq, hl, alcoveLabels_two_mul_add_one hn] at hL
  obtain ⟨hVV, hunit, hall⟩ := hL.exists_rankOne i
  -- the kink value is a sign
  have hr : (-q ^ (2 * n + 1)) ^ 2 = 1 := by
    rw [neg_sq, ← pow_mul, mul_comm, pow_mul, ← hl, pow_orderOf_eq_one]
  have hri : (-q ^ (2 * n + 1))⁻¹ = -q ^ (2 * n + 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, hr])
  have h3 := braiding_eq_of_crossingData hVV h₂
  rw [hri] at h3
  have h4 := isKauffmanQuotient_rankOne (k := ℂ) hVV hunit hall h3 (z := z)
    (by rw [hr, hri, sub_self, sub_self, mul_zero])
  rwa [hri, hr] at h4

/-- When the order of `q ^ 2` is `2N + 1`, the vector representation of `𝔰𝔭_{2N}` is invertible, and
the category that it generates is the quotient of the Kauffman category with loop value `1`. -/
theorem IsVectorFusionCategory.isKauffmanQuotient_of_order {N : ℕ} {q : ℂ}
    (h : IsVectorFusionCategory .C N q V) (hl : orderOf (q ^ 2) = 2 * N + 1) (z : ℂ) :
    IsKauffmanQuotient ℂ V z (-q ^ (2 * N + 1)) 1 := by
  obtain ⟨D, s, hB, θ, F, hF, hD, hcartan, hθ, hx, hq, hF₁, hF₂, hF₃, hF₄, hV⟩ := h.exists_functor
  have hn : 1 ≤ N := h.minParam_le
  have hω : (vectorWeight .C N : Fin N → ℤ) = Pi.single ⟨0, hn⟩ 1 := by
    funext i
    simp [vectorWeight, Pi.single_apply, Fin.ext_iff]
  rw [hω] at hx hq hV
  exact @isKauffmanQuotient_of_embedding_of_order A _ _ _ _ _ _ _ _ _ V N hn D hD hcartan s hx hB θ
    hθ q hq hl F hF hF₁ hF₂ hF₃ hF₄ hV h.exists_retract z

end TubaWenzl
