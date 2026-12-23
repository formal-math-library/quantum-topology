/-
Signs over a cobordism that fit to given signs over the cylinders over its ends.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeSigns

/-!
# Joined signs for given signs at the ends

Signs over the cylinders over the two ends of a cobordism fit together with signs over the
cobordism, also if there is no almost complex structure.
-/

open scoped Manifold Topology BoundedContinuousFunction
open Set Filter MeasureTheory Function

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Cobordism

open InstantonKnot (BorderFunction ImaginaryForm IsGlueing IsMultiple Multiplies Orients
  OrientsMoving Pieces)

set_option maxSynthPendingDepth 3

section Abstract

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {χ : ℤ}

/-- A common factor is moved to the signs of the first pieces. -/
private theorem exists_first (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ₁ : Orients 𝒟₁ σ₁) (hχ : χ * χ = 1)
    (hσ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    ∃ τ, Orients 𝒟₁ τ ∧ Multiplies l P 1 𝒟 σ 𝒟₁ τ 𝒟₂ σ₂ := by
  have hc : IsMultiple χ 𝒟₁ σ₁ ⟨fun S => χ * σ₁ S⟩ := fun _ _ _ _ _ => rfl
  have h1 := h.multiplies_of_isMultiple hσ (.refl _ _) hc (.refl _ _) hχ (one_mul 1)
  rw [one_mul, mul_one, hχ] at h1
  exact ⟨_, hσ₁.of_isMultiple hc hχ, h1⟩

/-- A common factor is moved to the signs of the second pieces. -/
private theorem exists_second (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ₂ : Orients 𝒟₂ σ₂) (hχ : χ * χ = 1)
    (hσ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    ∃ τ, Orients 𝒟₂ τ ∧ Multiplies l P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ τ := by
  have hc : IsMultiple χ 𝒟₂ σ₂ ⟨fun S => χ * σ₂ S⟩ := fun _ _ _ _ _ => rfl
  have h1 := h.multiplies_of_isMultiple hσ (.refl _ _) (.refl _ _) hc (one_mul 1) hχ
  rw [one_mul, one_mul, hχ] at h1
  exact ⟨_, hσ₂.of_isMultiple hc hχ, h1⟩

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {x₁ y₁ : N₁.ZeroTerm} {x₀ y₀ : N₀.ZeroTerm}

/-- **Signs for one weight** are continued to an interval of weights. -/
theorem exists_weightSigns {𝒲 : Set ℝ} (h𝒲 : Convex ℝ 𝒲) {ε₀ : ℝ} (hε₀ : ε₀ ∈ 𝒲)
    (h₁ : ∀ ε : 𝒲, (N₁.line (.const ℝ (N₁.weightedTerm x₁ ε))).IsInvertible)
    (h₀ : ∀ ε : 𝒲, (N₀.line (.const ℝ (N₀.weightedTerm x₀ ε))).IsInvertible)
    {δ₀ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hδ₀ : Orients (W.operators (N₁.weightedTerm x₁ ε₀) (N₀.weightedTerm x₀ ε₀)) δ₀) :
    ∃ δ : F.WeightSigns, OrientsMoving (fun ε : 𝒲 => -(ε : ℝ) • F.imaginaryForms.jetValue)
        (fun ε : 𝒲 => W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm x₀ ε)) (fun ε => δ ε) ∧
      IsMultiple 1 (W.operators (N₁.weightedTerm x₁ ε₀) (N₀.weightedTerm x₀ ε₀)) δ₀ (δ ε₀) := by
  have : SimplyConnectedSpace 𝒲 :=
    haveI := h𝒲.contractibleSpace ⟨ε₀, hε₀⟩
    inferInstance
  have : LocallyPathConnectedSpace 𝒲 := h𝒲.locallyPathConnectedSpace
  obtain ⟨δ, hδ, h⟩ := (isMoving_operators (W := W) h₁ h₀).exists_orientsMoving
    (z₀ := ⟨ε₀, hε₀⟩) hδ₀
  obtain ⟨τ, rfl⟩ : ∃ τ : F.WeightSigns, (fun ε : 𝒲 => τ ε) = δ :=
    ⟨extend Subtype.val δ fun _ => δ₀, funext (Subtype.val_injective.extend_apply δ _)⟩
  exact ⟨τ, hδ, h⟩

section Signs

variable {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hx₁ : ∀ ε : Ioc 0 ε₀, (N₁.line (.const ℝ (N₁.weightedTerm x₁ ε))).IsInvertible)
  (hy₀ : ∀ ε : Ioc 0 ε₀, (N₀.line (.const ℝ (N₀.weightedTerm y₀ ε))).IsInvertible)
  {η : F.WeightSigns} {D} (hη : OrientsMoving D (fun ε : Ioc 0 ε₀ =>
    W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm y₀ ε)) fun ε => η ε)

include hε₀ hx₁ hy₀ hη

/-- Signs over the cylinder over the incoming end fit to signs over the cobordism. -/
private theorem exists_incoming {σ₁ : N₁.WeightSigns} {D₁}
    (hy₁ : ∀ ε : Ioc 0 ε₀, (N₁.line (.const ℝ (N₁.weightedTerm y₁ ε))).IsInvertible)
    (hσ₁ : OrientsMoving D₁ (fun ε : Ioc 0 ε₀ =>
      N₁.lines (-1) (N₁.weightedTerm y₁ ε) (N₁.weightedTerm x₁ ε)) fun ε => σ₁ ε) :
    ∃ δ : F.WeightSigns, (∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ =>
        W.operators (N₁.weightedTerm y₁ ε) (N₀.weightedTerm y₀ ε)) fun ε => δ ε) ∧
      ∀ ε : Ioc 0 ε₀, Multiplies atTop (W.pieces (.inl 0)) 1
        (W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm y₀ ε)) (η ε)
        (W.operators (N₁.weightedTerm y₁ ε) (N₀.weightedTerm y₀ ε)) (δ ε)
        (N₁.lines (-1) (N₁.weightedTerm y₁ ε) (N₁.weightedTerm x₁ ε)) (σ₁ ε) := by
  let e : Ioc 0 ε₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩
  have g (ε) := isGlueing_inl (W := W) (hy₁ ε) (hx₁ ε) (hy₀ ε)
  obtain ⟨δ₀, hδ₀⟩ := exists_orients (g e).first
  obtain ⟨ρ, hρ, h⟩ := exists_multiplies_inl (hy₁ e) (hx₁ e) (hy₀ e) (hη.orients e) hδ₀
    (hσ₁.orients e)
  obtain ⟨τ, hτ, h1⟩ := exists_first (g e) hδ₀ hρ h
  obtain ⟨δ, hδ, h2⟩ := exists_weightSigns (convex_Ioc 0 ε₀) e.2 hy₁ hy₀ hτ
  have : PreconnectedSpace (Ioc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
  exact ⟨δ, ⟨_, hδ⟩, hη.multiplies hδ hσ₁ g ((g e).multiplies_of_isMultiple h1 (.refl _ _) h2
    (.refl _ _) (one_mul 1) (one_mul 1))⟩

/-- Signs over the cylinder over the outgoing end fit to signs over the cobordism. -/
private theorem exists_outgoing {σ₀ : N₀.WeightSigns} {D₀}
    (hx₀ : ∀ ε : Ioc 0 ε₀, (N₀.line (.const ℝ (N₀.weightedTerm x₀ ε))).IsInvertible)
    (hσ₀ : OrientsMoving D₀ (fun ε : Ioc 0 ε₀ =>
      N₀.lines 1 (N₀.weightedTerm x₀ ε) (N₀.weightedTerm y₀ ε)) fun ε => σ₀ ε) :
    ∃ δ : F.WeightSigns, (∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ =>
        W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm x₀ ε)) fun ε => δ ε) ∧
      ∀ ε : Ioc 0 ε₀, Multiplies atTop (fun a => (W.pieces (.inr 0) a).swap) 1
        (W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm y₀ ε)) (η ε)
        (N₀.lines 1 (N₀.weightedTerm x₀ ε) (N₀.weightedTerm y₀ ε)) (σ₀ ε)
        (W.operators (N₁.weightedTerm x₁ ε) (N₀.weightedTerm x₀ ε)) (δ ε) := by
  let e : Ioc 0 ε₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩
  have g (ε) := isGlueing_inr (W := W) (hx₁ ε) (hx₀ ε) (hy₀ ε)
  obtain ⟨δ₀, hδ₀⟩ := exists_orients (g e).first
  obtain ⟨p, hp⟩ := (g e).first.exists_hasParity
  obtain ⟨p', hp'⟩ := (g e).second.exists_hasParity
  obtain ⟨ρ, hρ, h⟩ := exists_multiplies_inr (hx₁ e) (hx₀ e) (hy₀ e) (hη.orients e) hδ₀
    (hσ₀.orients e)
  obtain ⟨τ, hτ, h1⟩ := exists_second (g e).swap hδ₀ (by
    rw [mul_mul_mul_comm, ← mul_pow, hρ]
    norm_num) ((g e).multiplies_swap (hη.orients e) hp hp' h)
  obtain ⟨δ, hδ, h2⟩ := exists_weightSigns (convex_Ioc 0 ε₀) e.2 hx₁ hx₀ hτ
  have : PreconnectedSpace (Ioc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
  exact ⟨δ, ⟨_, hδ⟩, hη.multiplies hσ₀ hδ (fun ε => (g ε).swap) ((g e).swap.multiplies_of_isMultiple
    h1 (.refl _ _) (.refl _ _) h2 (one_mul 1) (one_mul 1))⟩

end Signs

variable (W) in
/-- **Signs at the two ends fit together** with signs over the cobordism. -/
theorem exists_areJoinedSigns {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns}
    (h₁ : N₁.AreSmallSigns x₁ y₁ σ₁) (h₀ : N₀.AreSmallSigns x₀ y₀ σ₀) :
    ∃ δ δ', W.AreWeightSigns y₁ y₀ δ ∧ W.AreWeightSigns x₁ x₀ δ' ∧
      W.AreJoinedSigns x₁ y₁ x₀ y₀ σ₁ σ₀ δ δ' := by
  obtain ⟨ε₁, hε₁, D₁, k₁⟩ := h₁.exists_orientsMoving
  obtain ⟨ε₂, hε₂, D₀, k₀⟩ := h₀.exists_orientsMoving
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₁ ∩ Ioc 0 ε₂ :=
    inter_mem (Ioc_mem_nhdsGT hε₁) (Ioc_mem_nhdsGT hε₂)
  obtain ⟨ε₀, hε₀, hi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (h2.and (h₁.eventually_isInvertible.and h₀.eventually_isInvertible))
  replace k₁ := k₁.comap (continuous_inclusion fun ε hε => (hi hε).1.1)
  replace k₀ := k₀.comap (continuous_inclusion fun ε hε => (hi hε).1.2)
  simp only [SliceDatum.lines_neg] at k₀
  have i₁ (ε : Ioc 0 ε₀) := (hi ε.2).2.1
  have i₀ (ε : Ioc 0 ε₀) := (hi ε.2).2.2
  let e : Ioc 0 ε₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩
  obtain ⟨η₀, hη₀⟩ := exists_orients (isGlueing_inl (W := W) (i₁ e).2 (i₁ e).1 (i₀ e).2).whole
  obtain ⟨η, hη, -⟩ := exists_weightSigns (convex_Ioc 0 ε₀) e.2 (fun ε => (i₁ ε).1)
    (fun ε => (i₀ ε).2) hη₀
  obtain ⟨δ, hδ, h3⟩ := exists_incoming hε₀ (fun ε => (i₁ ε).1) (fun ε => (i₀ ε).2) hη
    (fun ε => (i₁ ε).2) k₁
  obtain ⟨δ', hδ', h4⟩ := exists_outgoing hε₀ (fun ε => (i₁ ε).1) (fun ε => (i₀ ε).2) hη
    (fun ε => (i₀ ε).1) k₀
  refine ⟨δ, δ', ⟨?_, ε₀, hε₀, hδ⟩, ⟨?_, ε₀, hε₀, hδ'⟩, ?_⟩ <;>
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exacts [⟨(i₁ ⟨ε, hε⟩).2, (i₀ ⟨ε, hε⟩).2⟩, ⟨(i₁ ⟨ε, hε⟩).1, (i₀ ⟨ε, hε⟩).1⟩,
    ⟨η ε, hη.orients ⟨ε, hε⟩, h3 ⟨ε, hε⟩, h4 ⟨ε, hε⟩⟩]

end FurtherProofs.Orbifold.QuaternionBundle.Cobordism
