/-
Signs of borders which are moved apart.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders

/-!
# Signs of moved borders

Let the operators in a class have signs.  Then a border for a map which is realised by one of them
has a sign, and transport along a family of maps compares these signs.  If the signs multiply when
operators are glued, then two borders which are moved apart have, one after the other, the product
of their signs.

## Main definition

* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign L σ f s`: the border `f` has the sign `s`.

## Main results

* `FurtherProofs.InstantonKnot.Orients.orientation`: signs for a class orient it as a family.
* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily.transportSign_iff_of_hasSign`: transport.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.eventually_append`: moved borders.
-/

open Set Filter Topology Module
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {X E F ι : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}

/-- Signs for a class of operators orient it as a family. -/
def Orients.orientation (hσ : Orients 𝒟 σ) (h : IsOperatorClass 𝒟) :
    Orientation (Subtype.val : 𝒟 → E →L[ℝ] F) where
  sign _ _ _ R := σ R
  sign_eq_one_or {z _ _ R} hR hi := mul_self_eq_one_iff.1 (hσ.mul_self (hR ▸ z.2) hi)
  sign_eq_mul_relSign {z _ _ _ _ _ _} hR hR' hi hi' := hσ.eq_mul_sign (hR ▸ z.2) (hR' ▸ z.2) hi hi'
  eventually_sign_eq {z p q R} hR hi := by
    have h1 : Tendsto (fun x : 𝒟 × (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) =>
        (padded R, padded x.2)) (𝓝 (z, R)) (𝓝 (padded R, padded R)) :=
      tendsto_const_nhds.prodMk_nhds
        ((continuous_padded.tendsto R).comp continuous_snd.continuousAt)
    filter_upwards [h1.eventually (eventually_relSign_eq (isInvertible_padded hi)
      (isInvertible_padded hi) (by
        rw [sub_self]
        exact zero_mem _)), hi.eventually_nhds.prod_inr_nhds z] with x h2 h3 h4
    have h5 := hR ▸ z.2
    have h6 : corner x.2 ∈ 𝒟 := h4 ▸ x.1.2
    rw [hσ.eq_mul_sign h5 h6 hi h3, sign, h2 (padded_sub_padded_mem hi h3 (h.sub_mem h5 h6)),
      ← sign, sign_self, mul_one]

namespace WeakSpaces

variable {U : Submodule ℝ X} {W : WeakSpaces U E F} {Q₀ : Set (X → ℝ)} {f f₁ f₂ : Border X X}
  {L : E →L[ℝ] F} {D₀ D₁ D₂ : X → X} {s s₁ s₂ : ℤ}

variable (W) in
/-- Some operator which reads the border `f` has the sign `s`. -/
def HasSign (L : E →L[ℝ] F) (σ : BorderFunction E F) (f : Border X X) (s : ℤ) : Prop :=
  ∃ R : E × (Fin f.m → ℝ) →L[ℝ] F × (Fin f.n → ℝ), W.Reads L f.ψ f.Q f.M R ∧ σ R = s

omit [CompleteSpace E] [CompleteSpace F] in
/-- A border with a sign is a framing. -/
theorem HasSign.isFraming (h : W.HasSign L σ f s) (hD : W.Realises D₀ L)
    (hf : ∀ k, (fun u => f.Q u k) ∈ Q₀) (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) :
    f.IsFraming D₀ U U Q₀ := by
  obtain ⟨R, hR, -⟩ := h
  have hlin : IsLinearMap ℝ fun u : U => f.Q u :=
    ⟨fun u v => funext fun k => (hQ₀ _ (hf k)).map_add u v,
      fun c u => funext fun k => (hQ₀ _ (hf k)).map_smul c u⟩
  exact ⟨hR.mem, hf, fun u hu v hv => hlin.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hlin.map_smul c ⟨u, hu⟩, (hR.isUniquelySolvable hD hlin).existsUnique⟩

/-- **Transport** along a family of operators in one class compares the signs of the borders. -/
theorem RealisesFamily.transportSign_iff_of_hasSign {D : ℝ → X → X} {L : ℝ → E →L[ℝ] F}
    (h : W.RealisesFamily Q₀ (Icc 0 1) D L) (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ 𝒟) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ Q₀) (hf₂ : ∀ k, (fun u => f₂.Q u k) ∈ Q₀)
    (h₁ : W.HasSign (L 0) σ f₁ s₁) (h₂ : W.HasSign (L 1) σ f₂ s₂) :
    TransportSign D U U Q₀ f₁ f₂ s ↔ s = s₁ * s₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have k₁ := h₁.isFraming (h.realises 0 h0) hf₁ h.isLinearMap_form
  have k₂ := h₂.isFraming (h.realises 1 h1) hf₂ h.isLinearMap_form
  obtain ⟨R₁, hR₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, rfl⟩ := h₂
  let z (t : ℝ) : 𝒟 := ⟨L (projIcc 0 1 zero_le_one t), hL _ (Subtype.coe_prop _)⟩
  have hz : Continuous z := (h.continuousOn.domRestrict.comp continuous_projIcc).subtype_mk _
  exact h.transportSign_iff (hσ.orientation h𝒟) (z := z) hz.continuousOn
    (fun t ht => congrArg L (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))) hsep k₁ k₂
      hR₁ hR₂

/-- **The sign of borders which are moved apart** is the product of their signs. -/
theorem HasSign.eventually_append {S E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [CompleteSpace E₁] [CompleteSpace E₂] {U₁ U₂ : Submodule ℝ X} {W₁ : WeakSpaces U₁ E₁ F₁}
    {W₂ : WeakSpaces U₂ E₂ F₂} {L₁ : E₁ →L[ℝ] F₁} {L₂ : E₂ →L[ℝ] F₂} {σ₁ : BorderFunction E₁ F₁}
    {σ₂ : BorderFunction E₂ F₂} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {τ : ℝ → X → X}
    {Φ : U →ₗ[ℝ] ℝ → S} {ν : Seminorm ℝ S} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
    {c₁ c₂ r₁ r₂ : ι → ℝ} {L : ι → E →L[ℝ] F} {D : ι → X → X} {χ : ℤ} (h₁ : W₁.HasSign L₁ σ₁ f₁ s₁)
    (h₂ : W₂.HasSign L₂ σ₂ f₂ s₂) (hΦ : ArePaths τ Φ ν) (hQ₀ : AreLocalForms Φ ν Q₀)
    (hP : IsExhausting l P) (hP₁ : W.IsPlaced W₁ τ Φ l P c₁ r₁)
    (hP₂ : W.IsPlaced W₂ τ Φ l (fun i => (P i).swap) c₂ r₂)
    (h₁₂ : IsFar Φ ν l U₂ (fun i => c₁ i - c₂ i) fun i => r₁ i / r₂ i)
    (h₂₁ : IsFar Φ ν l U₁ (fun i => c₂ i - c₁ i) fun i => r₂ i / r₁ i)
    (hD : ∀ᶠ i in l, W.Realises (D i) (L i)) (hL₁ : W₁.Realises D₁ L₁) (hL₂ : W₂.Realises D₂ L₂)
    (hD₁ : LooksLike Φ ν l D c₁ r₁ U₁ D₁) (hD₂ : LooksLike Φ ν l D c₂ r₂ U₂ D₂)
    (hL : IsSplitting l P L (L₁.prodMap L₂)) (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ Q₀)
    (hf₂ : ∀ k, (fun u => f₂.Q u k) ∈ Q₀)
    (hσ : Orients 𝒟 σ) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (h𝒟 : ∀ᶠ i in l, L i ∈ 𝒟)
    (h𝒟₁ : L₁ ∈ 𝒟₁) (h𝒟₂ : L₂ ∈ 𝒟₂) :
    ∀ᶠ i in l, W.HasSign (L i) σ
      ((f₁.transport (τ (c₁ i)) (τ (-c₁ i))).append (f₂.transport (τ (c₂ i)) (τ (-c₂ i))))
      ((-1) ^ (f₁.m * (f₂.m + f₂.n)) * (χ * (s₁ * s₂))) := by
  obtain ⟨S₁, hS₁, rfl⟩ := h₁
  obtain ⟨S₂, hS₂, rfl⟩ := h₂
  have e₁ := hS₁.toHasVectors.corner_eq
  have e₂ := hS₂.toHasVectors.corner_eq
  obtain ⟨ε, hε, h3⟩ := hχ S₁ S₂ (e₁ ▸ h𝒟₁) (e₂ ▸ h𝒟₂) hS₁.isInvertible hS₂.isInvertible
  obtain ⟨ε', hε', h4⟩ := hP.exists_isInvertible_glued
    (isInvertible_together hS₁.isInvertible hS₂.isInvertible)
  rw [corner_together] at h4
  rw [e₁, e₂] at h3 h4
  filter_upwards [eventually_exists_reads_append hΦ hQ₀ hP hP₁ hP₂ h₁₂ h₂₁ hD hL₁ hL₂ hD₁ hD₂
    hL hf₁ hf₂ hS₁ hS₂, h3, h4, hL _ (lt_min hε hε'), h𝒟] with i ⟨R, hR, hR'⟩ h3 h4 h5 h6
  refine ⟨R, hR, ?_⟩
  rw [hσ.eq_mul_sign (S := (P i).glued (L i) (together S₁ S₂)) (by rwa [Pieces.corner_glued])
    (hR.toHasVectors.corner_eq ▸ h6) (h4 _ (h5.mono (min_le_right _ _))) hR.isInvertible, hR',
    mul_one, h3 _ h6 (h5.mono (min_le_left _ _))]

end WeakSpaces

end FurtherProofs.InstantonKnot
