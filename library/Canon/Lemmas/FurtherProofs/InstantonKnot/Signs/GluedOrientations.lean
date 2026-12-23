/-
Orientations of glued operators which move with a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns

/-!
# Orientations of glued operators with parameters

On manifolds with longer and longer necks let operators move with a parameter.  If their signs are
products of the signs on the two halves for one parameter, the orientations of the operators for all
parameters are glued from those on the halves.

## Main results

* `FurtherProofs.InstantonKnot.MultipliesAlong.exists_multipliesOver`: signs for all parameters.
* `FurtherProofs.InstantonKnot.MultipliesOver.isGlued`: **orientations which are glued**.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

variable {ι Z : Type*} {l : Filter ι} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {D : ∀ i, Z → E i →L[ℝ] F i}
  {σ : ∀ i, Z → BorderFunction (E i) (F i)} {D₁ : Z → E₁ →L[ℝ] F₁} {σ₁ : Z → BorderFunction E₁ F₁}
  {D₂ : Z → E₂ →L[ℝ] F₂} {σ₂ : Z → BorderFunction E₂ F₂} {χ : ι → ℤ}

section Parameters

variable [TopologicalSpace Z] [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂]
  [CompleteSpace F₂] {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {τ : ∀ i, BorderFunction (E i) (F i)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {τ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {τ₂ : BorderFunction E₂ F₂}

/-- Signs of classes of operators which multiply give signs which do so for one parameter. -/
private theorem MultipliesAlong.multipliesOver (hτ : MultipliesAlong l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂)
    (h : ∀ i, OrientsMoving (D i) (fun z => comparable (D i z)) (σ i))
    (h₁ : OrientsMoving D₁ (fun z => comparable (D₁ z)) σ₁)
    (h₂ : OrientsMoving D₂ (fun z => comparable (D₂ z)) σ₂) {z : Z} (hD : ∀ i, D i z ∈ 𝒟 i)
    (hD₁ : D₁ z ∈ 𝒟₁) (hD₂ : D₂ z ∈ 𝒟₂)
    (hs : IsSplitting l P (fun i => D i z) ((D₁ z).prodMap (D₂ z)))
    (e : ∀ i {p q : ℕ} (S : E i × (Fin p → ℝ) →L[ℝ] F i × (Fin q → ℝ)), corner S = D i z →
      S.IsInvertible → σ i z S = τ i S)
    (e₁ : ∀ {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = D₁ z →
      S.IsInvertible → σ₁ z S = τ₁ S)
    (e₂ : ∀ {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = D₂ z →
      S.IsInvertible → σ₂ z S = τ₂ S) : MultipliesOver l P χ {z} D σ D₁ σ₁ D₂ σ₂ := by
  obtain ⟨p₁, q₁, R₁, hR₁, i₁⟩ := (h₁.isOperatorClass z).exists_corner_eq (self_mem_comparable _)
  obtain ⟨p₂, q₂, R₂, hR₂, i₂⟩ := (h₂.isOperatorClass z).exists_corner_eq (self_mem_comparable _)
  obtain ⟨δ, hδ, h3⟩ := hτ.exists_eq (hR₁ ▸ hD₁) (hR₂ ▸ hD₂) i₁ i₂
  obtain ⟨δ', hδ', h4⟩ := hτ.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at h4
  refine multipliesOver_of_pair hτ.isExhausting h h₁ h₂ (hR₁ ▸ self_mem_comparable _)
    (hR₂ ▸ self_mem_comparable _) i₁ i₂ fun ε hε => ?_
  filter_upwards [h3, h4, hs _ (lt_min hε (lt_min hδ hδ'))] with i h3 h4 s
  rw [← hR₁, ← hR₂] at s
  refine ⟨D i z, self_mem_comparable _, s.mono (min_le_left _ _), ?_⟩
  rw [e i _ Pieces.corner_glued (h4 _ (s.mono ((min_le_right _ _).trans (min_le_right _ _)))),
    h3 _ (hD i) (s.mono ((min_le_right _ _).trans (min_le_left _ _))), e₁ R₁ hR₁ i₁, e₂ R₂ hR₂ i₂]

/-- **Signs of classes of operators** which multiply give signs for all parameters which do so,
locally uniformly. -/
theorem MultipliesAlong.exists_multipliesOver {Z₁ Z₂ : Type*} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] [PreconnectedSpace (Z₁ × Z₂)] [LocallyConnectedSpace (Z₁ × Z₂)]
    {D : ∀ i, Z₁ × Z₂ → E i →L[ℝ] F i} {σ : ∀ i, Z₁ × Z₂ → BorderFunction (E i) (F i)}
    {D₁ : Z₁ → E₁ →L[ℝ] F₁} {σ₁ : Z₁ → BorderFunction E₁ F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
    {σ₂ : Z₂ → BorderFunction E₂ F₂} (hτ : MultipliesAlong l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂)
    (h : ∀ i, OrientsMoving (D i) (fun z => comparable (D i z)) (σ i))
    (h₁ : OrientsMoving D₁ (fun z => comparable (D₁ z)) σ₁)
    (h₂ : OrientsMoving D₂ (fun z => comparable (D₂ z)) σ₂)
    (hs : ∀ z, IsSplitting (l ×ˢ 𝓝 z) (fun x => P x.1) (fun x => D x.1 x.2)
      ((D₁ z.1).prodMap (D₂ z.2))) {z₀ : Z₁ × Z₂} (hD : ∀ i, D i z₀ ∈ 𝒟 i) (hD₁ : D₁ z₀.1 ∈ 𝒟₁)
    (hD₂ : D₂ z₀.2 ∈ 𝒟₂)
    (e : ∀ i {p q : ℕ} (S : E i × (Fin p → ℝ) →L[ℝ] F i × (Fin q → ℝ)), corner S = D i z₀ →
      S.IsInvertible → σ i z₀ S = τ i S)
    (e₁ : ∀ {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = D₁ z₀.1 →
      S.IsInvertible → σ₁ z₀.1 S = τ₁ S)
    (e₂ : ∀ {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = D₂ z₀.2 →
      S.IsInvertible → σ₂ z₀.2 S = τ₂ S) (z₁ : Z₁) (z₂ : Z₂) :
    ∃ U₁ ∈ 𝓝 z₁, ∃ U₂ ∈ 𝓝 z₂, MultipliesOver l P χ (U₁ ×ˢ U₂) D σ (fun z => D₁ z.1)
      (fun z => σ₁ z.1) (fun z => D₂ z.2) fun z => σ₂ z.2 := by
  have h₁' := h₁.comap (f := Prod.fst (β := Z₂)) continuous_fst
  have h₂' := h₂.comap (f := Prod.snd (α := Z₁)) continuous_snd
  obtain ⟨U, hU, hU'⟩ := InstantonKnot.exists_multipliesOver hτ.isExhausting h h₁' h₂' hs
    (hτ.multipliesOver h h₁' h₂' hD hD₁ hD₂ (fun ε hε => (hs z₀ ε hε).curry.mono
      fun _ hi => hi.self_of_nhds) e e₁ e₂) (z₁, z₂)
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
  exact ⟨U₁, hU₁, U₂, hU₂, hU'.mono hUU⟩

end Parameters

variable {U : Set Z} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] {Y₁ Y₂ : Type*}
  [TopologicalSpace Y₁] [TopologicalSpace Y₂] {G : ∀ i, Y i → E i →L[ℝ] F i}
  {G₁ : Y₁ → E₁ →L[ℝ] F₁} {G₂ : Y₂ → E₂ →L[ℝ] F₂} {o : ∀ i, Orientation (G i)}
  {o₁ : Orientation G₁} {o₂ : Orientation G₂}

/-- Signs which multiply for all parameters give **orientations which are glued**. -/
theorem MultipliesOver.isGlued (h : MultipliesOver l P χ U D σ D₁ σ₁ D₂ σ₂) (hP : IsExhausting l P)
    {f : ∀ i, Y i → Z} (hf : ∀ i y, f i y ∈ U) {g : Y₁ → Y₂ → Z} (hg : ∀ y₁ y₂, g y₁ y₂ ∈ U)
    (e : ∀ i y {p q : ℕ} (S : E i × (Fin p → ℝ) →L[ℝ] F i × (Fin q → ℝ)), corner S = G i y →
      S.IsInvertible → corner S ∈ comparable (D i (f i y)) ∧ σ i (f i y) S = (o i).sign y S)
    (e₁ : ∀ y₁ y₂ {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = G₁ y₁ →
      S.IsInvertible → corner S ∈ comparable (D₁ (g y₁ y₂)) ∧ σ₁ (g y₁ y₂) S = o₁.sign y₁ S)
    (e₂ : ∀ y₁ y₂ {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = G₂ y₂ →
      S.IsInvertible → corner S ∈ comparable (D₂ (g y₁ y₂)) ∧ σ₂ (g y₁ y₂) S = o₂.sign y₂ S) :
    Orientation.IsGlued l P (fun i _ _ => χ i) o o₁ o₂ := by
  intro y₁ y₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨m₁, s₁⟩ := e₁ y₁ y₂ S₁ hS₁ i₁
  obtain ⟨m₂, s₂⟩ := e₂ y₁ y₂ S₂ hS₂ i₂
  obtain ⟨ε, hε, h1⟩ := h _ (hg y₁ y₂) S₁ S₂ m₁ m₂ i₁ i₂
  obtain ⟨δ, hδ, h2⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at h2
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  filter_upwards [h1, h2] with i h1 h2 y hs
  rw [← hS₁, ← hS₂] at hs
  obtain ⟨m, s⟩ := e i y ((P i).glued (G i y) (together S₁ S₂)) Pieces.corner_glued
    (h2 _ (hs.mono (min_le_right _ _)))
  rw [Pieces.corner_glued] at m
  rw [← s, h1 _ (hf i y) _ m (hs.mono (min_le_left _ _)), s₁, s₂, mul_assoc]

end FurtherProofs.InstantonKnot
