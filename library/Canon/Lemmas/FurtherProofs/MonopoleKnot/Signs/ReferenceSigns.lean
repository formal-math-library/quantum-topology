/-
Coherent signs of direct sums with complex linear second summands.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SumEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumSigns

/-!
# Signs of direct sums with complex linear summands

Operators over a manifold with ends may be direct sums of operators on forms and on spinors.  Let
all limits be complex linear, and the operators on spinors, too.  Then the operators on forms have
coherent signs, and those of the sums are their products with the complex signs of the spinors.

## Main results

* `FurtherProofs.InstantonKnot.HasEnds.exists_multiplies_complexSigns`: **coherent signs exist**,
  and those for one choice of limits may be given.
* `FurtherProofs.InstantonKnot.HasEnds.exists_isSum_complexSigns`: **coherent signs of direct
  sums**.
-/

open Filter Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Given

variable {ι κ Z : Type*} {l : Filter ι} [l.NeBot] [Fintype κ] [DecidableEq κ] {𝓛 : κ → Type*}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, CompleteSpace (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)] [∀ k, CompleteSpace (F₀ k)]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)}
  {J : ∀ k, E₀ k →L[ℝ] E₀ k} {K : ∀ k, F₀ k →L[ℝ] F₀ k}

omit [CompleteSpace E] [CompleteSpace F] in
/-- Signs for all parameters may be changed by one sign. -/
theorem OrientsMoving.const_mul {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F} {c : ℤ}
    (h : OrientsMoving D 𝒟 σ) (hc : c * c = 1) : OrientsMoving D 𝒟 fun z => ⟨fun S => c * σ z S⟩ :=
  ⟨h.toIsMoving, fun z => (h.orients z).of_isMultiple (c := c) (fun _ _ _ _ _ => rfl) hc,
    fun hS i => (h.eventually_eq hS i).mono fun _ h => congrArg (c * ·) h⟩

omit [l.NeBot] in
/-- Signs which multiply may be changed by one sign over the whole and over the first part. -/
theorem IsGlueing.multiplies_const_mul {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E₁]
    [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁}
    {σ₂ : BorderFunction E₂ F₂} {c χ : ℤ} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hc : c * c = 1) :
    Multiplies l P χ 𝒟 ⟨fun S => c * σ S⟩ 𝒟₁ ⟨fun S => c * σ₁ S⟩ 𝒟₂ σ₂ := by
  have h1 := h.multiplies_of_isMultiple hχ (c := c) (c₁ := c) (τ := ⟨fun S => c * σ S⟩)
    (τ₁ := ⟨fun S => c * σ₁ S⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (.refl _ _) hc
    (one_mul 1)
  rwa [mul_one, hc, one_mul] at h1

/-- **Coherent signs exist** if the operators over the cylinders are complex linear.  They are given
for one choice of limits. -/
theorem HasEnds.exists_multiplies_complexSigns [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z]
    (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀) (hD : ∀ x, IsMoving D (𝒟 x))
    (hY : ∀ k, ∃ᶠ a in l, ∀ᶠ i in l,
      (Y k a i).IsComplex (J k) (K k) ((J k).prodMap (J k)) ((K k).prodMap (K k)))
    (hJ : ∀ k, J k ∘L J k = -.id ℝ (E₀ k)) (hK : ∀ k, K k ∘L K k = -.id ℝ (F₀ k))
    (hc : ∀ k s t, ∀ T ∈ 𝒟₀ k s t, IsAlmostComplex (J k) (K k) T) {x₀ : ∀ k, 𝓛 k}
    {σ₁ : Z → BorderFunction E F} (hσ₁ : OrientsMoving D (𝒟 x₀) σ₁) :
    ∃ σ : (∀ k, 𝓛 k) → Z → BorderFunction E F, (∀ x, OrientsMoving D (𝒟 x) (σ x)) ∧
      (∀ z, IsMultiple 1 (𝒟 x₀ z) (σ₁ z) (σ x₀ z)) ∧
      ∀ x k t z, Multiplies l (P k) 1 (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z) (σ x z)
        (𝒟₀ k (x k) t) (complexSigns (J k) (K k)) := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  have h1 (k : κ) (r s t : 𝓛 k) := (h z₀).same (update x₀ k r) k s t
  simp only [update_self] at h1
  obtain ⟨σ, hσ, hm⟩ := HasEnds.exists_orientsMoving (χ := fun _ _ _ => 1)
    (χ₀ := fun _ _ _ _ => 1) (e := fun _ _ _ => 0) (σ₀ := fun k _ _ => complexSigns (J k) (K k)) h
    hD (fun k s t => (h1 k s t t).first.second.orients_complexSigns (hJ k) (hK k) (hc k s t))
    (fun k r s t => ((hY k).and_eventually (h1 k r s t).last).mono fun a ha =>
      ha.2.isExhausting.exists_complexSigns_eq ha.1 (fun _ => hJ k) (fun _ => hK k) (hJ k) (hK k)
        (hJ k) (hK k) (fun _ => hc k r t) (hc k r s) (hc k s t))
    (fun k s t => hasParity_of_isAlmostComplex (hJ k) (hK k) (hc k s t)) (fun _ _ _ => one_mul 1)
    (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => by simp
  obtain ⟨c, hc, e⟩ := ((hσ x₀).orients z₀).exists_isMultiple (hσ₁.orients z₀)
    ((h z₀).isOperatorClass x₀)
  refine ⟨fun x z => ⟨fun S => c * σ x z S⟩, fun x => (hσ x).const_mul hc, fun z p q S hS i => ?_,
    fun x k t z => ((h z).isGlueing x k t).multiplies_const_mul (hm x k t z) hc⟩
  exact ((hσ x₀).isMultiple hσ₁ e z S hS i).symm.trans (one_mul _).symm

end Given

variable {ι κ Z : Type*} {l : Filter ι} [l.NeBot] [Finite κ] [DecidableEq κ] {𝓛 : κ → Type*}
  {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {E₀ F₀ E₃ F₃ E₄ F₄ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] [∀ k, NormedAddCommGroup (E₃ k)] [∀ k, NormedSpace ℝ (E₃ k)]
  [∀ k, CompleteSpace (E₃ k)] [∀ k, NormedAddCommGroup (F₃ k)] [∀ k, NormedSpace ℝ (F₃ k)]
  [∀ k, CompleteSpace (F₃ k)] [∀ k, NormedAddCommGroup (E₄ k)] [∀ k, NormedSpace ℝ (E₄ k)]
  [∀ k, CompleteSpace (E₄ k)] [∀ k, NormedAddCommGroup (F₄ k)] [∀ k, NormedSpace ℝ (F₄ k)]
  [∀ k, CompleteSpace (F₄ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {P₁ : ∀ k, ι → Pieces E₁ F₁ (E₁ × E₃ k) (F₁ × F₃ k)}
  {P₂ : ∀ k, ι → Pieces E₂ F₂ (E₂ × E₄ k) (F₂ × F₄ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {Y₁ : ∀ k, ι → ι → Pieces (E₃ k) (F₃ k) (E₃ k × E₃ k) (F₃ k × F₃ k)}
  {Y₂ : ∀ k, ι → ι → Pieces (E₄ k) (F₄ k) (E₄ k × E₄ k) (F₄ k × F₄ k)}
  {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)} {𝒟₃ : ∀ k, 𝓛 k → 𝓛 k → Set (E₃ k →L[ℝ] F₃ k)}
  {𝒟₄ : ∀ k, 𝓛 k → 𝓛 k → Set (E₄ k →L[ℝ] F₄ k)}
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {a : E ≃L[ℝ] E₁ × E₂}
  {b : F ≃L[ℝ] F₁ × F₂} {a₀ : ∀ k, E₀ k ≃L[ℝ] E₃ k × E₄ k} {b₀ : ∀ k, F₀ k ≃L[ℝ] F₃ k × F₄ k}
  [TopologicalSpace Z] [ConnectedSpace Z] {D : Z → E →L[ℝ] F} {D₁ : Z → E₁ →L[ℝ] F₁}
  {D₂ : Z → E₂ →L[ℝ] F₂} {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)}
  {𝒟₁ : (∀ k, 𝓛 k) → Z → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : (∀ k, 𝓛 k) → Z → Set (E₂ →L[ℝ] F₂)}
  {σ : (∀ k, 𝓛 k) → Z → BorderFunction E F} {σ₁ : (∀ k, 𝓛 k) → Z → BorderFunction E₁ F₁}
  {J : ∀ k, E₀ k →L[ℝ] E₀ k} {K : ∀ k, F₀ k →L[ℝ] F₀ k} {J₂ : E₂ →L[ℝ] E₂} {K₂ : F₂ →L[ℝ] F₂}
  {J₃ : ∀ k, E₃ k →L[ℝ] E₃ k} {K₃ : ∀ k, F₃ k →L[ℝ] F₃ k} {J₄ : ∀ k, E₄ k →L[ℝ] E₄ k}
  {K₄ : ∀ k, F₄ k →L[ℝ] F₄ k}

/-- **Coherent signs of direct sums** are the product of those of the first summands and the complex
signs of the second ones, up to one sign. -/
theorem HasEnds.exists_isSum_complexSigns (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀)
    (h₁ : ∀ z, HasEnds l P₁ Y₁ (fun x => 𝒟₁ x z) 𝒟₃)
    (h₂ : ∀ z, HasEnds l P₂ Y₂ (fun x => 𝒟₂ x z) 𝒟₄)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (eσ₀ : ∀ k s t, IsMultiple 1 (𝒟₀ k s t) (σ₀ k s t) (complexSigns (J k) (K k)))
    (hσ : ∀ x, OrientsMoving D (𝒟 x) (σ x))
    (hm : ∀ x k t z, Multiplies l (P k) 1 (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z) (σ x z)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (hσ₁ : ∀ x, OrientsMoving D₁ (𝒟₁ x) (σ₁ x))
    (m₁ : ∀ x k t z, Multiplies l (P₁ k) 1 (𝒟₁ (update x k t) z) (σ₁ (update x k t) z) (𝒟₁ x z)
      (σ₁ x z) (𝒟₃ k (x k) t) (complexSigns (J₃ k) (K₃ k)))
    (hD₂ : ∀ x, IsMoving D₂ (𝒟₂ x))
    (hPJ : ∀ k, ∀ᶠ i in l, (P₂ k i).IsComplex J₂ K₂ (J₂.prodMap (J₄ k)) (K₂.prodMap (K₄ k)))
    (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂) (hK₂ : K₂ ∘L K₂ = -.id ℝ F₂)
    (hJ₃ : ∀ k, J₃ k ∘L J₃ k = -.id ℝ (E₃ k)) (hK₃ : ∀ k, K₃ k ∘L K₃ k = -.id ℝ (F₃ k))
    (hJ₄ : ∀ k, J₄ k ∘L J₄ k = -.id ℝ (E₄ k)) (hK₄ : ∀ k, K₄ k ∘L K₄ k = -.id ℝ (F₄ k))
    (c₂ : ∀ x z, ∀ T ∈ 𝒟₂ x z, IsAlmostComplex J₂ K₂ T)
    (c₃ : ∀ k s t, ∀ T ∈ 𝒟₃ k s t, IsAlmostComplex (J₃ k) (K₃ k) T)
    (c₄ : ∀ k s t, ∀ T ∈ 𝒟₄ k s t, IsAlmostComplex (J₄ k) (K₄ k) T)
    (hP : ∀ k, ∀ᶠ i in l, (P k i).IsCarried ((P₁ k i).beside (P₂ k i)) a b (a.prodCongr (a₀ k))
      (b.prodCongr (b₀ k)))
    (hD : ∀ z, b.toContinuousLinearMap ∘L D z ∘L a.symm.toContinuousLinearMap =
      (D₁ z).prodMap (D₂ z))
    (h𝒟 : ∀ x z {T₁ T₂}, T₁ ∈ 𝒟₁ x z → T₂ ∈ 𝒟₂ x z → T₁.prodMap T₂ ∈ carriedClass a b (𝒟 x z))
    (ha₀ : ∀ k u, a₀ k (J k u) = (J₃ k).prodMap (J₄ k) (a₀ k u))
    (hb₀ : ∀ k v, b₀ k (K k v) = (K₃ k).prodMap (K₄ k) (b₀ k v))
    (h𝒟₀ : ∀ k s t {T₁ T₂}, T₁ ∈ 𝒟₃ k s t → T₂ ∈ 𝒟₄ k s t →
      T₁.prodMap T₂ ∈ carriedClass (a₀ k) (b₀ k) (𝒟₀ k s t)) :
    ∃ c, c * c = 1 ∧ ∀ x z {τ}, IsMultiple c (𝒟 x z) (σ x z) τ →
      IsSum (𝒟₁ x z) (σ₁ x z) (𝒟₂ x z) (complexSigns J₂ K₂) (carriedClass a b (𝒟 x z))
        (τ.carried a b) := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  rcases isEmpty_or_nonempty (∀ k, 𝓛 k) with _ | ⟨⟨y⟩⟩
  · exact ⟨1, one_mul 1, isEmptyElim⟩
  refine HasEnds.exists_isSum (σ₁ := σ₁) (σ₂ := fun _ _ => complexSigns J₂ K₂)
    (σ₃ := fun k _ _ => complexSigns (J₃ k) (K₃ k)) (σ₄ := fun k _ _ => complexSigns (J₄ k) (K₄ k))
    h hσ₀ hσ hm h₁ hσ₁ m₁ h₂ (fun x => (hD₂ x).orientsMoving_complexSigns hJ₂ hK₂ (c₂ x))
    (fun x k t z => ((h₂ z).isGlueing x k t).isExhausting.exists_complexSigns_eq (hPJ k)
      (fun _ => hJ₂) (fun _ => hK₂) hJ₂ hK₂ (hJ₄ k) (hK₄ k) (fun _ => c₂ _ z) (c₂ x z) (c₄ k _ _))
    (fun x z => hasParity_of_isAlmostComplex hJ₂ hK₂ (c₂ x z))
    (fun k s t => hasParity_of_isAlmostComplex (hJ₄ k) (hK₄ k) (c₄ k s t)) hP hD h𝒟
    fun k s t => isSum_complexSigns (hJ₃ k) (hK₃ k) (hJ₄ k) (hK₄ k) (ha₀ k) (hb₀ k) (c₃ k s t)
      (c₄ k s t) ?_ (hσ₀ k s t) (eσ₀ k s t) (h𝒟₀ k s t)
  have h3 := ((h z₀).isGlueing (update y k s) k t).second
  rwa [update_self] at h3

end FurtherProofs.InstantonKnot
