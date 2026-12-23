/-
Coherent signs of direct sums of operators over a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Direct sums over a manifold with ends

For some limits at the ends the operators over a manifold are direct sums.  The linearised
Seiberg-Witten equations, for example, split into an operator on forms and a complex linear one on
spinors.  If both summands have coherent signs, and the second ones have even index, then coherent
signs of the sums are their products up to one sign, which is the same for all such limits.  So an
orientation of the forms fixes coherent signs for all spin-c structures.

## Main results

* `FurtherProofs.InstantonKnot.prodMap_mem_carriedClass`: direct sums of operators with limits.
* `FurtherProofs.InstantonKnot.HasEnds.exists_isSum`: **coherent signs of direct sums**.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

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
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {σ₃ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₃ k) (F₃ k)}
  {σ₄ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₄ k) (F₄ k)} {a : E ≃L[ℝ] E₁ × E₂}
  {b : F ≃L[ℝ] F₁ × F₂} {a₀ : ∀ k, E₀ k ≃L[ℝ] E₃ k × E₄ k} {b₀ : ∀ k, F₀ k ≃L[ℝ] F₃ k × F₄ k}

omit [l.NeBot] [Finite κ] [DecidableEq κ] [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
  [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] [∀ k, CompleteSpace (E₃ k)]
  [∀ k, CompleteSpace (F₃ k)] [∀ k, CompleteSpace (E₄ k)] [∀ k, CompleteSpace (F₄ k)] in
/-- **Direct sums of operators with limits** at the ends have limits at the ends. -/
theorem prodMap_mem_carriedClass [Fintype κ] {D : E →L[ℝ] F} {D₁ T₁ : E₁ →L[ℝ] F₁}
    {D₂ T₂ : E₂ →L[ℝ] F₂} {K : ∀ k, E₀ k →L[ℝ] F₀ k} {K₁ : ∀ k, E₃ k →L[ℝ] F₃ k}
    {K₂ : ∀ k, E₄ k →L[ℝ] F₄ k} (h₁ : T₁ ∈ endClass l P₁ D₁ K₁) (h₂ : T₂ ∈ endClass l P₂ D₂ K₂)
    (hP : ∀ k, ∀ᶠ i in l, (P k i).IsCarried ((P₁ k i).beside (P₂ k i)) a b (a.prodCongr (a₀ k))
      (b.prodCongr (b₀ k)))
    (hD : b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap = D₁.prodMap D₂)
    (hK : ∀ k, (b₀ k).toContinuousLinearMap ∘L K k ∘L (a₀ k).symm.toContinuousLinearMap =
      (K₁ k).prodMap (K₂ k)) :
    T₁.prodMap T₂ ∈ carriedClass a b (endClass l P D K) := by
  have h3 : T₁.prodMap T₂ ∈ endClass l (fun k i => (P₁ k i).beside (P₂ k i)) (D₁.prodMap D₂)
      fun k => (K₁ k).prodMap (K₂ k) := by
    refine ⟨?_, fun k ε hε => ?_⟩
    · filter_upwards [h₁.1, h₂.1] with i h3 h4
      convert prodMap_mem_approximable h3 h4 using 1
      ext x <;> simp [core, Pieces.tail_apply, Pieces.beside, Prod.fst_sum, Prod.snd_sum]
    · filter_upwards [h₁.2 k ε hε, h₂.2 k ε hε] with i h3 h4 using h3.beside h4 hε.le
  have h4 := comp_comp_mem_endClass (Q := P) (a := a.symm) (b := b.symm)
    (a₀ := fun k => (a₀ k).symm) (b₀ := fun k => (b₀ k).symm) (D' := D) h3
    (fun k => (hP k).mono fun i hi => hi.symm) (.of_forall fun i => ?_)
  · have h5 : (fun k => (b₀ k).symm.toContinuousLinearMap ∘L (K₁ k).prodMap (K₂ k) ∘L
        (a₀ k).symm.symm.toContinuousLinearMap) = K := funext fun k => by
      rw [← hK]
      ext x
      simp
    exact (congrArg (_ ∈ endClass l P D ·) h5).mp h4
  · convert zero_mem (approximable E F) using 1
    rw [← hD]
    ext x
    simp

/-- Coherent signs of direct sums for one parameter. -/
private theorem exists_isMultiple_isSum {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)}
    {𝒟₁ : (∀ k, 𝓛 k) → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : (∀ k, 𝓛 k) → Set (E₂ →L[ℝ] F₂)}
    {σ : (∀ k, 𝓛 k) → BorderFunction E F} {σ₁ : (∀ k, 𝓛 k) → BorderFunction E₁ F₁}
    {σ₂ : (∀ k, 𝓛 k) → BorderFunction E₂ F₂} (h : HasEnds l P Y 𝒟 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t)) (hσ : ∀ x, Orients (𝒟 x) (σ x))
    (hm : ∀ x k t, Multiplies l (P k) 1 (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (h₁ : HasEnds l P₁ Y₁ 𝒟₁ 𝒟₃) (hσ₁ : ∀ x, Orients (𝒟₁ x) (σ₁ x))
    (m₁ : ∀ x k t, Multiplies l (P₁ k) 1 (𝒟₁ (update x k t)) (σ₁ (update x k t)) (𝒟₁ x) (σ₁ x)
      (𝒟₃ k (x k) t) (σ₃ k (x k) t))
    (h₂ : HasEnds l P₂ Y₂ 𝒟₂ 𝒟₄) (hσ₂ : ∀ x, Orients (𝒟₂ x) (σ₂ x))
    (m₂ : ∀ x k t, Multiplies l (P₂ k) 1 (𝒟₂ (update x k t)) (σ₂ (update x k t)) (𝒟₂ x) (σ₂ x)
      (𝒟₄ k (x k) t) (σ₄ k (x k) t))
    (e₂ : ∀ x, HasParity (𝒟₂ x) 0) (e₄ : ∀ k s t, HasParity (𝒟₄ k s t) 0)
    (hP : ∀ k, ∀ᶠ i in l, (P k i).IsCarried ((P₁ k i).beside (P₂ k i)) a b (a.prodCongr (a₀ k))
      (b.prodCongr (b₀ k)))
    (h𝒟 : ∀ x {T₁ T₂}, T₁ ∈ 𝒟₁ x → T₂ ∈ 𝒟₂ x → T₁.prodMap T₂ ∈ carriedClass a b (𝒟 x))
    (hs : ∀ k s t, IsSum (𝒟₃ k s t) (σ₃ k s t) (𝒟₄ k s t) (σ₄ k s t)
      (carriedClass (a₀ k) (b₀ k) (𝒟₀ k s t)) ((σ₀ k s t).carried (a₀ k) (b₀ k))) :
    ∃ c, c * c = 1 ∧ ∀ x {τ}, IsMultiple c (𝒟 x) (σ x) τ →
      IsSum (𝒟₁ x) (σ₁ x) (𝒟₂ x) (σ₂ x) (carriedClass a b (𝒟 x)) (τ.carried a b) := by
  choose τ hτ using fun x => (h.isOperatorClass x).carried.exists_isSum (h₁.isOperatorClass x)
    (h₂.isOperatorClass x) (hσ₁ x) (hσ₂ x) (h𝒟 x) (e₂ x)
  have hg (x) (k) (t) := (h.isGlueing x k t).carried
    ((h₁.isGlueing x k t).isExhausting.beside (h₂.isGlueing x k t).isExhausting) (hP k)
  obtain ⟨c, hc, h3⟩ := h.exists_isMultiple_carried (a := a) (b := b) (a₀ := a₀) (b₀ := b₀)
    (Q := fun k i => (P₁ k i).beside (P₂ k i)) (χ := fun _ _ _ => 1) (χ' := fun _ _ _ => 1)
    (𝒟' := fun x => carriedClass a b (𝒟 x)) (σ' := τ)
    (𝒟₀' := fun k s t => carriedClass (a₀ k) (b₀ k) (𝒟₀ k s t))
    (σ₀' := fun k s t => (σ₀ k s t).carried (a₀ k) (b₀ k)) (g := fun _ s => s) hσ₀
    (fun _ _ _ => one_mul 1) hσ hm (fun x => (h.isOperatorClass x).carried)
    (fun x => (hτ x).orients) (fun x k t => (hg x k t).multiplies_beside (h₁.isGlueing x k t)
      (h₂.isGlueing x k t) (hτ _) (hτ x) (hs k (x k) t) (m₁ x k t) (m₂ x k t) (e₂ x) (e₄ k _ _)) hP
    (fun x T hT => comp_comp_mem_carriedClass hT) (fun k s t T hT => comp_comp_mem_carriedClass hT)
    (fun k s t p q S _ _ => (congrArg (fun S => σ₀ k s t S) (carried_symm_carried (a := a₀ k)
      (b := b₀ k) S)).trans (one_mul _).symm)
    fun _ _ _ => rfl
  refine ⟨c, hc, fun x τ' h4 => (hτ x).of_isMultiple fun p q S hS i => ?_⟩
  refine (h4 _ (corner_carried_symm_mem hS) (isInvertible_carried i)).trans ?_
  rw [one_mul, ← h3 x _ (corner_carried_symm_mem hS) (isInvertible_carried i)]
  exact congrArg (fun S => τ x S) (carried_symm_carried (a := a.symm) (b := b.symm) S)

variable [TopologicalSpace Z] [ConnectedSpace Z] {D : Z → E →L[ℝ] F} {D₁ : Z → E₁ →L[ℝ] F₁}
  {D₂ : Z → E₂ →L[ℝ] F₂} {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)}
  {𝒟₁ : (∀ k, 𝓛 k) → Z → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : (∀ k, 𝓛 k) → Z → Set (E₂ →L[ℝ] F₂)}
  {σ : (∀ k, 𝓛 k) → Z → BorderFunction E F} {σ₁ : (∀ k, 𝓛 k) → Z → BorderFunction E₁ F₁}
  {σ₂ : (∀ k, 𝓛 k) → Z → BorderFunction E₂ F₂}

/-- **Coherent signs of direct sums are products**, up to one sign for all limits and parameters. -/
theorem HasEnds.exists_isSum (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t)) (hσ : ∀ x, OrientsMoving D (𝒟 x) (σ x))
    (hm : ∀ x k t z, Multiplies l (P k) 1 (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z) (σ x z)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (h₁ : ∀ z, HasEnds l P₁ Y₁ (fun x => 𝒟₁ x z) 𝒟₃) (hσ₁ : ∀ x, OrientsMoving D₁ (𝒟₁ x) (σ₁ x))
    (m₁ : ∀ x k t z, Multiplies l (P₁ k) 1 (𝒟₁ (update x k t) z) (σ₁ (update x k t) z) (𝒟₁ x z)
      (σ₁ x z) (𝒟₃ k (x k) t) (σ₃ k (x k) t))
    (h₂ : ∀ z, HasEnds l P₂ Y₂ (fun x => 𝒟₂ x z) 𝒟₄) (hσ₂ : ∀ x, OrientsMoving D₂ (𝒟₂ x) (σ₂ x))
    (m₂ : ∀ x k t z, Multiplies l (P₂ k) 1 (𝒟₂ (update x k t) z) (σ₂ (update x k t) z) (𝒟₂ x z)
      (σ₂ x z) (𝒟₄ k (x k) t) (σ₄ k (x k) t))
    (e₂ : ∀ x z, HasParity (𝒟₂ x z) 0) (e₄ : ∀ k s t, HasParity (𝒟₄ k s t) 0)
    (hP : ∀ k, ∀ᶠ i in l, (P k i).IsCarried ((P₁ k i).beside (P₂ k i)) a b (a.prodCongr (a₀ k))
      (b.prodCongr (b₀ k)))
    (hD : ∀ z, b.toContinuousLinearMap ∘L D z ∘L a.symm.toContinuousLinearMap =
      (D₁ z).prodMap (D₂ z))
    (h𝒟 : ∀ x z {T₁ T₂}, T₁ ∈ 𝒟₁ x z → T₂ ∈ 𝒟₂ x z → T₁.prodMap T₂ ∈ carriedClass a b (𝒟 x z))
    (hs : ∀ k s t, IsSum (𝒟₃ k s t) (σ₃ k s t) (𝒟₄ k s t) (σ₄ k s t)
      (carriedClass (a₀ k) (b₀ k) (𝒟₀ k s t)) ((σ₀ k s t).carried (a₀ k) (b₀ k))) :
    ∃ c, c * c = 1 ∧ ∀ x z {τ}, IsMultiple c (𝒟 x z) (σ x z) τ →
      IsSum (𝒟₁ x z) (σ₁ x z) (𝒟₂ x z) (σ₂ x z) (carriedClass a b (𝒟 x z)) (τ.carried a b) := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨c, hc, h1⟩ := exists_isMultiple_isSum (h z₀) hσ₀ (fun x => (hσ x).orients z₀)
    (fun x k t => hm x k t z₀) (h₁ z₀) (fun x => (hσ₁ x).orients z₀) (fun x k t => m₁ x k t z₀)
    (h₂ z₀) (fun x => (hσ₂ x).orients z₀) (fun x k t => m₂ x k t z₀) (e₂ · z₀) e₄ hP (h𝒟 · z₀) hs
  refine ⟨c, hc, fun x z τ hτ => ?_⟩
  let σ' (z : Z) : BorderFunction E F := ⟨fun S => c * σ x z S⟩
  have h2 (z) : IsMultiple c (𝒟 x z) (σ x z) (σ' z) := fun _ _ _ _ _ => rfl
  have h3 : OrientsMoving D (𝒟 x) σ' := ⟨(hσ x).toIsMoving, fun z =>
    ((hσ x).orients z).of_isMultiple (h2 z) hc, fun hS i =>
      ((hσ x).eventually_eq hS i).mono fun _ h => congrArg (c * ·) h⟩
  have h4 := h3.carried (a := a) (b := b)
  simp only [hD] at h4
  refine ((hσ₁ x).isSum (hσ₂ x) h4 (h𝒟 x) (e₂ x) (h1 x (h2 z₀)) z).of_isMultiple
    fun p q S hS i => ?_
  exact (hτ _ (corner_carried_symm_mem hS) (isInvertible_carried i)).trans (one_mul _).symm

end FurtherProofs.InstantonKnot
