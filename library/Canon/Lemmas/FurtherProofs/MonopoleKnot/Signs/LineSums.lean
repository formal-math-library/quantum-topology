/-
Coherent signs over a cylinder at direct sums.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumSigns

/-!
# Signs over a cylinder at direct sums

Operators over a cylinder may be direct sums.  If the signs of the summands multiply when the
cylinder is cut, then so do their products.  So coherent signs of direct sums are these products, up
to one sign for each limit.  These factors do not change under isomorphisms which are complex linear
on the second summand, and they are one if everything is complex linear.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSum_lines`: **coherent signs at direct sums**.
* `FurtherProofs.InstantonKnot.eq_of_isSum_of_isMultiple`: isomorphisms keep the factors.
* `FurtherProofs.InstantonKnot.eq_one_of_isSum`: complex linear limits.
* `FurtherProofs.InstantonKnot.eq_mul_of_isSum`: operators with conditions on the first summand.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p : E ≃L[ℝ] E₁ × E₂} {q : F ≃L[ℝ] F₁ × F₂}

section Lines

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] [CompleteSpace E₁] [CompleteSpace F₁]
  [CompleteSpace E₂] [CompleteSpace F₂]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {Y₁ : ι → ι → Pieces E₁ F₁ (E₁ × E₁) (F₁ × F₁)}
  {Y₂ : ι → ι → Pieces E₂ F₂ (E₂ × E₂) (F₂ × F₂)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
  {𝒟₁ : 𝓛 → 𝓛 → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : 𝓛 → 𝓛 → Set (E₂ →L[ℝ] F₂)}
  {σ : 𝓛 → 𝓛 → BorderFunction E F} {σ₁ : 𝓛 → 𝓛 → BorderFunction E₁ F₁}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction E₂ F₂}

/-- **Signs over a cylinder at direct sums** are the products of those of the summands, up to one
sign for each limit. -/
theorem exists_isSum_lines
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h₁ : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y₁ i) (𝒟₁ r t) (𝒟₁ r s) (𝒟₁ s t))
    (h₂ : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y₂ i) (𝒟₂ r t) (𝒟₂ r s) (𝒟₂ s t))
    (hσ : ∀ s t, Orients (𝒟 s t) (σ s t)) (hσ₁ : ∀ s t, Orients (𝒟₁ s t) (σ₁ s t))
    (hσ₂ : ∀ s t, Orients (𝒟₂ s t) (σ₂ s t))
    (m : ∀ r s t, ∀ᶠ i in l,
      Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t))
    (m₁ : ∀ r s t, ∀ᶠ i in l,
      Multiplies l (Y₁ i) 1 (𝒟₁ r t) (σ₁ r t) (𝒟₁ r s) (σ₁ r s) (𝒟₁ s t) (σ₁ s t))
    (m₂ : ∀ r s t, ∀ᶠ i in l,
      Multiplies l (Y₂ i) 1 (𝒟₂ r t) (σ₂ r t) (𝒟₂ r s) (σ₂ r s) (𝒟₂ s t) (σ₂ s t))
    (e : ∀ s t, HasParity (𝒟₂ s t) 0)
    (hY : ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsCarried ((Y₁ i j).beside (Y₂ i j)) p q (p.prodCongr p)
      (q.prodCongr q))
    (h𝒟 : ∀ s t {T₁ T₂}, T₁ ∈ 𝒟₁ s t → T₂ ∈ 𝒟₂ s t → T₁.prodMap T₂ ∈ carriedClass p q (𝒟 s t)) :
    ∃ c : 𝓛 → ℤ, (∀ s, c s * c s = 1) ∧ ∀ s t {τ}, IsMultiple (c s * c t) (𝒟 s t) (σ s t) τ →
      IsSum (𝒟₁ s t) (σ₁ s t) (𝒟₂ s t) (σ₂ s t) (carriedClass p q (𝒟 s t)) (τ.carried p q) := by
  have k (s t : 𝓛) : IsOperatorClass (𝒟 s t) := (h s s t).exists.choose_spec.second
  choose ς hς using fun s t => (k s t).carried.exists_isSum (h₁ s s t).exists.choose_spec.second
    (h₂ s s t).exists.choose_spec.second (hσ₁ s t) (hσ₂ s t) (h𝒟 s t) (e s t)
  have hG (r s t : 𝓛) : ∀ᶠ i in l, IsGlueing l (fun j => (Y₁ i j).beside (Y₂ i j))
      (carriedClass p q (𝒟 r t)) (carriedClass p q (𝒟 r s)) (carriedClass p q (𝒟 s t)) := by
    filter_upwards [h r s t, h₁ r s t, h₂ r s t, hY] with i h h₁ h₂ hY
    exact h.carried (h₁.isExhausting.beside h₂.isExhausting) hY
  obtain ⟨c, hc, h3⟩ := exists_isMultiple_mul hG (fun s t => (hς s t).orients)
    (fun s t => (hσ s t).carried (k s t)) (fun r s t => by
      filter_upwards [hG r s t, h₁ r s t, h₂ r s t, m₁ r s t, m₂ r s t] with i hG h₁ h₂ m₁ m₂
      exact hG.multiplies_beside h₁ h₂ (hς r t) (hς r s) (hς s t) m₁ m₂ (e r s) (e s t))
    fun r s t => by
      filter_upwards [m r s t, hY] with i m hY
      exact m.carried hY
  refine ⟨c, hc, fun s t τ hτ => (hς s t).of_isMultiple fun p q S hS i => ?_⟩
  have h4 := h3 s t S hS i
  have h5 := hτ _ (corner_carried_symm_mem hS) (isInvertible_carried i)
  rw [one_mul]
  refine h5.trans ((congrArg (c s * c t * ·) h4).trans ?_)
  linear_combination ς s t S * (c t * c t * hc s + hc t)

end Lines

/-- If a direct sum is invertible, then so are its summands. -/
theorem isInvertible_summands {A : E₁ →L[ℝ] F₁} {B : E₂ →L[ℝ] F₂}
    (h : (A.prodMap B).IsInvertible) : A.IsInvertible ∧ B.IsInvertible := by
  obtain ⟨e, he⟩ := h
  have h1 (x) : e x = (A x.1, B x.2) := DFunLike.congr_fun he x
  refine ⟨.of_inverse (g := .fst ℝ E₁ E₂ ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ F₁ F₂)
    (ContinuousLinearMap.ext fun y => ?_) (ContinuousLinearMap.ext fun x => ?_),
    .of_inverse (g := .snd ℝ E₁ E₂ ∘L e.symm.toContinuousLinearMap ∘L .inr ℝ F₁ F₂)
      (ContinuousLinearMap.ext fun y => ?_) (ContinuousLinearMap.ext fun x => ?_)⟩
  · exact (congrArg Prod.fst (h1 (e.symm (y, 0)))).symm.trans
      (congrArg Prod.fst (e.apply_symm_apply (y, 0)))
  · have h2 : e (x, 0) = (A x, 0) := by simp [h1]
    exact congrArg Prod.fst (e.symm_apply_eq.2 h2.symm)
  · exact (congrArg Prod.snd (h1 (e.symm (0, y)))).symm.trans
      (congrArg Prod.snd (e.apply_symm_apply (0, y)))
  · have h2 : e (0, x) = (0, B x) := by simp [h1]
    exact congrArg Prod.snd (e.symm_apply_eq.2 h2.symm)

variable {𝒟 𝒟' : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)}
  {σ σ' : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {c c' : ℤ}

open ContinuousLinearMap in
/-- **The sign of a direct sum** with conditions on the first summand. -/
theorem eq_mul_of_isSum (hc : c * c = 1) (h : ∀ {τ}, IsMultiple c 𝒟 σ τ →
      IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ (carriedClass p q 𝒟) (τ.carried p q)) {L : E →L[ℝ] F} {L₁ : E₁ →L[ℝ] F₁}
    {L₂ : E₂ →L[ℝ] F₂} {k : ℕ} {ℓ : E →L[ℝ] Fin k → ℝ} {ℓ₁ : E₁ →L[ℝ] Fin k → ℝ}
    (hL : q.toContinuousLinearMap ∘L L ∘L p.symm.toContinuousLinearMap = L₁.prodMap L₂)
    (hℓ : ∀ x, ℓ x = ℓ₁ (p x).1) (h₁ : L₁ ∈ 𝒟₁) (h₂ : L₂ ∈ 𝒟₂) (hi : (withForms L ℓ).IsInvertible)
    (hσ₂ : (withForms L₂ (0 : E₂ →L[ℝ] Fin 0 → ℝ)).IsInvertible →
      σ₂ (withForms L₂ (0 : E₂ →L[ℝ] Fin 0 → ℝ)) = 1) :
    σ (withForms L ℓ) = c * σ₁ (withForms L₁ ℓ₁) := by
  have h3 : carried p q (withForms L ℓ) =
      together (withForms L₁ ℓ₁) (withForms L₂ (0 : E₂ →L[ℝ] Fin 0 → ℝ)) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
    obtain rfl : y = append 0 0 (0, 0) := Subsingleton.elim _ _
    rw [together_apply]
    exact Prod.ext (DFunLike.congr_fun hL x) ((hℓ _).trans ((congrArg (fun z : E₁ × E₂ => ℓ₁ z.1)
      (p.apply_symm_apply x)).trans (Fin.append_right_nil _ _ rfl).symm))
  have h4 := isInvertible_carried (a := p) (b := q) hi
  rw [h3, together, isInvertible_equiv_comp, isInvertible_comp_equiv, beside,
    isInvertible_equiv_comp, isInvertible_comp_equiv] at h4
  obtain ⟨i₁, i₂⟩ := isInvertible_summands h4
  have h5 := (h (τ := ⟨fun S => c * σ S⟩) fun _ _ _ _ _ => rfl).together_eq
    (S₁ := withForms L₁ ℓ₁) (S₂ := withForms L₂ 0) h₁ h₂ i₁ i₂
  rw [hσ₂ i₂, mul_one, ← h3] at h5
  change c * σ (carried _ _ (carried _ _ _)) = _ at h5
  rw [carried_symm_carried] at h5
  linear_combination c * h5 - σ (withForms L ℓ) * hc

variable [CompleteSpace E₂] [CompleteSpace F₂] {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂}

/-- **Isomorphisms keep the factors** if they are complex linear on the second summand. -/
theorem eq_of_isSum_of_isMultiple {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {a₂ : E₂ ≃L[ℝ] E₂}
    {b₂ : F₂ ≃L[ℝ] F₂} (hc : c * c = 1) (h : ∀ {τ}, IsMultiple c 𝒟 σ τ →
      IsSum 𝒟₁ σ₁ 𝒟₂ (complexSigns J₂ J₂') (carriedClass p q 𝒟) (τ.carried p q))
    (h' : ∀ {τ}, IsMultiple c' 𝒟' σ' τ →
      IsSum 𝒟₁ σ₁ 𝒟₂' (complexSigns J₂ J₂') (carriedClass p q 𝒟') (τ.carried p q))
    (h𝒟' : IsOperatorClass 𝒟') (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂)
    (h₂' : IsOperatorClass 𝒟₂') (hσ₁ : Orients 𝒟₁ σ₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (e : ∀ T ∈ 𝒟₂, IsAlmostComplex J₂ J₂' T)
    (e' : ∀ T ∈ 𝒟₂', IsAlmostComplex J₂ J₂' T) (ha : ∀ u, p (a u) = ((p u).1, a₂ (p u).2))
    (hb : ∀ f, q (b f) = ((q f).1, b₂ (q f).2)) (ha₂ : ∀ u, a₂ (J₂ u) = J₂ (a₂ u))
    (hb₂ : ∀ f, b₂ (J₂' f) = J₂' (b₂ f))
    (m : ∀ T ∈ 𝒟, b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟')
    (k : IsMultiple 1 𝒟 σ (σ'.carried a.symm b.symm)) : c' = c := by
  have h1 := (h (τ := ⟨fun S => c * σ S⟩) fun _ _ _ _ _ => rfl).eq_of_isMultiple
    (h' (τ := ⟨fun S => c' * σ' S⟩) fun _ _ _ _ _ => rfl) (c := c * c') (ε := 1) (a₁ := .refl ℝ E₁)
    (b₁ := .refl ℝ F₁) h₁ h₂ h𝒟' h₂' hσ₁ hJ₂ hJ₂' hJ₂ hJ₂' e e' ha hb ha₂ hb₂ m (fun _ h => h)
    (fun p q S hS i => by
      have h2 := k S hS i
      change c' * σ'.carried a.symm b.symm S = c * c' * (c * σ S)
      rw [h2]
      linear_combination -c' * σ S * hc) (.refl 𝒟₁ σ₁)
  linear_combination c * h1 - c' * hc

variable [CompleteSpace E₁] [CompleteSpace F₁] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
  {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁}

/-- **The factors are one** if everything is complex linear. -/
theorem eq_one_of_isSum (h : ∀ {τ}, IsMultiple c 𝒟 σ τ →
      IsSum 𝒟₁ σ₁ 𝒟₂ (complexSigns J₂ J₂') (carriedClass p q 𝒟) (τ.carried p q))
    (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (hp : ∀ u, p (J u) = J₁.prodMap J₂ (p u))
    (hq : ∀ v, q (J' v) = J₁'.prodMap J₂' (q v)) (c₁ : ∀ T ∈ 𝒟₁, IsAlmostComplex J₁ J₁' T)
    (c₂ : ∀ T ∈ 𝒟₂, IsAlmostComplex J₂ J₂' T) (h𝒟 : IsOperatorClass 𝒟) (h₁ : IsOperatorClass 𝒟₁)
    (h₂ : IsOperatorClass 𝒟₂) (hσ : Orients 𝒟 σ) (e : IsMultiple 1 𝒟 σ (complexSigns J J'))
    (e₁ : IsMultiple 1 𝒟₁ σ₁ (complexSigns J₁ J₁')) : c = 1 := by
  have k := h (τ := ⟨fun S => c * σ S⟩) fun _ _ _ _ _ => rfl
  have k' := isSum_complexSigns hJ₁ hJ₁' hJ₂ hJ₂' hp hq c₁ c₂ h𝒟 hσ e k.prodMap_mem
  obtain ⟨_, _, S₁, hS₁, i₁⟩ := h₁.exists_isInvertible
  obtain ⟨_, _, S₂, hS₂, i₂⟩ := h₂.exists_isInvertible
  have e2 := k.together_eq hS₁ hS₂ i₁ i₂
  have e3 := k'.together_eq hS₁ hS₂ i₁ i₂
  have e4 := k'.orients.mul_self (k'.corner_mem hS₁ hS₂) (isInvertible_together i₁ i₂)
  rw [e₁ S₁ hS₁ i₁, one_mul] at e3
  rw [← e3] at e2
  change c * σ.carried p q (together S₁ S₂) = _ at e2
  linear_combination σ.carried p q (together S₁ S₂) * e2 - (c - 1) * e4

end FurtherProofs.InstantonKnot
