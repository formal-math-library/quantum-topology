/-
Operators with limits at the ends of unions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionLaw
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Classes of operators over unions

The union law of signs needs coherent signs and glued operators.  Operators with limits at the ends
have coherent signs if these multiply, and they are glued from each other if one pair is.  For a
composition, where the joined ends are outgoing ends of the first manifold and incoming ends of the
second one, the sign in the union law is that of the order of the halves.

## Main results

* `FurtherProofs.InstantonKnot.AreEndCuts.hasCoherentSigns`: coherent signs.
* `FurtherProofs.InstantonKnot.IsExhausting.isGlueingAlong`: glued operators.
* `FurtherProofs.InstantonKnot.AreUnions.exists_multipliesAlong_parity`: the union law of signs
  for compositions.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

section Ends

variable {ι κ : Type*} [DecidableEq κ] {𝓛 : κ → Type*} {l : Filter ι} [l.NeBot] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)] [Fintype κ]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {K : ∀ k, 𝓛 k → E₀ k →L[ℝ] F₀ k} {D : E →L[ℝ] F} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  {σ : (∀ k, 𝓛 k) → BorderFunction E F} {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}

/-- **Operators with limits at the ends** have coherent signs if these multiply. -/
theorem AreEndCuts.hasCoherentSigns (hP : AreEndCuts l P Y)
    (h₀ : ∀ k, HasCylinder l (P k) (Y k) (K k) (𝒟₀ k))
    (h : HasEnds l P Y (fun x => endClass l P D fun k => K k (x k)) 𝒟₀)
    (hσ : ∀ x, Orients (endClass l P D fun k => K k (x k)) (σ x))
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hχ : ∀ x k t, Multiplies l (P k) (χ x k t) (endClass l P D fun j => K j (update x k t j))
      (σ (update x k t)) (endClass l P D fun j => K j (x j)) (σ x) (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (h₁ : ∀ x k, χ x k (x k) = 1) :
    HasCoherentSigns l P (fun x => endClass l P D fun k => K k (x k)) σ 𝒟₀ σ₀ χ where
  orients := hσ
  multipliesAlong x k t := (h.isGlueing x k t).multipliesAlong (hσ _) (hσ x) (hσ₀ k _ t) (hχ x k t)
  self_eq_one := h₁
  exists_attach_mem x k t := by
    obtain ⟨p, q, S, hS, -⟩ := (h.isOperatorClass x).exists_isInvertible
    obtain ⟨_, _, S₀, hS₀, -⟩ := (h.isGlueing x k t).second.exists_isInvertible
    obtain ⟨a, ha⟩ := (hP.eventually_add_attach_mem (h₀ k) hS hS₀).exists
    exact ⟨_, hS, a, _, ha⟩
  exists_agreeNear k s t := by
    obtain ⟨_, ha⟩ := ((h₀ k).isGlueing s s t).exists
    obtain ⟨_, _, S₀, hS₀, -⟩ := ha.second.exists_isInvertible
    exact ⟨_, hS₀, _, (h₀ k).mem s, (h₀ k).agreeNear hS₀⟩

end Ends

section Unions

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {T : ∀ i, E i →L[ℝ] F i} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}

/-- **One pair of operators which is glued** is enough to glue all others of their classes. -/
theorem IsExhausting.isGlueingAlong (hX : IsExhausting l X) (h : ∀ i, IsOperatorClass (𝒟 i))
    (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂) (hT₁ : T₁ ∈ 𝒟₁) (hT₂ : T₂ ∈ 𝒟₂)
    (hT : ∀ᶠ i in l, ∀ C ∈ approximable (E i) (F i), T i + C ∈ 𝒟 i)
    (hs : IsSplitting l X T (T₁.prodMap T₂)) : IsGlueingAlong l X 𝒟 𝒟₁ 𝒟₂ where
  isExhausting := hX
  whole := h
  first := h₁
  second := h₂
  exists_isSplit {T₁' T₂' ε} hT₁' hT₂' hε := by
    have h3 := prodMap_mem_approximable (h₁.sub_mem hT₁ hT₁') (h₂.sub_mem hT₂ hT₂')
    have h4 : T₁.prodMap T₂ + (T₁' - T₁).prodMap (T₂' - T₂) = T₁'.prodMap T₂' :=
      ContinuousLinearMap.ext fun v => Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    filter_upwards [hs.add (hX.isSplitting_of_mem_approximable h3) ε hε, hT] with i hi hTi
    exact ⟨_, hTi _ (comp_mem_approximable _ (mem_approximable_comp h3 _)), h4 ▸ hi⟩

end Unions

section Composition

variable {ι ν : Type*} {l : Filter ι} {m : Filter ν} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {𝒮 : Type*} {E₀ F₀ : 𝒮 → Type*}
  [∀ N, NormedAddCommGroup (E₀ N)] [∀ N, NormedSpace ℝ (E₀ N)] [∀ N, NormedAddCommGroup (F₀ N)]
  [∀ N, NormedSpace ℝ (F₀ N)] {𝓛 : 𝒮 → Type*} {η κ κ' : Type*} [DecidableEq η] [DecidableEq κ]
  [DecidableEq κ'] [Finite η] [Finite κ] [Finite κ'] {K : η → 𝒮} {N : κ → 𝒮} {N' : κ' → 𝒮}
  {X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {P₁ : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ (Sum.elim K N k)) (F₁ × F₀ (Sum.elim K N k))}
  {P₂ : ∀ k, ν → Pieces E₂ F₂ (E₂ × E₀ (Sum.elim K N' k)) (F₂ × F₀ (Sum.elim K N' k))}
  {P : ∀ i k, ν → Pieces (E i) (F i) (E i × E₀ (Sum.elim N N' k)) (F i × F₀ (Sum.elim N N' k))}
  {r : ι → ν} {a : ∀ k, ν → E₀ (K k) ≃ₗᵢ[ℝ] E₀ (K k)} {a' : ∀ k, ν → F₀ (K k) ≃ₗᵢ[ℝ] F₀ (K k)}
  {𝒟₁ : (∀ k, 𝓛 (Sum.elim K N k)) → Set (E₁ →L[ℝ] F₁)}
  {σ₁ : (∀ k, 𝓛 (Sum.elim K N k)) → BorderFunction E₁ F₁}
  {𝒟₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → Set (E₂ →L[ℝ] F₂)}
  {σ₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → BorderFunction E₂ F₂}
  {𝒟 : ∀ i, (∀ k, 𝓛 (Sum.elim N N' k)) → Set (E i →L[ℝ] F i)}
  {σ : ∀ i, (∀ k, 𝓛 (Sum.elim N N' k)) → BorderFunction (E i) (F i)}
  {𝒞₁ : ∀ k, 𝓛 (Sum.elim K N k) → 𝓛 (Sum.elim K N k) →
    Set (E₀ (Sum.elim K N k) →L[ℝ] F₀ (Sum.elim K N k))}
  {τ₁ : ∀ k, 𝓛 (Sum.elim K N k) → 𝓛 (Sum.elim K N k) →
    BorderFunction (E₀ (Sum.elim K N k)) (F₀ (Sum.elim K N k))}
  {𝒞₂ : ∀ k, 𝓛 (Sum.elim K N' k) → 𝓛 (Sum.elim K N' k) →
    Set (E₀ (Sum.elim K N' k) →L[ℝ] F₀ (Sum.elim K N' k))}
  {τ₂ : ∀ k, 𝓛 (Sum.elim K N' k) → 𝓛 (Sum.elim K N' k) →
    BorderFunction (E₀ (Sum.elim K N' k)) (F₀ (Sum.elim K N' k))}
  {𝒞 : ∀ k, 𝓛 (Sum.elim N N' k) → 𝓛 (Sum.elim N N' k) →
    Set (E₀ (Sum.elim N N' k) →L[ℝ] F₀ (Sum.elim N N' k))}
  {τ : ∀ k, 𝓛 (Sum.elim N N' k) → 𝓛 (Sum.elim N N' k) →
    BorderFunction (E₀ (Sum.elim N N' k)) (F₀ (Sum.elim N N' k))}
  {χ₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ∀ k, 𝓛 (Sum.elim K N k) → ℤ}
  {χ₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ∀ k, 𝓛 (Sum.elim K N' k) → ℤ}
  {χ : (∀ k, 𝓛 (Sum.elim N N' k)) → ∀ k, 𝓛 (Sum.elim N N' k) → ℤ}
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁]
  [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] [∀ N, CompleteSpace (E₀ N)]
  [∀ N, CompleteSpace (F₀ N)] [l.NeBot] [m.NeBot]

/-- **The union law of signs for compositions.** -/
theorem AreUnions.exists_multipliesAlong_parity (h : AreUnions l m X P₁ P₂ P r a a')
    (h₁ : HasCoherentSigns m P₁ 𝒟₁ σ₁ 𝒞₁ τ₁ χ₁) (h₂ : HasCoherentSigns m P₂ 𝒟₂ σ₂ 𝒞₂ τ₂ χ₂)
    (hM : ∀ i, HasCoherentSigns m (P i) (𝒟 i) (σ i) 𝒞 τ χ)
    (hl : ∀ k s t, 𝒞 (.inl k) s t = 𝒞₁ (.inr k) s t ∧ τ (.inl k) s t = τ₁ (.inr k) s t)
    (hr : ∀ k s t, 𝒞 (.inr k) s t = 𝒞₂ (.inr k) s t ∧ τ (.inr k) s t = τ₂ (.inr k) s t)
    (hc : ∀ k s t, 𝒞₂ (.inl k) t s = 𝒞₁ (.inl k) s t ∧ τ₂ (.inl k) t s = τ₁ (.inl k) s t)
    (ha : ∀ k b s t, ∀ T ∈ 𝒞₁ (.inl k) s t, ((a' k b).symm : F₀ (K k) →L[ℝ] F₀ (K k)) ∘L T ∘L
      (a k b : E₀ (K k) →L[ℝ] E₀ (K k)) ∈ 𝒞₁ (.inl k) s t)
    (hg : ∀ x y w, AreJoinedLimits x y w → IsGlueingAlong l X (fun i => 𝒟 i w) (𝒟₁ x) (𝒟₂ y))
    {p₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ZMod 2} {p₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ZMod 2}
    (hp₁ : ∀ x, HasParity (𝒟₁ x) (p₁ x)) (hp₂ : ∀ x, HasParity (𝒟₂ x) (p₂ x))
    (he₀ : ∀ x y w k t, AreJoinedLimits x y w →
      χ₁ x (.inl k) t * χ₂ (update y (.inl k) t) (.inl k) (y (.inl k)) =
        (-1) ^ (p₁ x * (p₁ (update x (.inl k) t) + p₁ x)).val)
    (he₁ : ∀ x y w k t, AreJoinedLimits x y w → χ w (.inl k) t * χ₁ x (.inr k) t = 1)
    (he₂ : ∀ x y w k t, AreJoinedLimits x y w → χ w (.inr k) t * χ₂ y (.inr k) t =
      (-1) ^ (p₁ x * (p₂ (update y (.inr k) t) + p₂ y)).val) :
    ∃ ρ : ι → ℤ, (∀ i, ρ i * ρ i = 1) ∧ ∀ x y w, AreJoinedLimits x y w → MultipliesAlong l X
      (fun i => ρ i * (-1) ^ (p₁ x * p₂ y).val) (fun i => 𝒟 i w) (fun i => σ i w) (𝒟₁ x) (σ₁ x)
        (𝒟₂ y) (σ₂ y) := by
  refine h.exists_multipliesAlong h₁ h₂ hM hl hr hc ha hg hp₁ hp₂ (fun x y => ?_)
    (fun x y w k t hw => ?_) (fun x y w k t hw => .of_forall fun _ => ?_)
      fun x y w k t hw => .of_forall fun _ => ?_
  · have h3 : ∀ a b : ZMod 2, (-1 : ℤ) ^ (a * b).val * (-1) ^ (a * b).val = 1 := by decide
    exact h3 _ _
  · have h3 := h₂.hasParity hp₂ y (.inl k) t
    have h4 := h₁.hasParity hp₁ (update x (.inl k) t) (.inl k) (x (.inl k))
    have h5 := (h₁.multipliesAlong (update x (.inl k) t) (.inl k) (x (.inl k))).second
    rw [update_idem, update_eq_self, update_self] at h4
    rw [update_self] at h5
    rw [hw.joined, (hc k t (x (.inl k))).1] at h3
    have h6 := h3.unique h4 h5
    have h7 := he₀ x y w k t hw
    have h8 : ∀ a b c d : ZMod 2, c + d = a + b → (-1 : ℤ) ^ (b * c).val * (-1) ^ (a * d).val =
      (-1) ^ (c * (b + a)).val * (-1) ^ (a * (b + a)).val := by decide
    rw [h8 _ _ _ _ h6, ← h7]
    exact mul_left_comm _ _ _
  · have h3 := he₁ x y w k t hw
    have h8 : ∀ a b c : ZMod 2, (-1 : ℤ) ^ (b * c).val * (-1) ^ (a * c).val =
      (-1) ^ ((b + a) * c).val := by decide
    rw [h8]
    linear_combination -(-1) ^ ((p₁ (update x (.inr k) t) + p₁ x) * p₂ y).val * h3
  · rw [he₂ x y w k t hw]
    have h8 : ∀ a b c : ZMod 2, (-1 : ℤ) ^ (a * b).val * (-1) ^ (a * c).val =
      (-1) ^ (a * (b + c)).val := by decide
    exact h8 _ _ _

end Composition

end FurtherProofs.InstantonKnot
