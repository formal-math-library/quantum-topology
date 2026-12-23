/-
Isomorphisms which keep coherent signs over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SumSigns

/-!
# Isomorphisms which keep coherent signs

Isomorphisms of the unknowns and of the values, for example gauge transformations, may carry the
operators over a cylinder with given limits to those with other limits.  If they keep coherent
signs, they also do so after the limits have moved, and for direct sums.

## Main definition

* `FurtherProofs.InstantonKnot.KeepsLine φ a b 𝒟 σ`: the isomorphisms `a` and `b` keep the signs
  `σ` and carry each limit `s` to `φ s`.

## Main results

* `FurtherProofs.InstantonKnot.KeepsLine.of_exists`: one operator for each pair of limits tells.
* `FurtherProofs.InstantonKnot.KeepsLine.moving`: **moving limits.**
* `FurtherProofs.InstantonKnot.KeepsLine.beside`: **direct sums.**
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {𝓛 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : 𝓛 → 𝓛} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}

/-- The isomorphisms `a` of the unknowns and `b` of the values carry the operators with the limits
`s` and `t` to those with the limits `φ s` and `φ t`, and they keep the signs `σ`. -/
structure KeepsLine (φ : 𝓛 → 𝓛) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F))
    (σ : 𝓛 → 𝓛 → BorderFunction E F) : Prop where
  mem {s t : 𝓛} {T : E →L[ℝ] F} : T ∈ 𝒟 s t →
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 (φ s) (φ t)
  sign_eq {s t : 𝓛} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S ∈ 𝒟 s t →
    S.IsInvertible → σ (φ s) (φ t) (carried a b S) = σ s t S

/-- Signs which are equal to signs that are kept. -/
theorem KeepsLine.of_isMultiple {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}
    (h : KeepsLine φ a b 𝒟 σ) (hτ : ∀ s t, IsMultiple 1 (𝒟 s t) (σ s t) (τ s t)) :
    KeepsLine φ a b 𝒟 τ := by
  refine ⟨h.mem, fun {s t p q S} hS i => ?_⟩
  rw [hτ s t S hS i, hτ (φ s) (φ t) _ (by rw [corner_carried]; exact h.mem hS)
    (isInvertible_carried i), h.sign_eq hS i]

/-- Signs in other coordinates are kept by the same isomorphisms. -/
theorem KeepsLine.conj {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ : 𝓛 → 𝓛 → BorderFunction E F} (h : KeepsLine φ a b 𝒟 σ) (e : E ≃L[ℝ] G) (f : F ≃L[ℝ] H) :
    KeepsLine φ (e.symm.trans (a.trans e)) (f.symm.trans (b.trans f))
      (fun s t => carriedClass e f (𝒟 s t)) fun s t => (σ s t).carried e f := by
  refine ⟨fun {s t T} hT => ?_, fun {s t p q S} hS i => ?_⟩
  · have h1 : b.toContinuousLinearMap ∘L (f.symm.toContinuousLinearMap ∘L T ∘L
        e.toContinuousLinearMap) ∘L a.symm.toContinuousLinearMap ∈ 𝒟 (φ s) (φ t) := h.mem hT
    change f.symm.toContinuousLinearMap ∘L _ ∘L e.toContinuousLinearMap ∈ 𝒟 (φ s) (φ t)
    convert h1 using 1
    ext x
    simp
  · have h1 : carried e.symm f.symm
        (carried (e.symm.trans (a.trans e)) (f.symm.trans (b.trans f)) S) =
          carried a b (carried e.symm f.symm S) :=
      ContinuousLinearMap.ext fun x => by simp [carried, Prod.map]
    exact (congrArg (fun S => σ (φ s) (φ t) S) h1).trans
      (h.sign_eq (corner_carried_symm_mem hS) (isInvertible_carried i))

variable [CompleteSpace E] [CompleteSpace F]

/-- Signs are kept if this is true of **one operator for each pair of limits**. -/
theorem KeepsLine.of_exists {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : ∀ s t, Orients (𝒟 s t) (σ s t)) (h𝒟 : ∀ s t, IsOperatorClass (𝒟 s t))
    (hm : ∀ {s t T}, T ∈ 𝒟 s t →
      b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 (φ s) (φ t))
    (h : ∀ s t, ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S ∈ 𝒟 s t ∧
      S.IsInvertible ∧ σ (φ s) (φ t) (carried a b S) = σ s t S) : KeepsLine φ a b 𝒟 σ := by
  refine ⟨hm, fun {s t m n T} hT hTi => ?_⟩
  obtain ⟨p, q, S, hS, hSi, h1⟩ := h s t
  have h2 := (hσ (φ s) (φ t)).carried (a := a.symm) (b := b.symm) (h𝒟 (φ s) (φ t))
  have h3 : σ (φ s) (φ t) (carried a b T) = σ (φ s) (φ t) (carried a b S) * sign S T :=
    h2.eq_mul_sign (hm hS) (hm hT) hSi hTi
  rw [h3, h1, (hσ s t).eq_mul_sign hS hT hSi hTi]

/-- **Signs stay the same under isomorphisms** while the limits move. -/
theorem KeepsLine.moving {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {𝒟 : Z → 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {ς : Z → 𝓛 → 𝓛 → BorderFunction E F} {z₀ : Z}
    (h : KeepsLine φ a b (𝒟 z₀) (ς z₀))
    (hς : ∀ s t, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => ς z s t)
    (hm : ∀ {z s t T}, T ∈ 𝒟 z s t →
      b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 z (φ s) (φ t)) (z : Z) :
    KeepsLine φ a b (𝒟 z) (ς z) := by
  refine ⟨hm, fun {s t p q S} hS hSi => ?_⟩
  obtain ⟨D, hD⟩ := hς s t
  obtain ⟨D', hD'⟩ := hς (φ s) (φ t)
  have h1 := hD.isMultiple (hD'.of_carried hD.toIsMoving fun z T hT => hm hT) (z₀ := z₀) (c := 1)
    (fun p q S hS i => (h.sign_eq hS i).trans (one_mul _).symm) z S hS hSi
  exact h1.trans (one_mul _)

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [CompleteSpace E'] [CompleteSpace F'] {a' : E' ≃L[ℝ] E'} {b' : F' ≃L[ℝ] F'}

/-- **Signs of direct sums** are kept if those of the summands are. -/
theorem KeepsLine.beside {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    {𝒟' : 𝓛 → 𝓛 → Set (E' →L[ℝ] F')} {σ' : 𝓛 → 𝓛 → BorderFunction E' F'}
    {𝒟₂ : 𝓛 → 𝓛 → Set (E × E' →L[ℝ] F × F')} {σ₂ : 𝓛 → 𝓛 → BorderFunction (E × E') (F × F')}
    {c : 𝓛 → 𝓛 → ℤ} (h : KeepsLine φ a b 𝒟 σ) (h' : KeepsLine φ a' b' 𝒟' σ')
    (h𝒟 : ∀ s t, IsOperatorClass (𝒟 s t)) (h𝒟' : ∀ s t, IsOperatorClass (𝒟' s t))
    (h𝒟₂ : ∀ s t, IsOperatorClass (𝒟₂ s t)) (hσ : ∀ s t, Orients (𝒟₂ s t) (σ₂ s t))
    (hs : ∀ s t, AreSumSigns (c s t) (𝒟 s t) (σ s t) (𝒟' s t) (σ' s t) (σ₂ s t))
    (h₂ : ∀ {s t T T'}, T ∈ 𝒟 s t → T' ∈ 𝒟' s t → T.prodMap T' ∈ 𝒟₂ s t)
    (hc : ∀ s t, c (φ s) (φ t) = c s t)
    (hm : ∀ {s t T}, T ∈ 𝒟₂ s t → (b.prodCongr b').toContinuousLinearMap ∘L T ∘L
      (a.prodCongr a').symm.toContinuousLinearMap ∈ 𝒟₂ (φ s) (φ t)) :
    KeepsLine φ (a.prodCongr a') (b.prodCongr b') 𝒟₂ σ₂ := by
  refine .of_exists hσ h𝒟₂ hm fun s t => ?_
  obtain ⟨p, q, S, hS, i⟩ := (h𝒟 s t).exists_isInvertible
  obtain ⟨p', q', S', hS', i'⟩ := (h𝒟' s t).exists_isInvertible
  refine ⟨_, _, together S S', by rw [corner_together]; exact h₂ hS hS',
    isInvertible_together i i', ?_⟩
  have h1 : corner (carried a b S) ∈ 𝒟 (φ s) (φ t) := by
    rw [corner_carried]
    exact h.mem hS
  have h2 : corner (carried a' b' S') ∈ 𝒟' (φ s) (φ t) := by
    rw [corner_carried]
    exact h'.mem hS'
  rw [← carried_together, hs _ _ _ _ h1 h2 (isInvertible_carried i) (isInvertible_carried i'),
    hs s t S S' hS hS' i i', hc, h.sign_eq hS i, h'.sign_eq hS' i']

end FurtherProofs.InstantonKnot
