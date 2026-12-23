/-
The numbers read from a two-handle triple at a second basepoint.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# Two-handle triples at a second basepoint

Let `z` and `z'` be two points off the circles of a triple.  A triply periodic domain less its
value at `z'` is one for `z'`, with the same intersection numbers, so the signature is unchanged;
the Chern pairing of a class of triangles with it drops by twice that value.  When `z'` is reached
across the last circle of the third family these values are multiples of the coefficient of that
circle: the structure of the class moves by multiples of the cocore (Ozsváth and Szabó,
Lemma 2.19).

## Main results

* `FloerTheory.NegativeDefinite.hasTriangleChernPairing_rebase`: the pairing drops by `2 P(z')`.
* `FloerTheory.NegativeDefinite.isTripleSignature_rebase`: the signature is unchanged.
-/

open scoped Manifold Topology Matrix
open Set Matrix HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z z' : S}

omit [RiemannSurface S] in
/-- A triply periodic domain less its value at a second point is one there, with the same
boundary. -/
theorem hasPeriodicBoundary_rebase {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (h : HasPeriodicBoundary a b c z P ja jb jc) :
    HasPeriodicBoundary a b c z' (fun p => P p - P z') ja jb jc := by
  have hj : ∀ {others γ k}, HasCircleJump P others γ k →
      HasCircleJump (fun p => P p - P z') others γ k := fun h s hs => by
    filter_upwards [h s hs] with r hr
    omega
  exact ⟨fun x hx y hy => by simp only [h.1 x hx y hy], sub_self _, fun i => hj (h.2.2.1 i),
    fun i => hj (h.2.2.2.1 i), fun i => hj (h.2.2.2.2 i)⟩

/-- Triply periodic domains move to a second point. -/
theorem isTriplyPeriodicDomain_rebase {P : S → ℤ} (h : IsTriplyPeriodicDomain a b c z P) :
    IsTriplyPeriodicDomain a b c z' fun p => P p - P z' := by
  obtain ⟨ja, jb, jc, h⟩ := h
  exact ⟨ja, jb, jc, hasPeriodicBoundary_rebase h⟩

/-- The intersection numbers do not depend on the point. -/
theorem hasIntersectionPairing_rebase {P P' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) :
    HasIntersectionPairing a b c z' (fun p => P p - P z') (fun p => P' p - P' z') q := by
  obtain ⟨ja, jb, jc, ja', jb', jc', hP, hP', hq⟩ := h
  exact ⟨ja, jb, jc, ja', jb', jc', hasPeriodicBoundary_rebase hP,
    hasPeriodicBoundary_rebase hP', hq⟩

/-- Domains that span rationally at one point, moved to a second, span there. -/
theorem span_rebase (hz' : z' ∈ offTriple a b c) {ι : Type*} [Fintype ι]
    {P : ι → S → ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : ι → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    {R : S → ℤ} (hR : IsTriplyPeriodicDomain a b c z' R) :
    ∃ (m : ℤ) (r : ι → ℤ), m ≠ 0 ∧
      ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * (P i p - P i z') := by
  obtain ⟨m, r, hm, hr⟩ := hspan _ (isTriplyPeriodicDomain_rebase (z' := z) hR)
  refine ⟨m, r, hm, fun p hp => ?_⟩
  have h₁ := hr p hp
  have h₂ := hr z' hz'
  obtain ⟨_, _, _, hb⟩ := hR
  rw [hb.2.1] at h₂
  simp only [mul_sub, Finset.sum_sub_distrib, ← h₁, ← h₂]
  ring

/-- The signature does not depend on the point. -/
theorem isTripleSignature_rebase (hz' : z' ∈ offTriple a b c) {σ : ℤ}
    (h : IsTripleSignature a b c z σ) : IsTripleSignature a b c z' σ := by
  obtain ⟨N, P, M, hP, hspan, hM, hσ⟩ := h
  exact ⟨N, fun i p => P i p - P i z', M, fun i => isTriplyPeriodicDomain_rebase (hP i),
    fun R hR => span_rebase hz' hspan hR, fun i j => hasIntersectionPairing_rebase (hM i j), hσ⟩

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- Translations by a domain are translations by that domain less any constant. -/
theorem isTranslatedBy_sub_const
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P : S → ℤ} (h : IsTranslatedBy ψ ψ' P) (t : ℤ) :
    IsTranslatedBy ψ ψ' fun p => P p - t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + t, fun p hp => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hk p hp
  exact ⟨n, hn, by rwa [show n + (P p - t) + (k + t) = n + P p + k by ring]⟩

/-- **The Chern pairing at a second point** drops by twice the value of the domain there. -/
theorem hasTriangleChernPairing_rebase (hz : z ∈ offTriple a b c) (hz' : z' ∈ offTriple a b c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P : S → ℤ} (hP : P z = 0) {l : ℤ} (h : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernPairing z' ψ (fun p => P p - P z') (l - 2 * P z') := by
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, ⟨μ₁, n₁, hμ₁, hn₁, e₁⟩, ⟨μ₂, n₂, hμ₂, hn₂, e₂⟩, e⟩ := h
  obtain ⟨k₁, hk₁⟩ := id t₁
  obtain ⟨k₂, hk₂⟩ := id t₂
  have huniq : ∀ {p}, p ∈ offTriple a b c →
      ∀ {χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
        {n m : ℤ}, IsTriangleMultiplicity p χ n → IsTriangleMultiplicity p χ m → n = m := by
    intro p hp χ n m hn hm
    simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    exact (existsUnique_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hp.1.1 hp.1.2 hp.2 χ).unique hn hm
  obtain ⟨m, hm, hm₁⟩ := hk₁ z hz
  obtain ⟨m', hm', hm₁'⟩ := hk₁ z' hz'
  obtain ⟨o, ho, ho₂⟩ := hk₂ z hz
  obtain ⟨o', ho', ho₂'⟩ := hk₂ z' hz'
  have f₁ : n₁ = m + P z + k₁ := huniq hz hn₁ hm₁
  have f₂ : n₂ = o + (-P) z + k₂ := huniq hz hn₂ ho₂
  have f₃ : m = o := huniq hz hm ho
  have f₄ : m' = o' := huniq hz' hm' ho'
  simp only [Pi.neg_apply, hP] at f₁ f₂
  have t₂' := isTranslatedBy_sub_const t₂ (-P z')
  refine ⟨ψ₁, ψ₂, μ₁ - 2 * (m' + P z' + k₁), μ₂ - 2 * (o' + (-P) z' + k₂),
    isTranslatedBy_sub_const t₁ _, ?_, ⟨μ₁, _, hμ₁, hm₁', rfl⟩, ⟨μ₂, _, hμ₂, ho₂', rfl⟩, ?_⟩
  · rwa [show (fun p => (-P) p - -P z') = -fun p => P p - P z' from
      funext fun p => by simp; ring] at t₂'
  · simp only [Pi.neg_apply]
    omega

end FloerTheory.NegativeDefinite

end
