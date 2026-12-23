/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SplitIdeal

/-!
# Split exactness of equivariant `K_0` for one split quotient

Let `p : R → S` be an equivariant map of algebras with a multiplicative equivariant section, and
let `J` be the ideal that `p` sends to zero with a unit adjoined.  Then the classes over `J` of
rank zero are the classes over `R` that vanish over `S`.

## Main results

* `FurtherNotions.CrossedProduct.IsSplitQuotient`: the hypotheses.
* `FurtherNotions.CrossedProduct.IsSplitQuotient.exists_map_eq`: the classes that vanish over the
  quotient come from the ideal.
* `FurtherNotions.CrossedProduct.IsSplitQuotient.eq_zero_of_map_eq_zero`: the classes of rank zero of
  the ideal map injectively.
-/

open Matrix KTheory

namespace FurtherNotions.CrossedProduct

variable {G R S J : Type*} [Group G] [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] [Ring J]
  [Algebra ℂ J]

/-- A quotient `p` of `R` with a section `s` and the algebra `J` of the elements that `p` sends
to the scalars. -/
structure IsSplitQuotient (σR : G →* (R →ₐ[ℂ] R)) (σS : G →* (S →ₐ[ℂ] S))
    (σJ : G →* (J →ₐ[ℂ] J)) (p : R →ₐ[ℂ] S) (s : S →ₐ[ℂ] R) (i : J →ₐ[ℂ] R)
    (ε : J →ₐ[ℂ] ℂ) : Prop where
  /-- The quotient is equivariant. -/
  map_proj : ∀ g r, p (σR g r) = σS g (p r)
  /-- The section is equivariant. -/
  map_sec : ∀ g x, s (σS g x) = σR g (s x)
  /-- The inclusion is equivariant. -/
  map_incl : ∀ g x, i (σJ g x) = σR g (i x)
  /-- The augmentation is invariant. -/
  map_aug : ∀ g x, ε (σJ g x) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (ε x)
  /-- The section splits the quotient. -/
  proj_sec : ∀ x, p (s x) = x
  /-- The quotient is scalar on `J`. -/
  proj_incl : ∀ x, p (i x) = algebraMap ℂ S (ε x)
  /-- The inclusion is injective. -/
  injective : Function.Injective i
  /-- The elements that the quotient sends to the scalars are in `J`. -/
  exists_incl_eq : ∀ r c, p r = algebraMap ℂ S c → ∃ x, i x = r

namespace IsSplitQuotient

variable {σR : G →* (R →ₐ[ℂ] R)} {σS : G →* (S →ₐ[ℂ] S)} {σJ : G →* (J →ₐ[ℂ] J)}
  {p : R →ₐ[ℂ] S} {s : S →ₐ[ℂ] R} {i : J →ₐ[ℂ] R} {ε : J →ₐ[ℂ] ℂ} [Nontrivial S]

/-- A matrix over `R` that the quotient sends to a complex matrix comes from `J`. -/
theorem exists_matrix_map_eq (h : IsSplitQuotient σR σS σJ p s i ε) {κ : Type*}
    {M : Matrix κ κ R} {M₀ : Matrix κ κ ℂ} (hp : M.map p = M₀.map (algebraMap ℂ S)) :
    ∃ E : Matrix κ κ J, E.map i = M ∧ E.map ε = M₀ := by
  choose E hE using fun a b => h.exists_incl_eq (M a b) (M₀ a b) (congrFun (congrFun hp a) b)
  refine ⟨Matrix.of E, Matrix.ext fun a b => hE a b, Matrix.ext fun a b => ?_⟩
  exact (algebraMap ℂ S).injective ((h.proj_incl (E a b)).symm.trans
    ((congrArg p (hE a b)).trans (congrFun (congrFun hp a) b)))

variable [TopologicalSpace G]

/-- **The classes that vanish over the quotient come from the ideal.** -/
theorem exists_map_eq (h : IsSplitQuotient σR σS σJ p s i ε) {y : equivariantK0 σR}
    (hp : equivariantK0.map p h.map_proj y = 0) :
    ∃ z : equivariantK0 σJ,
      equivariantK0.map ε h.map_aug z = 0 ∧ equivariantK0.map i h.map_incl z = y := by
  obtain ⟨n, k, ρ, hρ, e, he, heq, e₀, he₀, hc₀, hd, hdq, rfl⟩ := exists_eq_idemClass_sub_scalar y
  obtain ⟨m, θ, hθ, w, w', he₁, heq₁, hd₁, hdq₁, -, -, -, hp₁, hy⟩ :=
    exists_conj_section h.map_proj h.map_sec h.proj_sec hρ he heq hd hdq hp
  obtain ⟨E, hE, hEε⟩ := h.exists_matrix_map_eq hp₁
  have hEi : IsIdempotentElem E :=
    Matrix.map_injective h.injective (by simp only [Matrix.map_mul, hE, he₁.eq])
  have hEq : Intertwines σJ (padRep ρ θ) (padRep ρ θ) E :=
    Intertwines.of_map i h.injective h.map_incl (hE ▸ heq₁)
  have hF : IsIdempotentElem ((padMatrix m e₀).map (algebraMap ℂ J)) := by
    rw [IsIdempotentElem, ← Matrix.map_mul, (isIdempotentElem_padMatrix m he₀).eq]
  have hFq : Intertwines σJ (padRep ρ θ) (padRep ρ θ) ((padMatrix m e₀).map (algebraMap ℂ J)) :=
    intertwines_map_algebraMap fun g => by
      simp [padRep, padMatrix, fromBlocks_multiply, hc₀ g]
  refine ⟨idemClass σJ _ (continuous_padRep hρ hθ) E hEi hEq -
    idemClass σJ _ (continuous_padRep hρ hθ) _ hF hFq, ?_, ?_⟩
  · rw [map_sub, map_idemClass, map_idemClass, sub_eq_zero]
    exact idemClass_of_eq _ _ _ _ _ (hEε.trans (Matrix.ext fun a b => (ε.commutes _).symm))
  · rw [hy, map_sub, map_idemClass, map_idemClass, idemClass_of_eq _ _ he₁ _ heq₁ hE,
      idemClass_of_eq _ _ hd₁ _ hdq₁ (map_map_algebraMap i _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ} {e₀ : Matrix ι ι ℂ}

/-- An idempotent with the scalar part `e₀` has the class of `e₀` when it has that class over
`R`. -/
theorem eq_of_map_incl_eq (h : IsSplitQuotient σR σS σJ p s i ε) (hρ : Continuous ρ)
    {e : Matrix ι ι J} (he : IsIdempotentElem e) (heq : Intertwines σJ ρ ρ e)
    (hd : IsIdempotentElem (e₀.map (algebraMap ℂ J)))
    (hdq : Intertwines σJ ρ ρ (e₀.map (algebraMap ℂ J))) (hε : e.map ε = e₀)
    (hi : equivariantK0.map i h.map_incl
      (idemClass σJ ρ hρ e he heq - idemClass σJ ρ hρ _ hd hdq) = 0) :
    idemClass σJ ρ hρ e he heq = idemClass σJ ρ hρ _ hd hdq := by
  rw [map_sub, map_idemClass, map_idemClass, sub_eq_zero] at hi
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, hconj⟩ :=
    exists_conj_pad_of_idemClass_eq hρ _ _ _ _ hi
  rw [map_map_algebraMap, ← padMatrix_map m e₀, ← padMatrix_map m e] at hconj
  have hpe : ((padMatrix m e).map i).map p = (padMatrix m e₀).map (algebraMap ℂ S) := by
    rw [padMatrix_map, padMatrix_map, padMatrix_map, ← hε]
    exact congrArg (padMatrix m) (Matrix.ext fun a b => h.proj_incl _)
  obtain ⟨v, v', hv, hv', j₁, j₂, hconj', hpv, hpv', -, -⟩ := exists_conj_map_eq_one h.map_proj
    h.map_sec h.proj_sec hw hw' h₁ h₂ hpe hconj
  obtain ⟨V, hV, -⟩ := h.exists_matrix_map_eq (M₀ := 1)
    (hpv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  obtain ⟨V', hV', -⟩ := h.exists_matrix_map_eq (M₀ := 1)
    (hpv'.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have hinj : Function.Injective
      fun M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) J => M.map i :=
    Matrix.map_injective h.injective
  refine add_right_cancel (b := idemClass σJ θ hθ 1 IsIdempotentElem.one intertwines_one) ?_
  rw [← idemClass_padMatrix hρ he heq hθ, ← idemClass_padMatrix hρ hd hdq hθ]
  refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.of_conj (w := V) (w' := V')
    (Intertwines.of_map i h.injective h.map_incl (hV ▸ hv))
    (Intertwines.of_map i h.injective h.map_incl (hV' ▸ hv'))
    (hinj (by simp only [Matrix.map_mul, hV, hV', j₁, Matrix.map_one _ (map_zero i) (map_one i)]))
    (hinj (by simp only [Matrix.map_mul, hV, hV', j₂, Matrix.map_one _ (map_zero i) (map_one i)]))
    (isIdempotentElem_padMatrix m he) (heq.pad θ) (hinj ?_))
  simp only [Matrix.map_mul, hV]
  rw [hconj', ← padMatrix_map m e₀ (algebraMap ℂ J), map_map_algebraMap]

/-- **Classes of rank zero of the ideal map injectively.** -/
theorem eq_zero_of_map_eq_zero (h : IsSplitQuotient σR σS σJ p s i ε) {z : equivariantK0 σJ}
    (hε : equivariantK0.map ε h.map_aug z = 0) (hi : equivariantK0.map i h.map_incl z = 0) :
    z = 0 := by
  obtain ⟨n, k, ρ, hρ, e, he, heq, e₀, he₀, hc₀, hd, hdq, rfl⟩ := exists_eq_idemClass_sub_scalar z
  obtain ⟨m, θ, hθ, u, u', he₁, heq₁, hd₁, hdq₁, -, -, -, hε₁, hy⟩ :=
    exists_conj_section (s := Algebra.ofId ℂ J) h.map_aug
      (fun g r => by simp [Algebra.ofId_apply]) (fun x => ε.commutes x) hρ he heq hd hdq hε
  rw [hy] at hi ⊢
  exact sub_eq_zero.2 (h.eq_of_map_incl_eq _ he₁ heq₁ hd₁ hdq₁
    (hε₁.trans (by ext; simp [Algebra.algebraMap_self])) hi)

end IsSplitQuotient

end FurtherNotions.CrossedProduct
