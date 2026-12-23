/-
Coherent signs of convex sets of invertible operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Convex sets of invertible operators

For each pair of limits let there be a convex set of invertible operators over a cylinder.  If the
operators in these sets are glued from each other, there are coherent signs which are one on all of
them.

## Main results

* `FurtherProofs.InstantonKnot.IsGlueing.hasGluedSign`: one glued operator is enough at each place
  of the cut.
* `FurtherProofs.InstantonKnot.exists_isSignedLine_of_convex`: **signs of convex sets** of
  invertible operators.
-/

open Filter Set

namespace FurtherProofs.InstantonKnot

/-- **The sign of glued operators** is known if it is known for one of them at each place of the
cut. -/
theorem IsGlueing.hasGluedSign {ι E F E₁ F₁ E₂ F₂ : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F} {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {s : ℤ} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hσ : Orients 𝒟 σ) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hs : ∀ ε > 0, ∀ᶠ i in l, ∃ T ∈ 𝒟, (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε ∧
      σ ((P i).glued T (together S₁ S₂)) = s) : HasGluedSign l P 𝒟 σ S₁ S₂ s := by
  have i₀ := isInvertible_together i₁ i₂
  obtain ⟨ε₁, hε₁, e₁⟩ := h.isExhausting.exists_sign_glued_eq i₀ i₀ (by
    rw [sub_self]
    exact zero_mem _)
  obtain ⟨ε₂, hε₂, e₂⟩ := h.isExhausting.exists_isInvertible_glued i₀
  rw [corner_together] at e₁ e₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [e₁, e₂, hs _ (lt_min hε₁ hε₂)] with i f₁ f₂ ⟨T₀, hT₀, s₀, h₀⟩ T hT hTs
  rw [hσ.eq_mul_sign (S := (P i).glued T₀ (together S₁ S₂)) (by rwa [Pieces.corner_glued])
    (by rwa [Pieces.corner_glued]) (f₂ T₀ (s₀.mono (min_le_right _ _)))
      (f₂ T (hTs.mono (min_le_right _ _))), h₀, f₁ T₀ T (s₀.mono (min_le_left _ _))
        (hTs.mono (min_le_left _ _)) (h.whole.sub_mem hT₀ hT), sign_self, mul_one]

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 𝒦 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}

/-- **Signs of convex sets** of invertible operators. -/
theorem exists_isSignedLine_of_convex
    (hg : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h : ∀ s t, 𝒦 s t ⊆ 𝒟 s t) (hc : ∀ s t, Convex ℝ (𝒦 s t)) (hn : ∀ s t, (𝒦 s t).Nonempty)
    (hi : ∀ {s t K}, K ∈ 𝒦 s t → K.IsInvertible)
    (hK : ∀ r s t, ∀ᶠ i in l, ∀ K ∈ 𝒦 r s, ∀ K' ∈ 𝒦 s t, ∀ ε > 0, ∀ᶠ j in l, ∃ T ∈ 𝒦 r t,
      (Y i j).IsSplit T (K.prodMap K') ε) :
    ∃ σ, IsSignedLine l Y 𝒟 σ ∧ ∀ {s t K}, K ∈ 𝒦 s t → σ s t (withoutBorder K) = 1 := by
  choose K hK' using hn
  have h𝒟 (s t : 𝓛) : IsOperatorClass (𝒟 s t) := (hg s s t).exists.choose_spec.second
  choose σ hσ hσ1 using fun s t => (h𝒟 s t).exists_orients (S := withoutBorder (K s t))
    (h s t (hK' s t)) (isInvertible_withoutBorder (hi (hK' s t))) (one_mul 1)
  have h1 {s t : 𝓛} {T : E →L[ℝ] F} (hT : T ∈ 𝒦 s t) : σ s t (withoutBorder T) = 1 := by
    have h2 (u : unitInterval) : AffineMap.lineMap (K s t) T (u : ℝ) ∈ 𝒦 s t :=
      (hc s t).lineMap_mem (hK' s t) hT u.2
    have h3 := (hσ s t).eq_of_path (fun A hA B hB => (h𝒟 s t).sub_mem hA hB)
      (K := fun u => AffineMap.lineMap (K s t) T (u : ℝ)) (by fun_prop) (fun u => hi (h2 u))
        fun u => h s t (h2 u)
    simpa [hσ1] using h3
  refine ⟨σ, ⟨hg, hσ, fun r s t => ?_⟩, h1⟩
  filter_upwards [hg r s t, hK r s t] with i g hK
  refine g.multiplies_of_pair (S₁ := withoutBorder (K r s)) (S₂ := withoutBorder (K s t)) (hσ r t)
    (hσ r s) (hσ s t) (h r s (hK' r s)) (h s t (hK' s t))
    (isInvertible_withoutBorder (hi (hK' r s))) (isInvertible_withoutBorder (hi (hK' s t)))
      (g.hasGluedSign (hσ r t) (isInvertible_withoutBorder (hi (hK' r s)))
        (isInvertible_withoutBorder (hi (hK' s t))) fun ε hε => ?_)
  filter_upwards [hK _ (hK' r s) _ (hK' s t) ε hε] with j ⟨T, hT, hTs⟩
  refine ⟨T, h r t hT, hTs, ?_⟩
  rw [glued_withoutBorder, h1 hT, hσ1, hσ1]
  simp

end FurtherProofs.InstantonKnot
