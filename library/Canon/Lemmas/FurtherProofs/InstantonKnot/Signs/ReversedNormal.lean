/-
Normal form of the signs over a cylinder which is read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Signs over a cylinder which is read backwards

If a cylinder is read backwards, the limits of the operators over it and the pieces change their
places.  So signs which multiply have to be changed by signs which depend on the degrees of the
limits.

## Main definition

* `FurtherProofs.InstantonKnot.reversedSigns f a b d σ`: the signs `σ`, read backwards.

## Main result

* `FurtherProofs.InstantonKnot.IsNormalLine.reversed`: **the normal form** of these signs.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 𝓛' : Type*} {l : Filter ι} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {Y : ι → ι → Pieces E F (E × E) (F × F)}
  {Y' : ι → ι → Pieces G H (G × G) (H × H)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
  {𝒟' : 𝓛' → 𝓛' → Set (G →L[ℝ] H)} {Γ Γ' : Type*} [Group Γ] [MulAction Γ 𝓛] [Group Γ']
  [MulAction Γ' 𝓛'] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {a' : Γ' →* G ≃L[ℝ] G}
  {b' : Γ' →* H ≃L[ℝ] H} {C : Set 𝓛} {C' : Set 𝓛'} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}
  {τ' : 𝓛' → 𝓛' → BorderFunction G H}

/-- The signs `σ`, carried over by isomorphisms, with the limits in the other order.  The function
`d` gives the degrees of the limits. -/
def reversedSigns (f : 𝓛' → 𝓛) (A : E ≃L[ℝ] G) (B : F ≃L[ℝ] H) (d : 𝓛' → ZMod 2)
    (σ : 𝓛 → 𝓛 → BorderFunction E F) (s t : 𝓛') : BorderFunction G H :=
  ⟨fun S => (-1) ^ (d t * (d s + d t)).val * (σ (f t) (f s)).carried A B S⟩

/-- The signs of the limits cancel the sign of the order of the pieces. -/
private theorem neg_one_pow_mul_eq (r s t : ZMod 2) : (-1 : ℤ) ^ (t * (r + t)).val *
    (-1) ^ ((t + s) * (s + r)).val = (-1) ^ (s * (r + s)).val * (-1) ^ (t * (s + t)).val := by
  revert r s t
  decide

variable {f : 𝓛' → 𝓛} {A : E ≃L[ℝ] G} {B : F ≃L[ℝ] H} {d : 𝓛' → ZMod 2} {θ : Γ' → Γ}

/-- **The normal form of signs which are read backwards.** -/
theorem IsNormalLine.reversed [CompleteSpace G] [CompleteSpace H]
    (hσ : IsNormalLine l Y 𝒟 a b C τ σ) (h𝒟 : ∀ s t, IsOperatorClass (𝒟 s t))
    (h𝒟' : ∀ s t, 𝒟' s t ⊆ carriedClass A B (𝒟 (f t) (f s)))
    (hm : ∀ r s t, ∀ᶠ i in l, Multiplies l (Y' i) ((-1) ^ ((d t + d s) * (d s + d r)).val)
      (carriedClass A B (𝒟 (f t) (f r))) ((σ (f t) (f r)).carried A B)
      (carriedClass A B (𝒟 (f s) (f r))) ((σ (f s) (f r)).carried A B)
      (carriedClass A B (𝒟 (f t) (f s))) ((σ (f t) (f s)).carried A B))
    (hf : ∀ g s, f (g • s) = θ g • f s) (hA : ∀ g x, A (a (θ g) x) = a' g (A x))
    (hB : ∀ g x, B (b (θ g) x) = b' g (B x)) (hd : ∀ (g : Γ') s, d (g • s) = d s)
    (hC : ∀ s ∈ C', f s ∈ C) (hC' : ∀ s ∈ C', d s = 0)
    (hτ : ∀ s ∈ C', ∀ t ∈ C', IsMultiple 1 (𝒟' s t) ((τ (f t) (f s)).carried A B) (τ' s t)) :
    IsNormalLine l Y' 𝒟' a' b' C' τ' (reversedSigns f A B d σ) where
  orients s t := ⟨fun {p q p' q' S S'} hS hS' i i' => by
    have h1 := (hσ.orients (f t) (f s)).carried (a := A) (b := B) (h𝒟 _ _)
    rw [← h1.mul_eq_sign (h𝒟' s t hS) (h𝒟' s t hS') i i']
    refine (mul_mul_mul_comm (G := ℤ) _ _ _ _).trans ?_
    rw [neg_one_pow_mul_self, one_mul]⟩
  multiplies r s t := by
    filter_upwards [hm r s t] with i h p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h1⟩ := h S₁ S₂ (h𝒟' r s hS₁) (h𝒟' s t hS₂) i₁ i₂
    refine ⟨ε, hε, h1.mono fun j hj T hT hs =>
      (congrArg ((-1) ^ (d t * (d r + d t)).val * ·) (hj T (h𝒟' r t hT) hs)).trans ?_⟩
    change _ = _ * (1 * ((-1) ^ (d s * (d r + d s)).val * (σ (f s) (f r)).carried A B S₁ *
      ((-1) ^ (d t * (d s + d t)).val * (σ (f t) (f s)).carried A B S₂)))
    linear_combination ((-1) ^ (p₁ * (p₂ + q₂)) * ((σ (f s) (f r)).carried A B S₁ *
      (σ (f t) (f s)).carried A B S₂)) * neg_one_pow_mul_eq (d r) (d s) (d t)
  isKept g s t p q S hS i := by
    have h1 := hσ.isKept (θ g) (f t) (f s) (carried A.symm B.symm S)
      (corner_carried_symm_mem (h𝒟' s t hS)) (isInvertible_carried i)
    have h2 : carried A.symm B.symm (carried (a' g) (b' g) S) =
        carried (a (θ g)) (b (θ g)) (carried A.symm B.symm S) := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h3 : (a' g).symm (A x.1) = A ((a (θ g)).symm x.1) := by
        rw [(a' g).symm_apply_eq, ← hA, (a (θ g)).apply_symm_apply]
      have h4 (z : H) : B.symm (b' g z) = b (θ g) (B.symm z) := by
        rw [B.symm_apply_eq, hB, B.apply_symm_apply]
      change (B.symm (b' g (S ((a' g).symm (A x.1), x.2)).1), (S ((a' g).symm (A x.1), x.2)).2) =
        (b (θ g) (B.symm (S (A ((a (θ g)).symm x.1), x.2)).1), (S (A ((a (θ g)).symm x.1), x.2)).2)
      rw [h4, h3]
    change (-1) ^ (d (g • t) * (d (g • s) + d (g • t))).val * σ (f (g • t)) (f (g • s))
      (carried A.symm B.symm (carried (a' g) (b' g) S)) =
        1 * ((-1) ^ (d t * (d s + d t)).val * (σ (f t) (f s)).carried A B S)
    rw [h2, hf, hf, hd, hd, one_mul]
    exact congrArg (_ * ·) (h1.trans (one_mul _))
  eq_given {s t} hs ht p q S hS i := by
    have h1 := hσ.eq_given (hC t ht) (hC s hs) (carried A.symm B.symm S)
      (corner_carried_symm_mem (h𝒟' s t hS)) (isInvertible_carried i)
    refine (hτ s hs t ht S hS i).trans (congrArg (1 * ·) (h1.trans ?_))
    change 1 * (σ (f t) (f s)).carried A B S = (-1) ^ (d t * (d s + d t)).val * _
    rw [hC' t ht, zero_mul, ZMod.val_zero, pow_zero]

end FurtherProofs.InstantonKnot
