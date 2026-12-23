/-
Signs of pairs of operators over a cylinder which can be coupled.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OwnLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SumSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakCoupling
import Mathlib.Analysis.Convex.Contractible

/-!
# Pairs of operators which can be coupled

Let one operator over a cylinder become invertible with a further equation, and another one with a
further unknown.  A coupling of both may make the further equation and the further unknown
superfluous.  Then the coherent sign of the coupled operator is the product of those of the two
operators, up to the parity of the limit.  The further unknowns and equations may also be kept.

## Main definition

* `FurtherProofs.InstantonKnot.IsCoupling S₁ S₂ K`: the operators `K z` couple `S₁` and `S₂`.

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.isCoupling`: couplings which are bounded below.
* `FurtherProofs.InstantonKnot.OrientsMoving.eq_together_of_isCoupling`: the sign of a coupled
  operator.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_coupled`: **coherent signs of coupled
  operators.**
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin 1 → ℝ)}
  {S₂ : E₂ × (Fin 1 → ℝ) →L[ℝ] F₂ × (Fin 0 → ℝ)} {K : ℝ → E₁ × E₂ →L[ℝ] F₁ × F₂}

/-- The operators `K z` couple `S₁` with one further equation and `S₂` with one further unknown.
They are invertible for `z > 0`, and the first coupling makes the unknown negative for the solution
of `S₁` with the value one. -/
structure IsCoupling (S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin 1 → ℝ))
    (S₂ : E₂ × (Fin 1 → ℝ) →L[ℝ] F₂ × (Fin 0 → ℝ)) (K : ℝ → E₁ × E₂ →L[ℝ] F₁ × F₂) : Prop where
  isInvertible_fst : S₁.IsInvertible
  isInvertible_snd : S₂.IsInvertible
  continuous : Continuous K
  isInvertible {z : ℝ} : 0 < z → (K z).IsInvertible
  exists_eq : ∃ N : E₁ × E₂ →L[ℝ] F₁ × F₂,
    (∀ᶠ z in 𝓝[≥] 0, K z = (corner S₁).prodMap (corner S₂) + z • N) ∧ ∃ e b, S₁ (e, 0) = (0, 1) ∧
      (S₂ b).1 = (N (e, 0)).2 ∧ b.2 0 < 0

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

omit [CompleteSpace E₁] [CompleteSpace F₁] in
private theorem isInvertible_of_withoutBorder {T : E₁ →L[ℝ] F₁}
    (h : (withoutBorder T).IsInvertible) : T.IsInvertible := by
  obtain ⟨e, he⟩ := h
  have h1 (x : E₁ × (Fin 0 → ℝ)) : e x = (T x.1, x.2) := DFunLike.congr_fun he x
  refine .of_inverse (g := .fst ℝ E₁ _ ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ F₁ _)
    (ContinuousLinearMap.ext fun y => ?_) (ContinuousLinearMap.ext fun x => ?_)
  · exact congrArg Prod.fst ((h1 _).symm.trans (e.apply_symm_apply (y, 0)))
  · exact congrArg Prod.fst (e.symm_apply_eq.2 (h1 (x, 0)).symm)

/-- Weak couplings are invertible, and they have the sign of the direct sum. -/
private theorem OrientsMoving.exists_pos_of_weak {D : ℝ → E₁ × E₂ →L[ℝ] F₁ × F₂}
    {𝒟 : ℝ → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)} {σ : ℝ → BorderFunction (E₁ × E₂) (F₁ × F₂)}
    (h : OrientsMoving D 𝒟 σ) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    {N : E₁ × E₂ →L[ℝ] F₁ × F₂}
    (hN : ∀ᶠ z in 𝓝[≥] 0, K z = (corner S₁).prodMap (corner S₂) + z • N) {e : E₁}
    (he : S₁ (e, 0) = (0, 1)) {b : E₂ × (Fin 1 → ℝ)} (hb : (S₂ b).1 = (N (e, 0)).2)
    (hb0 : b.2 0 < 0) (hc : ∀ z, K z ∈ 𝒟 z) : ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      (K κ).IsInvertible ∧ σ κ (withoutBorder (K κ)) = σ 0 (together S₁ S₂) := by
  obtain ⟨c₁, h₁⟩ := exists_isInvertibleBy i₁
  obtain ⟨c₂, h₂⟩ := exists_isInvertibleBy i₂
  obtain ⟨c, hc1, hc₁, hc₂, hcN, hcb⟩ : ∃ c : ℝ, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c ∧ ‖N‖ ≤ c ∧
      (-b.2 0)⁻¹ ≤ c :=
    ⟨max (max 1 c₁) (max (max c₂ ‖N‖) (-b.2 0)⁻¹), by simp, by simp, by simp, by simp, by simp⟩
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hN
  refine ⟨min (δ / 2) (1 / (4 * c ^ 6)), lt_min (half_pos hδ) (by positivity), fun κ hκ hκ₀ => ?_⟩
  have hκδ : κ < δ := (hκ₀.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hκc : 4 * c ^ 6 * κ ≤ 1 := by
    rw [← le_div_iff₀' (by positivity)]
    exact hκ₀.trans (min_le_right _ _)
  have h0 (y : ℝ) : 0 ≤ max 0 (min y κ) := le_max_left _ _
  have h1 (y : ℝ) : max 0 (min y κ) ≤ κ := max_le hκ.le (min_le_right _ _)
  have h2 (y : ℝ) : K (max 0 (min y κ)) =
      (corner S₁).prodMap (corner S₂) + max 0 (min y κ) • N := hδ' ⟨h0 y, (h1 y).trans_lt hκδ⟩
  have h3 := (h.comap (f := fun y => max 0 (min y κ)) (by fun_prop)).eq_together_of_weak
    (κ := fun y => max 0 (min y κ)) (by fun_prop) h0
    (fun y => (mul_le_mul_of_nonneg_left (h1 y) (by positivity)).trans hκc) hc1 (h₁.mono hc₁)
    (h₂.mono hc₂) hcN (fun y => h2 y ▸ hc _) he hb ?_ (z₀ := 0) (z := κ) ?_ ?_
  · rw [← h2, eq_withoutBorder (withForms _ _), corner_withForms] at h3
    simp only [min_self, max_eq_right hκ.le, min_eq_left hκ.le, max_self] at h3
    exact ⟨isInvertible_of_withoutBorder h3.1, h3.2⟩
  · rw [← neg_neg (b.2 0), neg_le_neg_iff]
    exact inv_le_of_inv_le₀ (neg_pos.2 hb0) hcb
  · simp [hκ.le]
  · simp [hκ.le, hκ.ne']

/-- **Couplings which are bounded below.** -/
theorem IsMoving.isCoupling {D : ℝ → E₁ × E₂ →L[ℝ] F₁ × F₂}
    {𝒟 : ℝ → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)} (h : IsMoving D 𝒟) (i₁ : S₁.IsInvertible)
    (i₂ : S₂.IsInvertible) (hK : Continuous K) (hc : ∀ z, K z ∈ 𝒟 z)
    (hb : ∀ {z}, 0 < z → IsBelow (K z)) {N : E₁ × E₂ →L[ℝ] F₁ × F₂}
    (hN : ∀ᶠ z in 𝓝[≥] 0, K z = (corner S₁).prodMap (corner S₂) + z • N) {e : E₁}
    (he : S₁ (e, 0) = (0, 1)) {b : E₂ × (Fin 1 → ℝ)} (hb' : (S₂ b).1 = (N (e, 0)).2)
    (hb0 : b.2 0 < 0) : IsCoupling S₁ S₂ K where
  isInvertible_fst := i₁
  isInvertible_snd := i₂
  continuous := hK
  isInvertible {z} hz := by
    obtain ⟨_, _, R, hR, i⟩ := (h.isOperatorClass 0).exists_isInvertible
    obtain ⟨σ₀, hσ₀, -⟩ := (h.isOperatorClass 0).exists_orients hR i (one_mul 1)
    obtain ⟨σ, hσ, -⟩ := h.exists_orientsMoving hσ₀
    obtain ⟨κ₀, hκ₀, h1⟩ := hσ.exists_pos_of_weak i₁ i₂ hN he hb' hb0 hc
    have hκ : 0 < min z κ₀ := lt_min hz hκ₀
    have h2 := isInvertible_of_isBelow (T := fun y => K (max (min z κ₀) y)) (hK.comp (by fun_prop))
      (fun y => hb (hκ.trans_le (le_max_left _ _))) (z₀ := min z κ₀)
      (by simpa using (h1 _ hκ (min_le_right _ _)).1) z
    rwa [max_eq_right (min_le_left z κ₀)] at h2
  exists_eq := ⟨N, hN, e, b, he, hb', hb0⟩

/-- **The sign of a coupled operator** is the sign of the direct sum. -/
theorem OrientsMoving.eq_together_of_isCoupling {D : ℝ → E₁ × E₂ →L[ℝ] F₁ × F₂}
    {𝒟 : ℝ → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)} {σ : ℝ → BorderFunction (E₁ × E₂) (F₁ × F₂)}
    (h : OrientsMoving D 𝒟 σ) (hK : IsCoupling S₁ S₂ K) (hc : ∀ z, K z ∈ 𝒟 z) {z : ℝ}
    (hz : 0 < z) : σ z (withoutBorder (K z)) = σ 0 (together S₁ S₂) := by
  obtain ⟨N, hN, e, b, he, hb, hb0⟩ := hK.exists_eq
  obtain ⟨κ₀, hκ₀, h1⟩ := h.exists_pos_of_weak hK.isInvertible_fst hK.isInvertible_snd hN he hb hb0
    hc
  have hκ : 0 < min z κ₀ := lt_min hz hκ₀
  have h2 := (h.comap (f := fun y => max (min z κ₀) y) (by fun_prop)).eq_of_continuous
    (S := fun y => withoutBorder (K (max (min z κ₀) y)))
    ((hK.continuous.comp (by fun_prop)).prod_mapL ℝ continuous_const) (fun y => hc _)
    (fun y => isInvertible_withoutBorder (hK.isInvertible (hκ.trans_le (le_max_left _ _)))) z
      (min z κ₀)
  simp only [max_eq_right (min_le_left z κ₀), max_self] at h2
  exact h2.trans (h1 _ hκ (min_le_right _ _)).2

namespace IsSignedLine

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {Y₁ : ι → ι → Pieces E₁ F₁ (E₁ × E₁) (F₁ × F₁)}
  {Y₂ : ι → ι → Pieces E₂ F₂ (E₂ × E₂) (F₂ × F₂)} {𝒟₁ : 𝓛 → 𝓛 → Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : 𝓛 → 𝓛 → Set (E₂ →L[ℝ] F₂)} {σ₁ : 𝓛 → 𝓛 → BorderFunction E₁ F₁}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction E₂ F₂} {d : 𝓛 → ZMod 2}
  {𝒟 : ℝ → 𝓛 → 𝓛 → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}

/-- **Coherent signs of coupled operators.**  Two operators may be coupled, or their further
unknowns and equations may be kept.  Isomorphisms which keep the signs of both keep those of coupled
operators. -/
theorem exists_coupled (h₁ : IsSignedLine l Y₁ 𝒟₁ σ₁) (h₂ : IsSignedLine l Y₂ 𝒟₂ σ₂)
    (hd : ∀ s t, HasParity (𝒟₂ s t) (d s + d t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, ((Y₁ i j).beside (Y₂ i j)).IsBoundedBy c)
    (hD : ∀ s t, ∃ D, IsMoving D fun z => 𝒟 z s t)
    (hg : ∀ z r s t, ∀ᶠ i in l,
      IsGlueing l (fun j => (Y₁ i j).beside (Y₂ i j)) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (h₀ : ∀ {s t T₁ T₂}, T₁ ∈ 𝒟₁ s t → T₂ ∈ 𝒟₂ s t → T₁.prodMap T₂ ∈ 𝒟 0 s t) :
    ∃ τ, IsSignedLine l (fun i j => (Y₁ i j).beside (Y₂ i j)) (𝒟 1) τ ∧
      (∀ {s t S₁ S₂ K}, corner S₁ ∈ 𝒟₁ s t → corner S₂ ∈ 𝒟₂ s t → IsCoupling S₁ S₂ K →
        (∀ z, K z ∈ 𝒟 z s t) →
          τ s t (withoutBorder (K 1)) = (-1) ^ (d s).val * (σ₁ s t S₁ * σ₂ s t S₂)) ∧
      (∀ {s t p₁ q₁ p₂ q₂} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
        {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}, corner S₁ ∈ 𝒟₁ s t →
        corner S₂ ∈ 𝒟₂ s t → S₁.IsInvertible → S₂.IsInvertible →
        ∀ {K : ℝ → (E₁ × E₂) × (Fin (p₁ + p₂) → ℝ) →L[ℝ] (F₁ × F₂) × (Fin (q₁ + q₂) → ℝ)},
          Continuous K → (∀ z, corner (K z) ∈ 𝒟 z s t) → (∀ z, (K z).IsInvertible) →
            K 0 = together S₁ S₂ → τ s t (K 1) = (-1) ^ (p₁ * (p₂ + q₂)) *
              ((-1) ^ (d s * (p₁ + q₁ : ℕ)).val * (σ₁ s t S₁ * σ₂ s t S₂))) ∧
      ∀ {φ a₁ b₁ a₂ b₂}, KeepsLine φ a₁ b₁ 𝒟₁ σ₁ → KeepsLine φ a₂ b₂ 𝒟₂ σ₂ →
        (∀ s, d (φ s) = d s) → (∀ {z s t T}, T ∈ 𝒟 z s t →
          (b₁.prodCongr b₂).toContinuousLinearMap ∘L T ∘L
            (a₁.prodCongr a₂).symm.toContinuousLinearMap ∈ 𝒟 z (φ s) (φ t)) →
          KeepsLine φ (a₁.prodCongr a₂) (b₁.prodCongr b₂) (𝒟 1) τ := by
  choose e he using fun s t => (h₁.isOperatorClass s t).exists_hasParity
  choose D hD using hD
  obtain ⟨σ, hσ, h3⟩ := h₁.exists_beside h₂ (hg 0) h₀ he hd
  obtain ⟨τ, hτ, h4⟩ := hσ.exists_orientsMoving hg hc hD
  refine ⟨fun s t => τ s t 1, h4 1, fun {s t S₁ S₂ K} hS₁ hS₂ hK hK' => ?_,
    fun {s t p₁ q₁ p₂ q₂ S₁ S₂} hS₁ hS₂ i₁ i₂ {K} hK hK' hKi hK₀ => ?_,
      fun {φ a₁ b₁ a₂ b₂} k₁ k₂ hφ hm => ?_⟩
  · rw [(hτ s t).1.eq_together_of_isCoupling hK hK' one_pos,
      (hτ s t).2 _ (by rw [corner_together]; exact h₀ hS₁ hS₂)
        (isInvertible_together hK.isInvertible_fst hK.isInvertible_snd),
      h3 s t S₁ S₂ hS₁ hS₂ hK.isInvertible_fst hK.isInvertible_snd,
      ← he s t hS₁ hK.isInvertible_fst]
    simp
  · rw [(hτ s t).1.eq_of_continuous hK hK' hKi 1 0, hK₀,
      (hτ s t).2 _ (by rw [corner_together]; exact h₀ hS₁ hS₂) (isInvertible_together i₁ i₂),
      h3 s t S₁ S₂ hS₁ hS₂ i₁ i₂, ← he s t hS₁ i₁, one_mul]
  · refine ((k₁.beside k₂ h₁.isOperatorClass h₂.isOperatorClass hσ.isOperatorClass hσ.orients h3 h₀
      (fun s t => ?_) hm).of_isMultiple fun s t => (hτ s t).2).moving
        (ς := fun z s t => τ s t z) (fun s t => ⟨D s t, (hτ s t).1⟩) hm 1
    obtain ⟨p, q, S, hS, i⟩ := (h₁.isOperatorClass s t).exists_isInvertible
    rw [hφ, ← he s t hS i, ← he (φ s) (φ t) (S := carried a₁ b₁ S)
      (by rw [corner_carried]; exact k₁.mem hS) (isInvertible_carried i)]

end IsSignedLine

end FurtherProofs.InstantonKnot
