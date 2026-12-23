/-
The factors of glued signs can be chosen once for all subsequences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionSums

/-!
# One choice of factors

Operators are glued over a sequence of manifolds with longer and longer necks.  Then their signs
multiply up to a factor for each manifold.  If this is known only for subsequences, the factors can
still be chosen once for all of them: at each place take an operator which splits nearly as well as
possible.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_eventuallyEq`: **one choice of the factors**.
* `FurtherProofs.InstantonKnot.MultipliesAlong.of_carried`: signs which are carried to signs that
  multiply do so with the same factors.
-/

open Filter

namespace FurtherProofs.InstantonKnot

open PropertyP

section Factors

variable {E F : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]
  [∀ n, CompleteSpace (F n)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- **One choice of the factors** of glued signs for all subsequences. -/
theorem exists_forall_eventuallyEq (P : ∀ n, Pieces (E n) (F n) (E₁ × E₂) (F₁ × F₂))
    (𝒟 : ∀ n, Set (E n →L[ℝ] F n)) (σ : ∀ n, BorderFunction (E n) (F n)) (𝒟₁ : Set (E₁ →L[ℝ] F₁))
    (σ₁ : BorderFunction E₁ F₁) (𝒟₂ : Set (E₂ →L[ℝ] F₂)) (σ₂ : BorderFunction E₂ F₂) :
    ∃ ρ : ℕ → ℤ, (∀ n, ρ n * ρ n = 1) ∧ ∀ {ψ : ℕ → ℕ}, Tendsto ψ atTop atTop → ∀ {χ : ℕ → ℤ},
      MultipliesAlong atTop (fun n => P (ψ n)) χ (fun n => 𝒟 (ψ n)) (fun n => σ (ψ n)) 𝒟₁ σ₁ 𝒟₂ σ₂ →
        χ =ᶠ[atTop] fun n => ρ (ψ n) := by
  by_cases h0 : ∃ (p₁ q₁ p₂ q₂ : ℕ) (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)), corner S₁ ∈ 𝒟₁ ∧ corner S₂ ∈ 𝒟₂ ∧
      S₁.IsInvertible ∧ S₂.IsInvertible ∧ σ₁ S₁ * σ₁ S₁ = 1 ∧ σ₂ S₂ * σ₂ S₂ = 1
  · obtain ⟨p₁, q₁, p₂, q₂, S₁, S₂, hS₁, hS₂, i₁, i₂, e₁, e₂⟩ := h0
    let Q (n k : ℕ) (T : E n →L[ℝ] F n) : Prop :=
      T ∈ 𝒟 n ∧ (P n).IsSplit T ((corner S₁).prodMap (corner S₂)) (1 / (k + 1))
    have h1 (n : ℕ) : ∃ s : ℤ, s * s = 1 ∧ ∀ k ≤ n, (∃ T, Q n k T) → ∃ T, Q n k T ∧
        (σ n ((P n).glued T (together S₁ S₂)) * σ n ((P n).glued T (together S₁ S₂)) = 1 →
          σ n ((P n).glued T (together S₁ S₂)) = s) := by
      by_cases h2 : ∃ k ≤ n, ∃ T, Q n k T
      · obtain ⟨k₀, hk₀, ⟨T, hT, hs⟩, hmax⟩ : ∃ k₀ ≤ n, (∃ T, Q n k₀ T) ∧
            ∀ k ≤ n, (∃ T, Q n k T) → k ≤ k₀ := by
          classical
          obtain ⟨k, hk, h3⟩ := h2
          exact ⟨Nat.findGreatest (fun k => ∃ T, Q n k T) n, Nat.findGreatest_le n,
            Nat.findGreatest_spec (P := fun k => ∃ T, Q n k T) hk h3,
            fun k hk h3 => Nat.le_findGreatest hk h3⟩
        have h3 (k : ℕ) (hk : k ≤ n) (h4 : ∃ T, Q n k T) : Q n k T :=
          ⟨hT, hs.mono (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (hmax k hk h4)))⟩
        by_cases h4 : σ n ((P n).glued T (together S₁ S₂)) *
          σ n ((P n).glued T (together S₁ S₂)) = 1
        · exact ⟨_, h4, fun k hk h5 => ⟨T, h3 k hk h5, fun _ => rfl⟩⟩
        · exact ⟨1, one_mul 1, fun k hk h5 => ⟨T, h3 k hk h5, fun h6 => (h4 h6).elim⟩⟩
      · exact ⟨1, one_mul 1, fun k hk h3 => (h2 ⟨k, hk, h3⟩).elim⟩
    choose s hs hs' using h1
    have e₃ := neg_one_pow_mul_self (p₁ * (p₂ + q₂))
    refine ⟨fun n => (-1) ^ (p₁ * (p₂ + q₂)) * s n * (σ₁ S₁ * σ₂ S₂), fun n => ?_,
      fun {ψ} hψ {χ} m => ?_⟩
    · linear_combination (s n * s n * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ +
        ((σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * hs n + (σ₂ S₂ * σ₂ S₂) * e₁ + e₂
    · obtain ⟨ε, hε, f⟩ := m.exists_eq hS₁ hS₂ i₁ i₂
      obtain ⟨δ, hδ, g⟩ := m.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
      rw [corner_together] at g
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε hδ)
      filter_upwards [f, g, hψ.eventually_ge_atTop k,
        m.exists_isSplit hS₁ hS₂ (ε := 1 / (k + 1)) (by positivity)] with n f g hn ⟨T, hT, h2⟩
      obtain ⟨T, ⟨hT, h2⟩, h3⟩ := hs' (ψ n) k hn ⟨T, hT, h2⟩
      have h4 := f T hT (h2.mono (hk.le.trans (min_le_left _ _)))
      have h5 := h3 ((m.orients n).mul_self (by rwa [Pieces.corner_glued])
        (g T (h2.mono (hk.le.trans (min_le_right _ _)))))
      rw [← h5, h4]
      linear_combination -(χ n * (σ₁ S₁ * σ₁ S₁) * (σ₂ S₂ * σ₂ S₂)) * e₃ -
        (χ n * (σ₂ S₂ * σ₂ S₂)) * e₁ - χ n * e₂
  · refine ⟨fun _ => 1, fun _ => one_mul 1, fun _ _ m => (h0 ?_).elim⟩
    obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := m.first.exists_isInvertible
    obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := m.second.exists_isInvertible
    exact ⟨p₁, q₁, p₂, q₂, S₁, S₂, hS₁, hS₂, i₁, i₂, m.orients_first.mul_self hS₁ i₁,
      m.orients_second.mul_self hS₂ i₂⟩

end Factors

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {E' F' E'' F'' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [CompleteSpace E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [CompleteSpace F'']
  {G H : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] {G' H' G'' H'' : Type*}
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [NormedAddCommGroup G''] [NormedSpace ℝ G''] [NormedAddCommGroup H''] [NormedSpace ℝ H'']
  {a : ∀ i, E i ≃L[ℝ] G i} {b : ∀ i, F i ≃L[ℝ] H i} {a' : E' ≃L[ℝ] G'} {b' : F' ≃L[ℝ] H'}
  {a'' : E'' ≃L[ℝ] G''} {b'' : F'' ≃L[ℝ] H''} {P : ∀ i, Pieces (E i) (F i) (E' × E'') (F' × F'')}
  {Q : ∀ i, Pieces (G i) (H i) (G' × G'') (H' × H'')} {χ : ι → ℤ} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
  {σ : ∀ i, BorderFunction (E i) (F i)} {𝒟' : Set (E' →L[ℝ] F')} {σ' : BorderFunction E' F'}
  {𝒟'' : Set (E'' →L[ℝ] F'')} {σ'' : BorderFunction E'' F''} {ℰ : ∀ i, Set (G i →L[ℝ] H i)}
  {τ : ∀ i, BorderFunction (G i) (H i)} {ℰ' : Set (G' →L[ℝ] H')} {τ' : BorderFunction G' H'}
  {ℰ'' : Set (G'' →L[ℝ] H'')} {τ'' : BorderFunction G'' H''}

/-- **Signs which are carried to signs that multiply** do so with the same factors. -/
theorem MultipliesAlong.of_carried (h : MultipliesAlong l Q χ ℰ τ ℰ' τ' ℰ'' τ'')
    (hP : IsExhausting l P)
    (hPQ : ∀ᶠ i in l, (P i).IsCarried (Q i) (a i) (b i) (a'.prodCongr a'') (b'.prodCongr b''))
    (hσ : ∀ i, Orients (𝒟 i) (σ i)) (hσ' : Orients 𝒟' σ') (hσ'' : Orients 𝒟'' σ'')
    (h𝒟 : ∀ i, IsOperatorClass (𝒟 i)) (h𝒟' : IsOperatorClass 𝒟') (h𝒟'' : IsOperatorClass 𝒟'')
    (hc : ∀ i, hull (𝒟 i) = 𝒟 i)
    (hab : ∀ i, ∀ D ∈ 𝒟 i,
      (b i).toContinuousLinearMap ∘L D ∘L (a i).symm.toContinuousLinearMap ∈ ℰ i)
    (hab' : ∀ D ∈ 𝒟', b'.toContinuousLinearMap ∘L D ∘L a'.symm.toContinuousLinearMap ∈ ℰ')
    (hab'' : ∀ D ∈ 𝒟'', b''.toContinuousLinearMap ∘L D ∘L a''.symm.toContinuousLinearMap ∈ ℰ'')
    (e : ∀ i, IsMultiple 1 (𝒟 i) (σ i) ((τ i).carried (a i).symm (b i).symm))
    (e' : IsMultiple 1 𝒟' σ' (τ'.carried a'.symm b'.symm))
    (e'' : IsMultiple 1 𝒟'' σ'' (τ''.carried a''.symm b''.symm)) :
    MultipliesAlong l P χ 𝒟 σ 𝒟' σ' 𝒟'' σ'' := by
  have k := h.carried (a := fun i => (a i).symm) (b := fun i => (b i).symm) (a' := a'.symm)
    (b' := b'.symm) (a'' := a''.symm) (b'' := b''.symm) hP (hPQ.mono fun i hi => hi.symm)
  refine ⟨⟨hP, h𝒟, h𝒟', h𝒟'', fun h₁ h₂ hε => ?_⟩, hσ, hσ', hσ'',
    fun p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂ => ?_⟩
  · filter_upwards [k.exists_isSplit (hab' _ h₁) (hab'' _ h₂) hε] with i ⟨T, hT, hs⟩
    obtain ⟨_, _, S, hS, -⟩ := (h𝒟 i).exists_isInvertible
    exact ⟨T, hc i ▸ ⟨_, hS, (k.whole i).sub_mem (hab i _ hS) hT⟩, hs⟩
  · obtain ⟨ε, hε, f⟩ := k.exists_eq (hab' _ h₁) (hab'' _ h₂) i₁ i₂
    obtain ⟨δ, hδ, g⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₂)
    rw [corner_together] at g
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    filter_upwards [f, g] with i f g T hT hs
    have h1 := f T (hab i T hT) (hs.mono (min_le_left _ _))
    rw [e i _ (by rwa [Pieces.corner_glued]) (g T (hs.mono (min_le_right _ _))), e' S₁ h₁ i₁,
      e'' S₂ h₂ i₂] at h1
    simpa only [one_mul] using h1

end FurtherProofs.InstantonKnot
