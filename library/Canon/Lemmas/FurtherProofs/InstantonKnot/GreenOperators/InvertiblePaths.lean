/-
Invertible operators which move continuously.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing

/-!
# Invertible operators along a path

Fredholm operators become invertible with finitely many further unknowns and equations. If the
operators move continuously along a path, we find unknowns and equations for all of them, such that
the invertible operators move continuously, too. So there are such operators from one limit to
another one, if the limits and the Green operator move.

## Main results

* `FurtherProofs.InstantonKnot.exists_continuous_corner_eq`: paths of operators.
* `FurtherProofs.InstantonKnot.exists_continuous_isInvertible`: paths of limits.
-/

open ContinuousLinearMap (fst snd inr)
open FloerAnalysis (fibreMul)
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {K : unitInterval → E →L[ℝ] F}

/-- Up to the time `s` the operators `K` are corners of a path of invertible operators. -/
private def IsCornerUntil (K : unitInterval → E →L[ℝ] F) (s : unitInterval) : Prop :=
  ∃ (m n : ℕ) (T : unitInterval → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)), Continuous T ∧
    ∀ v, corner (T v) = K (min v s) ∧ (T v).IsInvertible

/-- The path goes on as long as `S` stays invertible with the corners `K`. -/
private theorem IsCornerUntil.of_le (hK : Continuous K) {s s' : unitInterval}
    (h : IsCornerUntil K s) (hs : s ≤ s') {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hS : ∀ v ∈ Icc s s', (withCorner S (K v)).IsInvertible) : IsCornerUntil K s' := by
  obtain ⟨m, n, T, hT, hTi⟩ := h
  obtain ⟨e, he⟩ := hS s ⟨le_rfl, hs⟩
  let c (v : unitInterval) : unitInterval := max s (min v s')
  have hc : Continuous c := by fun_prop
  let V (v : unitInterval) : E × (Fin p → ℝ) →L[ℝ] E × (Fin p → ℝ) :=
    e.symm.toContinuousLinearMap ∘L withCorner S (K (c v))
  have hV : Continuous V := continuous_const.clm_comp ((continuous_withCorner S).comp (hK.comp hc))
  let w : (Fin p → ℝ) →L[ℝ] F := fst ℝ _ _ ∘L S ∘L inr ℝ _ _
  let e₁ : ((Fin m → ℝ) × (Fin p → ℝ)) ≃L[ℝ] (Fin (m + p) → ℝ) := .ofFinrankEq (by simp)
  let e₂ : ((Fin n → ℝ) × (Fin p → ℝ)) ≃L[ℝ] (Fin (n + p) → ℝ) := .ofFinrankEq (by simp)
  let V' (v : unitInterval) : E × (Fin (m + p) → ℝ) →L[ℝ] E × (Fin p → ℝ) :=
    V v ∘L (ContinuousLinearMap.id ℝ E).prodMap (snd ℝ _ _ ∘L e₁.symm.toContinuousLinearMap)
  let A (v : unitInterval) : E × (Fin (m + p) → ℝ) →L[ℝ] F × (Fin n → ℝ) :=
    T (min v s) ∘L (fst ℝ _ _ ∘L V' v).prod
      (fst ℝ _ _ ∘L e₁.symm.toContinuousLinearMap ∘L snd ℝ _ _)
  let R (v : unitInterval) : E × (Fin (m + p) → ℝ) →L[ℝ] F × (Fin (n + p) → ℝ) :=
    (fst ℝ _ _ ∘L A v + w ∘L snd ℝ _ _ ∘L V' v).prod
      (e₂.toContinuousLinearMap ∘L (snd ℝ _ _ ∘L A v).prod (snd ℝ _ _ ∘L V' v))
  have hV' : Continuous V' := hV.clm_comp continuous_const
  have hA : Continuous A := (hT.comp (by fun_prop)).clm_comp
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((continuous_const.clm_comp hV').prodMk continuous_const))
  have hR : Continuous R := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (((continuous_const.clm_comp hA).add
      (continuous_const.clm_comp (continuous_const.clm_comp hV'))).prodMk
        (continuous_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          ((continuous_const.clm_comp hA).prodMk (continuous_const.clm_comp hV')))))
  have hR' (v) (x : E) (a : Fin m → ℝ) (c : Fin p → ℝ) : R v (x, e₁ (a, c)) =
      ((T (min v s) ((V v (x, c)).1, a)).1 + w (V v (x, c)).2,
        e₂ ((T (min v s) ((V v (x, c)).1, a)).2, (V v (x, c)).2)) := by
    simp [R, A, V']
  have hw (L : E →L[ℝ] F) (x : E) (c : Fin p → ℝ) : (withCorner S L (x, c)).1 = L x + w c := by
    have h1 : S (x, c) = S (x, 0) + S (0, c) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    simp [withCorner, h1, w]
    abel
  refine ⟨m + p, n + p, R, hR, fun v => ⟨?_, ?_⟩⟩
  · ext x
    have h1 := hR' v x 0 0
    rw [show ((0 : Fin m → ℝ), (0 : Fin p → ℝ)) = 0 from rfl, map_zero] at h1
    have h2 : e (V v (x, 0)) = withCorner S (K (c v)) (x, 0) := e.apply_symm_apply _
    have h3 : K s (V v (x, 0)).1 + w (V v (x, 0)).2 = K (c v) x := by
      rw [← hw, ← he]
      refine (congrArg Prod.fst h2).trans ?_
      rw [hw, map_zero, add_zero]
    rw [corner_apply, h1]
    have h4 := DFunLike.congr_fun (hTi (min v s)).1 (V v (x, 0)).1
    rw [corner_apply] at h4
    dsimp only
    rw [h4]
    obtain h | h := le_total v s
    · have h5 : V v (x, 0) = (x, 0) := by
        refine e.injective (h2.trans ?_)
        rw [show c v = s from max_eq_left ((min_le_left _ _).trans h), ← he]
        rfl
      rw [h5, min_eq_left h, min_eq_left h, min_eq_left (h.trans hs), map_zero, add_zero]
    · rw [min_eq_right h, min_self, h3, show c v = min v s' from max_eq_right (le_min h hs)]
  · obtain ⟨f, hf⟩ := (hTi (min v s)).2
    obtain ⟨g, hg⟩ : (V v).IsInvertible :=
      (ContinuousLinearMap.isInvertible_equiv (f := e.symm)).comp
        (hS _ ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩)
    have h1 := hR' v
    rw [← hf, ← hg] at h1
    refine ⟨.ofBijective (R v) (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero (R v)).2 ?_))
      (LinearMap.range_eq_top.2 ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    · rintro ⟨x, b⟩ hz
      obtain ⟨⟨a, d⟩, rfl⟩ := e₁.surjective b
      rw [h1, Prod.mk_eq_zero, map_eq_zero_iff _ e₂.injective, Prod.mk_eq_zero] at hz
      have h0 := hz.1
      rw [hz.2.2, map_zero, add_zero] at h0
      have h2 : f ((g (x, d)).1, a) = 0 := Prod.ext h0 hz.2.1
      have h3 := Prod.mk_eq_zero.1 ((map_eq_zero_iff _ f.injective).1 h2)
      have h4 := (map_eq_zero_iff _ g.injective).1 (Prod.ext h3.1 hz.2.2 : g (x, d) = 0)
      rw [Prod.mk_eq_zero] at h4
      rw [h4.1, h4.2, h3.2]
      simp
    · rintro ⟨r, t⟩
      obtain ⟨⟨b, d⟩, rfl⟩ := e₂.surjective t
      exact ⟨((g.symm ((f.symm (r - w d, b)).1, d)).1, e₁ ((f.symm (r - w d, b)).2,
        (g.symm ((f.symm (r - w d, b)).1, d)).2)), by simp [h1]⟩

/-- **Continuous paths of corners**: if each operator of a continuous path becomes invertible with
finitely many further unknowns and equations, then all of them do at once, continuously. -/
theorem exists_continuous_corner_eq (hK : Continuous K)
    (h : ∀ v, ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S = K v ∧ S.IsInvertible) :
    ∃ (m n : ℕ) (T : unitInterval → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)), Continuous T ∧
      ∀ v, corner (T v) = K v ∧ (T v).IsInvertible := by
  choose p q S hS hi using h
  obtain ⟨t, h0, ht, ⟨k, hk⟩, h1⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => {v | (withCorner (S i) (K v)).IsInvertible})
    (fun i => isOpen_iff_mem_nhds.2 fun v hv =>
      ((continuous_withCorner (S i)).comp hK).continuousAt.eventually
        (ContinuousLinearMap.IsInvertible.eventually_nhds hv))
    (fun v _ => mem_iUnion.2 ⟨v, show (withCorner (S v) (K v)).IsInvertible by
      rw [← hS, withCorner_corner]
      exact hi v⟩)
  have h2 (i : ℕ) : IsCornerUntil K (t i) := by
    induction i with
    | zero =>
      exact ⟨_, _, fun _ => S 0, continuous_const, fun v =>
        ⟨by rw [h0, hS, min_eq_right unitInterval.nonneg'], hi 0⟩⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := h1 i
      exact ih.of_le hK (ht i.le_succ) fun v hv => hj hv
  obtain ⟨m, n, T, hT, h3⟩ := h2 k
  exact ⟨m, n, T, hT, fun v => by
    have h4 := h3 v
    rwa [hk k le_rfl, min_eq_left unitInterval.le_one'] at h4⟩

end

/-- **Invertible operators that move continuously** exist along each path. -/
theorem exists_continuous_isInvertible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {σ : ℝ} (hσ : σ * σ = 1)
    {R : unitInterval → SquarePaths H →L[ℝ] SquarePaths H} (hR : Continuous R)
    (hG : ∀ v, IsGreen (R v)) {β₀ β₁ : unitInterval → H →L[ℝ] H}
    (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (hi₀ : ∀ v, (greenOperator (R v) (.const ℝ (β₀ v))).IsInvertible)
    (hi₁ : ∀ v, (greenOperator (R v) (.const ℝ (β₁ v))).IsInvertible) :
    ∃ (m n : ℕ) (T : unitInterval → SquarePaths H × (Fin m → ℝ) →L[ℝ]
      SquarePaths H × (Fin n → ℝ)), Continuous T ∧
        ∀ v, corner (T v) ∈ greenOperators σ (R v) (β₀ v) (β₁ v) ∧ (T v).IsInvertible := by
  obtain ⟨b, hb, h1⟩ := exists_terms hσ h₀ h₁
  have h2 (v) : greenOperator (R v) (b v) ∈ greenOperators σ (R v) (β₀ v) (β₁ v) :=
    ⟨b v, (h1 v).1, (h1 v).2, rfl⟩
  obtain ⟨m, n, T, hT, h3⟩ := exists_continuous_corner_eq (K := fun v => greenOperator (R v) (b v))
    (continuous_const.add (((fibreMul volume 2).continuous.comp hb).clm_comp hR)) fun v => by
      obtain ⟨m, n, S, hS, i⟩ := ((hG v).isOperatorClass hσ (hi₀ v) (hi₁ v)).exists_corner_eq (h2 v)
      exact ⟨m, n, S, hS, i⟩
  exact ⟨m, n, T, hT, fun v => ⟨(h3 v).1 ▸ h2 v, (h3 v).2⟩⟩

end FurtherProofs.InstantonKnot
