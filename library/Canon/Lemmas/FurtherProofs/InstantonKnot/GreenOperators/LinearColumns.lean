/-
Operators on paths with further unknowns that are almost complex linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Columns

/-!
# Further unknowns that are almost complex linear

An operator on paths in a Hilbert space has further columns, which are complex linear up to a small
error.  When the operator becomes complex linear, the columns change by a small amount only.

## Main definition

* `FurtherProofs.InstantonKnot.AreLinearColumns J ε c`: the columns `c` are complex linear for `J`
  up to the error `ε`.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexFor.areLinearColumns`: two columns, if `J` carries the
  first one to the second one, up to a small error.
* `FurtherProofs.InstantonKnot.norm_le_linearised_withColumns`: **operators with almost complex
  linear columns** beside a static one are bounded below on the way to their complex linear part.
* `FurtherProofs.InstantonKnot.isLinearBeside_withColumns_of_le`: so they become complex linear.
-/

open ContinuousLinearMap MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Columns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C : H →L[ℝ] H} {m : ℕ} {ε ε' : ℝ}

/-- The columns `c` are complex linear for `J`, up to the error `ε`. -/
def AreLinearColumns (J : H →L[ℝ] H) (ε : ℝ) (c : Fin m → SquarePaths H) : Prop :=
  ∀ y : Fin m → ℝ,
    ‖∑ i, y i • c i + J.compLpL 2 volume (∑ i, pairI m y i • c i)‖ ≤ ε * ‖y‖

/-- The error may be larger. -/
theorem AreLinearColumns.mono {c : Fin m → SquarePaths H} (h : AreLinearColumns J ε c)
    (hε : ε ≤ ε') : AreLinearColumns J ε' c :=
  fun y => (h y).trans (by gcongr)

/-- **Two columns** are complex linear if `J` carries the first one to the second one. -/
theorem IsComplexFor.areLinearColumns (h : IsComplexFor R J C) {c : Fin 2 → SquarePaths H}
    (hc : ‖c 1 - J.compLpL 2 volume (c 0)‖ ≤ ε) : AreLinearColumns J ((1 + ‖J‖) * ε) c := by
  intro y
  have h2 : pairI 2 y 0 = -y 1 := by simp [pairI_apply]
  have h3 : pairI 2 y 1 = y 0 := by simp [pairI_apply]
  have h4 : ∑ i, y i • c i + J.compLpL 2 volume (∑ i, pairI 2 y i • c i) =
      y 1 • (c 1 - J.compLpL 2 volume (c 0)) +
        y 0 • J.compLpL 2 volume (c 1 - J.compLpL 2 volume (c 0)) := by
    simp only [Fin.sum_univ_two, h2, h3, map_add, map_sub, map_smul, h.apply_apply]
    module
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, one_mul, add_mul, mul_comm ε]
  refine add_le_add (mul_le_mul (norm_le_pi_norm y 1) hc (norm_nonneg _) (norm_nonneg _)) ?_
  rw [mul_comm _ ‖y‖]
  exact mul_le_mul (norm_le_pi_norm y 0) ((J.norm_compLp_le _).trans (by gcongr)) (norm_nonneg _)
    (norm_nonneg _)

/-- The columns of an operator on the way to its complex linear part. -/
private theorem exists_withColumns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K I U : E →L[ℝ] E) (c : Fin m → E) (r : ℝ) : ∃ c' : Fin m → E,
    withColumns K c - r • (withColumns K c + I.prodMap (pairI 0) ∘L withColumns K c ∘L
      U.prodMap (pairI m)) = withColumns (K - r • (K + I ∘L K ∘L U)) c' ∧
    ∀ y : Fin m → ℝ, ∑ i, y i • c' i =
      ∑ i, y i • c i + -(r • (∑ i, y i • c i + I (∑ i, pairI m y i • c i))) := by
  let ℓ : (Fin m → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (c i)
  have hℓ (y : Fin m → ℝ) : ℓ y = ∑ i, y i • c i := by simp [ℓ]
  let ℓ' : (Fin m → ℝ) →L[ℝ] E := ℓ - r • (ℓ + I ∘L ℓ ∘L pairI m)
  have h1 (y : Fin m → ℝ) : ∑ i, y i • ℓ' (Pi.single i 1) = ℓ' y := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 (y : Fin m → ℝ) : ℓ' y = ℓ y - r • (ℓ y + I (ℓ (pairI m y))) := rfl
  refine ⟨fun i => ℓ' (Pi.single i 1), ContinuousLinearMap.ext fun ⟨f, y⟩ =>
    Prod.ext ?_ (Subsingleton.elim _ _), fun y => ?_⟩
  · change (withColumns K c (f, y)).1 - r • ((withColumns K c (f, y)).1 +
      I (withColumns K c (U f, pairI m y)).1) = _
    simp only [withColumns_apply, ← hℓ, h1]
    simp only [h2, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]
    module
  · rw [h1, h2, hℓ, hℓ, sub_eq_add_neg]

/-- Operators with further columns on the way to their complex linear part. -/
private theorem IsComplexFor.exists_linearised (h : IsComplexFor R J C) (B : PathOperator H)
    (c : Fin m → SquarePaths H) (z : unitInterval) :
    ∃ (B' : PathOperator H) (c' : Fin m → SquarePaths H),
      linearised R J C z (withColumns (.id ℝ _ + B ∘L R) c) =
        withColumns (.id ℝ _ + B' ∘L R) c' ∧
      (∀ f, f + B' (R f) = f + B (R f) - (z / 2 : ℝ) • (f + B (R f) + J.compLpL 2 volume
        (onUnknowns R J C f + B (R (onUnknowns R J C f))))) ∧
      ∀ y : Fin m → ℝ, ∑ i, y i • c' i = ∑ i, y i • c i +
        -((z / 2 : ℝ) • (∑ i, y i • c i + J.compLpL 2 volume (∑ i, pairI m y i • c i))) := by
  obtain ⟨c₀, h0, -⟩ := exists_withColumns (.id ℝ _ + B ∘L R) (J.compLpL 2 volume)
    (onUnknowns R J C) (fun _ : Fin 2 => (0 : SquarePaths H)) (z / 2)
  have h1 := congrArg corner (h0.symm.trans
    (h.linearised_withColumns (B := B) z (c := fun _ => 0) (map_zero _)))
  rw [corner_withColumns, corner_withColumns] at h1
  obtain ⟨c', h2, h3⟩ := exists_withColumns (.id ℝ _ + B ∘L R) (J.compLpL 2 volume)
    (onUnknowns R J C) c (z / 2)
  exact ⟨_, c', h2.trans (congrArg (withColumns · c') h1),
    fun f => (DFunLike.congr_fun h1 f).symm, h3⟩

/-- The norm of the values. -/
private theorem norm_withColumns (B : PathOperator H) (c : Fin m → SquarePaths H)
    (f : SquarePaths H) (y : Fin m → ℝ) :
    ‖withColumns (.id ℝ _ + B ∘L R) c (f, y)‖ = ‖f + B (R f) + ∑ i, y i • c i‖ := by
  rw [withColumns_apply, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  rfl

/-- **Operators with almost complex linear columns** stay bounded below after `R` on the way to
their complex linear part if this is so on a dense set, whatever small terms are added to the
columns. -/
theorem IsComplexFor.norm_le_linearised (h : IsComplexFor R J C) {B : PathOperator H}
    {c : Fin m → SquarePaths H} (hc : AreLinearColumns J ε c) {𝒯 : Set (SquarePaths H)}
    (h𝒯 : Dense 𝒯) {z : unitInterval} {M : ℝ}
    (hM : ∀ f ∈ 𝒯, ∀ (y : Fin m → ℝ) (e : SquarePaths H), ‖e‖ ≤ ε * ‖y‖ →
      ‖R f‖ + ‖y‖ ≤ M * ‖f + B (R f) - (z / 2 : ℝ) • (f + B (R f) + J.compLpL 2 volume
        (onUnknowns R J C f + B (R (onUnknowns R J C f)))) + ∑ i, y i • c i + e‖)
    (x : SquarePaths H × (Fin m → ℝ)) :
    ‖R x.1‖ + ‖x.2‖ ≤ M * ‖linearised R J C z (withColumns (.id ℝ _ + B ∘L R) c) x‖ := by
  obtain ⟨B', c', h1, h2, h3⟩ := h.exists_linearised B c z
  obtain ⟨f, y⟩ := x
  rw [h1, norm_withColumns]
  refine h𝒯.induction (P := fun f => ‖R f‖ + ‖y‖ ≤ M * ‖f + B' (R f) + ∑ i, y i • c' i‖)
    (fun f hf => ?_) (isClosed_le (by fun_prop) (by fun_prop)) f
  rw [h2, h3, ← add_assoc]
  refine hM f hf y _ ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [z.2.1])]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [z.2.2])).trans (hc y)

/-- Operators with further columns that are bounded below after `R` on the way to their complex
linear part are bounded below. -/
theorem IsComplexFor.isBelow_linearised (h : IsComplexFor R J C) {B : PathOperator H}
    {c : Fin m → SquarePaths H} {z : unitInterval} {M : ℝ}
    (hM : ∀ x, ‖R x.1‖ + ‖x.2‖ ≤
      M * ‖linearised R J C z (withColumns (.id ℝ _ + B ∘L R) c) x‖) :
    IsBelow (linearised R J C z (withColumns (.id ℝ _ + B ∘L R) c)) := by
  obtain ⟨B', c', h1, -⟩ := h.exists_linearised B c z
  rw [h1] at hM ⊢
  refine isBelow_withColumns _ dense_univ (b := M) fun f _ y => ?_
  exact (hM (f, y)).trans_eq (by rw [norm_withColumns])

end Columns

section Beside

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R B K : PathOperator H} {R' : PathOperator H'} {m : ℕ} {ε : ℝ}

/-- Operators beside each other, if the first one has further unknowns. -/
private theorem greenTogether_withColumns_withoutBorder (A : PathOperator H) (B : PathOperator H')
    (c : Fin m → SquarePaths H) :
    greenTogether (withColumns A c) (withoutBorder B) =
      withColumns (greenSum A B) fun i => (lpProd H H' volume).symm (c i, 0) := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => Prod.ext ((lpProd H H' volume).injective ?_)
    (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  obtain ⟨⟨y, a⟩, rfl⟩ := (append m 0).surjective y
  refine ((lpProd H H' volume).apply_symm_apply _).trans ((congrArg Prod.fst (together_apply
    (S₁ := withColumns A c) (S₂ := withoutBorder B) (lpProd H H' volume f) y a)).trans ?_)
  have h2 := withColumns_apply (greenSum A B) (fun i => (lpProd H H' volume).symm (c i, 0))
    (f, append m 0 (y, a))
  refine Eq.trans ?_ (congrArg (fun w => lpProd H H' volume w.1) h2.symm)
  rw [withColumns_apply, map_add, map_sum, lpProd_greenSum]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (· • c i) (Fin.append_left y a i).symm)
  · simp [withoutBorder, Prod.snd_sum]

variable {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β' : H' →L[ℝ] H'}
  (hJ : IsComplexFor (greenSum R R') J C) (hK : K = .id ℝ _ + B ∘L R) {c : Fin m → SquarePaths H}
include hJ hK

/-- **Operators with almost complex linear columns** beside a static one are bounded below on the
way to their complex linear part if this is so on a dense set, also with small terms added to the
columns. -/
theorem norm_le_linearised_withColumns
    (hc : AreLinearColumns J ε fun i => (lpProd H H' volume).symm (c i, 0))
    {𝒯 : Set (SquarePaths (WithLp 2 (H × H')))} (h𝒯 : Dense 𝒯) {z : unitInterval} {M : ℝ}
    (h : ∀ f ∈ 𝒯, ∀ (y : Fin m → ℝ) (e), ‖e‖ ≤ ε * ‖y‖ →
      ‖greenSum R R' f‖ + ‖y‖ ≤ M * ‖greenSum K (greenOperator R' (.const ℝ β')) f - (z / 2 : ℝ) •
        (greenSum K (greenOperator R' (.const ℝ β')) f + J.compLpL 2 volume
          (greenSum K (greenOperator R' (.const ℝ β')) (onUnknowns (greenSum R R') J C f))) +
        ∑ i, y i • (lpProd H H' volume).symm (c i, 0) + e‖)
    (x : SquarePaths (WithLp 2 (H × H')) × (Fin (m + 0) → ℝ)) :
    ‖greenSum R R' x.1‖ + ‖x.2‖ ≤ M * ‖linearised (greenSum R R') J C z
      (greenTogether (withColumns K c) (withoutBorder (greenOperator R' (.const ℝ β')))) x‖ := by
  obtain ⟨B', hB'⟩ : ∃ B', greenSum K (greenOperator R' (.const ℝ β')) =
      .id ℝ _ + B' ∘L greenSum R R' := ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), by
    rw [hK]
    exact greenSum_id_add_comp _⟩
  rw [greenTogether_withColumns_withoutBorder, hB']
  rw [hB'] at h
  exact hJ.norm_le_linearised hc h𝒯 h x

/-- **Operators with further columns** that are bounded below become complex linear beside a static
one. -/
theorem isLinearBeside_withColumns_of_le (h : ∀ z : unitInterval, ∃ M : ℝ, ∀ x,
    ‖greenSum R R' x.1‖ + ‖x.2‖ ≤ M * ‖linearised (greenSum R R') J C z
      (greenTogether (withColumns K c) (withoutBorder (greenOperator R' (.const ℝ β')))) x‖) :
    IsLinearBeside R R' J C β' (withColumns K c) := by
  intro z
  obtain ⟨B', hB'⟩ : ∃ B', greenSum K (greenOperator R' (.const ℝ β')) =
      .id ℝ _ + B' ∘L greenSum R R' := ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), by
    rw [hK]
    exact greenSum_id_add_comp _⟩
  obtain ⟨M, hM⟩ := h z
  rw [greenTogether_withColumns_withoutBorder, hB'] at hM ⊢
  exact hJ.isBelow_linearised hM

end Beside

end FurtherProofs.InstantonKnot
