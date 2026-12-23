/-
The signs of operators over a line whose summands are changed one after the other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums

/-!
# Changes of the summands

The limits of operators over a line are direct sums of two terms.  First one of them is changed and
then the other one, in one order or in the other one.  The signs of these changes agree if one of
them has even index.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.mul_eq_mul_of_termSum`: **changes of the summands** may
  be made in either order.
-/

open Filter MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}

/-- Coherent signs for other labels. -/
theorem IsGreenLine.comp {H 𝓜 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {β : 𝓛 → H →L[ℝ] H}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsGreenLine hσ R β τ)
    (f : 𝓜 → 𝓛) : IsGreenLine hσ R (fun s => β (f s)) fun s t => τ (f s) (f t) :=
  ⟨h.isGreen, fun s => h.isInvertible (f s), fun _ _ _ => h.isSignedLine.isGlueing _ _ _,
    fun _ _ => h.isSignedLine.orients _ _, fun _ _ _ => h.isSignedLine.multiplies _ _ _⟩

/-- The summands of an invertible operator are invertible. -/
private theorem isInvertible_of_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E →L[ℝ] E} {T : F →L[ℝ] F}
    (h : (S.prodMap T).IsInvertible) : S.IsInvertible ∧ T.IsInvertible := by
  obtain ⟨e, he⟩ := h
  have h1 (v : E × F) : e v = (S v.1, T v.2) := DFunLike.congr_fun he v
  refine ⟨⟨.equivOfInverse S (.fst ℝ E F ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ E F)
    (fun x => ?_) fun x => ?_, rfl⟩, ⟨.equivOfInverse T
      (.snd ℝ E F ∘L e.symm.toContinuousLinearMap ∘L .inr ℝ E F) (fun x => ?_) fun x => ?_, rfl⟩⟩
  · have h2 : e.symm (S x, 0) = (x, 0) := e.symm_apply_eq.2 (by rw [h1, map_zero])
    exact congrArg Prod.fst h2
  · exact (congrArg Prod.fst (h1 (e.symm (x, 0)))).symm.trans
      (congrArg Prod.fst (e.apply_symm_apply (x, 0)))
  · have h2 : e.symm (0, T x) = (0, x) := e.symm_apply_eq.2 (by rw [h1, map_zero])
    exact congrArg Prod.snd h2
  · exact (congrArg Prod.snd (h1 (e.symm (0, x)))).symm.trans
      (congrArg Prod.snd (e.apply_symm_apply (0, x)))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The summands of an invertible static operator are invertible. -/
private theorem isInvertible_of_termSum {β₁ : H₁ →L[ℝ] H₁} {β₂ : H₂ →L[ℝ] H₂}
    (h : (greenOperator (greenSum R₁ R₂) (.const ℝ (termSum β₁ β₂))).IsInvertible) :
    (greenOperator R₁ (.const ℝ β₁)).IsInvertible ∧
      (greenOperator R₂ (.const ℝ β₂)).IsInvertible := by
  refine isInvertible_of_prodMap ?_
  have h1 : (greenOperator R₁ (.const ℝ β₁)).prodMap (greenOperator R₂ (.const ℝ β₂)) =
      (lpProd H₁ H₂ volume).toContinuousLinearMap ∘L
        greenOperator (greenSum R₁ R₂) (.const ℝ (termSum β₁ β₂)) ∘L
          (lpProd H₁ H₂ volume).symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => ((lpProd_greenOperator (fun _ => rfl) _).trans
      (congrArg _ ((lpProd H₁ H₂ volume).apply_symm_apply f))).symm
  rw [h1]
  exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ (h.comp ⟨_, rfl⟩)

variable {β : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))} {a a' : H₁ →L[ℝ] H₁} {c c' : H₂ →L[ℝ] H₂} {x x' y y' : 𝓛}

/-- **Changes of the two summands** may be made in either order: one of them has even index. -/
theorem IsGreenLine.mul_eq_mul_of_termSum (h : IsGreenLine hσ (greenSum R₁ R₂) β τ)
    (h₁ : IsGreen R₁) (h₂ : IsGreen R₂)
    (hx : β x = termSum a c) (hx' : β x' = termSum a c') (hy : β y = termSum a' c)
    (hy' : β y' = termSum a' c') {p q m n : ℕ}
    {T : SquarePaths H₁ × (Fin p → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q → ℝ)}
    {P : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    (hT : corner T ∈ greenHull σ R₁ a a') (hTi : T.IsInvertible)
    (hP : corner P ∈ greenHull σ R₂ c c') (hPi : P.IsInvertible) (hm : Even m) (hn : Even n) :
    τ x x' (greenTogether (withoutBorder (greenOperator R₁ (.const ℝ a))) P) *
        τ y y' (greenTogether (withoutBorder (greenOperator R₁ (.const ℝ a'))) P) =
      τ x y (greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ c)))) *
        τ x' y' (greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ c')))) := by
  have ia := isInvertible_of_termSum (hx ▸ h.isInvertible x)
  have ia' := isInvertible_of_termSum (hy' ▸ h.isInvertible y')
  obtain ⟨σ₁, l₁⟩ := h₁.exists_isGreenLine_of_isInvertible (β := fun s => cond s a' a) hσ
    (Bool.forall_bool.2 ⟨ia.1, ia'.1⟩)
  obtain ⟨σ₂, l₂⟩ := h₂.exists_isGreenLine_of_isInvertible (β := fun s => cond s c' c) hσ
    (Bool.forall_bool.2 ⟨ia.2, ia'.2⟩)
  obtain ⟨d, hd⟩ := l₂.exists_degree
  obtain ⟨υ, hυ, h3, -⟩ := (l₁.comp Prod.fst).exists_sum (l₂.comp Prod.snd)
    (𝓛 := Bool × Bool) fun s t => hd s.2 t.2
  have h4 : (fun s : Bool × Bool => β (cond s.1 (cond s.2 y' y) (cond s.2 x' x))) =
      fun s => termSum (cond s.1 a' a) (cond s.2 c' c) :=
    funext fun ⟨i, j⟩ => by cases i <;> cases j <;> assumption
  have h5 := h.comp fun s : Bool × Bool => cond s.1 (cond s.2 y' y) (cond s.2 x' x)
  rw [h4] at h5
  obtain ⟨ρ, hρ, h6⟩ := hυ.isSignedLine.exists_isMultiple h5.isSignedLine
  have h7 {s t : Bool × Bool} {p₁ q₁ p₂ q₂ : ℕ}
      {S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
      {S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)}
      (m₁ : corner S₁ ∈ greenHull σ R₁ (cond s.1 a' a) (cond t.1 a' a))
      (m₂ : corner S₂ ∈ greenHull σ R₂ (cond s.2 c' c) (cond t.2 c' c)) (i₁ : S₁.IsInvertible)
      (i₂ : S₂.IsInvertible) := (h6 s t (greenTogether S₁ S₂) (corner_carried_symm_mem (by
        rw [corner_together]
        exact prodMap_mem_pairHull m₁ m₂)) (isInvertible_carried
          (isInvertible_together i₁ i₂))).trans (congrArg (ρ s * ρ t * ·) (h3 m₁ m₂ i₁ i₂))
  have h8 (i : Bool) := h7 (s := (i, false)) (t := (i, true))
    (subset_hull _ (const_mem_greenOperators σ R₁ _)) hP
    (isInvertible_withoutBorder (l₁.isInvertible i)) hPi
  have h9 (i : Bool) := h7 (s := (false, i)) (t := (true, i)) hT
    (subset_hull _ (const_mem_greenOperators σ R₂ _)) hTi
    (isInvertible_withoutBorder (l₂.isInvertible i))
  have h10 : d false = d true := by
    have h11 := hd false true hP hPi
    rw [ZMod.natCast_eq_zero_iff_even.2 (hm.add hn)] at h11
    exact CharTwo.add_eq_zero.1 h11.symm
  simp only [l₁.apply_const, l₂.apply_const, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    pow_zero, ZMod.val_zero, one_mul, mul_one] at h8 h9
  refine (congrArg₂ (· * ·) (h8 false) (h8 true)).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) (h9 false) (h9 true)).symm)
  have h11 := (l₁.isSignedLine.orients false true).mul_self hT hTi
  have h12 := (l₂.isSignedLine.orients false true).mul_self hP hPi
  have h13 := neg_one_pow_mul_self (d true * (p + q : ℕ)).val
  rw [h10]
  linear_combination ρ (false, false) * ρ (false, true) * ρ (true, false) * ρ (true, true) *
    (h12 - h13 - ((-1) ^ (d true * (p + q : ℕ)).val) ^ 2 * h11)

end FurtherProofs.InstantonKnot
