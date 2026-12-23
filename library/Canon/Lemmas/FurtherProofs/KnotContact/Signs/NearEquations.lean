/-
Problems with near equations have the same sign.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Values

/-!
# Near equations

The added equations of a framed problem with one end may be changed by little, and the images of
its added unknowns may be multiplied by positive numbers: the problem remains framed, with bounds,
and its sign remains the same.

## Main results

* `KnotContact.exists_isInvertible_of_near`: invertible operators with near equations.
* `KnotContact.EndProblem.exists_isPiece_of_near`: problems with near equations.
* `KnotContact.EndOperator.IsCap.exists_hasSign_of_near`: they have the same sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (BorderedOperator)

/-- An invertible operator remains so if the coefficients of its added equations are changed by a
small factor. -/
theorem exists_isInvertible_of_near (n : ℕ) (A M : ℝ) : ∃ η > 0,
    ∀ {U Q : Type} [Fintype U] [Fintype Q] (P : BorderedOperator 3 U Q)
      (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)), P.IsAdmissible n A → P.IsInvertible M →
        (∀ i z, ‖f i z - P.form i z‖ ≤ η * ‖P.form i z‖) →
          { P with form := f }.IsAdmissible n (2 * |A|) ∧
            { P with form := f }.IsInvertible (2 * M) := by
  obtain ⟨C, hC, hv⟩ := ScaledHalfPlane.exists_norm_value_sub_le 3 n A
  set B : ℝ := |M| * (C * |A|) + 1 with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hη : (2 * B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hA : A ≤ 2 * |A| := by linarith [le_abs_self A, abs_nonneg A]
  refine ⟨(2 * B)⁻¹, by positivity, fun {U Q} _ _ P f hP h hf => ?_⟩
  have hsupp : ∀ i, (f i).support ⊆ (P.form i).support := fun i z hz => by
    rw [Finsupp.mem_support_iff] at hz ⊢
    exact fun h0 => hz (by simpa [h0] using hf i z)
  have hsum : ∀ i, ((P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ |A| := fun i =>
    (hP.sum_form_le i).trans (le_abs_self A)
  refine ⟨⟨hP.isMarking, hP.card_le, hP.isWeight.mono hA, hP.continuousOn_term,
    fun z hz => (hP.norm_term_le z hz).trans hA, hP.continuousOn_vector,
    fun j => (hP.eLpNorm_vector_le j).trans (ENNReal.ofReal_le_ofReal hA),
    fun i z hz => hP.form_mem i z (hsupp i hz), fun i => ?_⟩,
    h.of_form (ε := (2 * B)⁻¹ * (C * |A|)) hP.isMarking hP.isWeight hP.form_mem
    (fun i z hz => hP.form_mem i z (hsupp i hz)) (by positivity) ?_ fun i ξ v hvc hξ => ?_⟩
  · rw [Finsupp.sum_of_support_subset _ (hsupp i) _ fun z _ => by simp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum i) zero_le_two)
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hP.isWeight.pos z (hP.form_mem i z hz)).le
    have h1 := (norm_le_insert' (f i z) (P.form i z)).trans (add_le_add le_rfl ((hf i z).trans
      (mul_le_of_le_one_left (norm_nonneg _) hη)))
    linarith
  · have h1 : M * (C * |A|) ≤ B :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans (by linarith)
    calc M * ((2 * B)⁻¹ * (C * |A|)) = (2 * B)⁻¹ * (M * (C * |A|)) := by ring
      _ ≤ (2 * B)⁻¹ * B := by gcongr
      _ = 1 / 2 := by field_simp
  · rw [Finsupp.sum_of_support_subset _ (hsupp i) _ fun _ _ => rfl, Finsupp.sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ (P.form i).support, |f i z (v z) - P.form i z (v z)|
        ≤ ∑ z ∈ (P.form i).support, (2 * B)⁻¹ * (C * ‖ξ‖) * (‖P.form i z‖ / P.weight z) :=
          Finset.sum_le_sum fun z hz => ?_
      _ = (2 * B)⁻¹ * (C * ‖ξ‖) * ((P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * B)⁻¹ * (C * ‖ξ‖) * |A| := by
          gcongr
          exact hsum i
      _ = _ := by ring
    have h1 := (hv P.marks P.weight hP.isMarking hP.card_le hP.isWeight P.boundary ξ v hvc hξ z
      (hP.form_mem i z hz)).1
    rw [← le_div_iff₀' (hP.isWeight.pos z (hP.form_mem i z hz))] at h1
    calc |f i z (v z) - P.form i z (v z)| ≤ ‖f i z - P.form i z‖ * ‖v z‖ :=
          (f i z - P.form i z).le_opNorm (v z)
      _ ≤ (2 * B)⁻¹ * ‖P.form i z‖ * (C * ‖ξ‖ / P.weight z) := by
          gcongr
          exact hf i z
      _ = _ := by ring

/-- A problem remains a piece if its equations are changed by little and the images of its unknowns
are multiplied by positive numbers. -/
theorem EndProblem.exists_isPiece_of_near (n : ℕ) (A M : ℝ) : ∃ η > 0,
    ∀ (δ : ℝ) (Z : EndProblem) (f f' : Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ))
      (c : Fin Z.unknowns → ℝ), Z.IsPiece n A M δ → (∀ j, 0 < c j) →
      (∀ i ξ, Z.form i ξ = (f i).sum fun z ℓ => ℓ (ξ z)) →
      (∀ i z, ‖f' i z - f i z‖ ≤ η * ‖f i z‖) →
      IsPiece { Z with
        image := fun j => c j • Z.image j
        form := fun i ξ => (f' i).sum fun z ℓ => ℓ (ξ z) } n (2 * |A|) (2 * M) δ := by
  obtain ⟨η, hη, h⟩ := exists_isInvertible_of_near n A M
  refine ⟨η, hη, fun δ Z f f' c hZ hc hf hff' => ?_⟩
  obtain ⟨hn, hn', X, g, a, b, hX, hF, ha, hb, hi, hsupp, hg, hadm, hinv⟩ := hZ
  obtain rfl : g = f := funext fun i => finsupp_eq_of_sum_eq fun ξ => (hg i ξ).symm.trans (hf i ξ)
  have hA : A ≤ 2 * |A| := by linarith [le_abs_self A, abs_nonneg A]
  have hs : ∀ i, (f' i).support ⊆ (g i).support := fun i z hz => by
    rw [Finsupp.mem_support_iff] at hz ⊢
    exact fun h0 => hz (by simpa [h0] using hff' i z)
  have hac : ∀ j, (a j / c j) • c j • Z.image j = a j • Z.image j := fun j => by
    rw [smul_smul, div_mul_cancel₀ _ (hc j).ne']
  have h1 := h (⟨X, Gluing.endWeight X δ 0, fun s => (Z.frame s).range, Z.potential,
    fun j => a j • Z.image j, fun i => b i • g i⟩ :
      BorderedOperator 3 (Fin Z.unknowns) (Fin Z.equations)) (fun i => b i • f' i) hadm hinv
    fun i z => by
      rw [Finsupp.smul_apply, Finsupp.smul_apply, ← smul_sub, norm_smul, norm_smul,
        mul_left_comm]
      gcongr
      exact hff' i z
  refine ⟨hn, hn', X, f', fun j => a j / c j, b, fun x hx => ⟨(hX x hx).1, (hX x hx).2.trans hA⟩,
    hF.mono hA, fun j => div_pos (ha j) (hc j), hb, fun j z hz h => ?_,
    fun i z hz => ⟨(hsupp i z (hs i hz)).1, (hsupp i z (hs i hz)).2.trans hA⟩, fun _ _ => rfl, ?_⟩
  · simp [hi j z hz (hA.trans h)]
  · simp only [hac]
    exact h1

namespace EndOperator.IsCap

variable {top : EndOperator} {r : Vec}

/-- **Near equations have the same sign**: the equations of a framed problem may be changed by
little, and the images of its added unknowns may be multiplied by positive numbers. -/
theorem exists_hasSign_of_near (h : top.IsCap r) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    ∀ (N : ℕ) (A M : ℝ), ∃ (η A' M' : ℝ), 0 < η ∧ ∀ (Z : EndProblem) (σ : ℤˣ)
      (f f' : Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ)) (c : Fin Z.unknowns → ℝ),
      Z.IsComparable top r → (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
      Z.IsPiece N A M δ → Z.HasSign top r σ → (∀ j, 0 < c j) →
      (∀ i ξ, Z.form i ξ = (f i).sum fun z ℓ => ℓ (ξ z)) →
      (∀ i z, ‖f' i z - f i z‖ ≤ η * ‖f i z‖) →
      let Z' : EndProblem := { Z with
        image := fun j => c j • Z.image j
        form := fun i ξ => (f' i).sum fun z ℓ => ℓ (ξ z) }
      Z'.IsPiece N A' M' δ ∧ Z'.IsComparable top r ∧ Z'.HasSign top r σ := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isFramed_iff
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h.exists_realisation
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨η, hη, h₁⟩ := EndProblem.exists_isPiece_of_near N A M
  refine ⟨η, 2 * |A|, 2 * M, hη, fun Z σ f f' c hZ hi hp hs hc hf hff' => ?_⟩
  have hsupp : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf := by
    obtain ⟨-, -, X, g, a, b, -, -, -, -, -, h₂, hg, -⟩ := hp
    obtain rfl : g = f := funext fun i => finsupp_eq_of_sum_eq fun ξ =>
      (hg i ξ).symm.trans (hf i ξ)
    exact fun i z hz => (h₂ i z hz).1
  let ψ (t : ℝ) (j : Fin Z.unknowns) : ℂ → Vec := Real.exp (t * Real.log (c j)) • Z.image j
  let g (t : ℝ) (i : Fin Z.equations) : ℂ →₀ (Vec →L[ℝ] ℝ) := f i + t • (f' i - f i)
  let q (t : ℝ) (i : Fin Z.equations) (ξ : ℂ → Vec) : ℝ := (g t i).sum fun z ℓ => ℓ (ξ z)
  have hψ0 : ψ 0 = Z.image := funext fun j => by simp [ψ]
  have hψ1 : ψ 1 = fun j => c j • Z.image j := funext fun j => by
    simp only [ψ, one_mul, Real.exp_log (hc j)]
  have hq0 : q 0 = Z.form := funext₂ fun i ξ => by simp [q, g, hf]
  have hq1 : q 1 = fun i ξ => (f' i).sum fun z ℓ => ℓ (ξ z) := funext₂ fun i ξ => by
    have h₂ : g 1 i = f' i := Finsupp.ext fun z => by simp [g]
    simp only [q, h₂]
  have hq : ∀ i, IsContinuousForm fun t => q t i := fun i => by
    let e := (f i).support.equivFin
    refine ⟨_, fun k _ => (e.symm k).1, fun k t => g t i (e.symm k).1, fun k =>
      ⟨continuous_const, ?_, fun _ => hsupp i _ (e.symm k).2⟩, fun t ξ => ?_⟩
    · simp only [g, Finsupp.add_apply, Finsupp.smul_apply]
      fun_prop
    · rw [e.symm.sum_comp (fun z : (f i).support => g t i z.1 (ξ z.1)),
        Finset.sum_coe_sort (f i).support fun z => g t i z (ξ z)]
      refine Finsupp.sum_of_support_subset _ (fun z hz => ?_) _ fun _ _ => rfl
      rw [Finsupp.mem_support_iff] at hz ⊢
      refine fun h₂ => hz ?_
      have h₃ : f' i z = 0 := by simpa [h₂] using hff' i z
      simp [g, h₂, h₃]
  obtain ⟨ρ, hρ⟩ := hZ.image_far
  obtain ⟨ρ', hρ'⟩ := hZ.isOver.eq_top
  have hψ : ∀ t j, ∀ z ∈ upperHalf, max ρ ρ' ≤ ‖z‖ → ψ t j z = 0 := fun t j z hz h => by
    simp [ψ, hρ j z hz ((le_max_left _ _).trans h)]
  have hpiece : ∀ t ∈ Icc (0 : ℝ) 1, EndProblem.IsPiece
      ⟨Z.frame, Z.potential, Z.unknowns, ψ t, Z.equations, q t⟩ N (2 * |A|) (2 * M) δ :=
    fun t ht => h₁ δ Z f (g t) (fun j => Real.exp (t * Real.log (c j))) hp (fun _ => Real.exp_pos _)
      hf fun i z => by
        have h₂ : g t i z - f i z = t • (f' i z - f i z) := by simp [g]
        rw [h₂, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hff' i z)
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, EndProblem.IsComparable
      ⟨Z.frame, Z.potential, Z.unknowns, ψ t, Z.equations, q t⟩ top r := fun t ht =>
    have h₂ : EndProblem.IsOver ⟨Z.frame, Z.potential, Z.unknowns, ψ t, Z.equations, q t⟩ top :=
      ⟨hZ.isOver.1, hZ.isOver.2, hZ.isOver.3, hZ.isOver.4⟩
    ⟨h₂, (h₀ δ hδ _ h₂ (fun j => R.coe_target ▸ R.target.smul_mem _
      (show Z.image j ∈ (R.target : Set (ℂ → Vec)) from R.coe_target ▸ hi j)) ⟨_, hψ t⟩ fun i => by
        obtain ⟨n, z, l, h₃, h₄⟩ := hq i
        exact mem_discForms_iff.2 ⟨n, _, _, fun k => (h₃ k).2.2 t, h₄ t⟩).2
          ⟨_, _, _, hpiece t ht⟩, hZ.exists_gauge, _, hψ t⟩
  have hsign := EndProblem.HasSign.of_family R h.isFramed (F := fun _ => Z.frame)
    (B := fun _ => Z.potential) (ψ := ψ) (q := q) (σ := σ)
    (hZ.isOver.contDiff_frame.comp contDiff_snd)
    (hZ.isOver.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2)
    (fun j => ContinuousOn.smul (by fun_prop) ((puncturedHalf_elim0 ▸ (hi j).2.1).continuousOn.comp
      continuousOn_snd fun _ h => h.2)) hψ hq
    (fun t => ⟨fun s h => hρ'.1 s ((le_max_right _ _).trans h),
      fun z hz h => hρ'.2 z hz ((le_max_right _ _).trans h)⟩)
    (fun _ => hZ.isOver.totallyReal) (fun t ht => (hcomp t ht).isFramed) (by rwa [hψ0, hq0])
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp1 := hpiece 1 h1
  have hc1 := hcomp 1 h1
  rw [hψ1, hq1] at hp1 hc1 hsign
  exact ⟨hp1, hc1, hsign⟩

end EndOperator.IsCap

end KnotContact

end
