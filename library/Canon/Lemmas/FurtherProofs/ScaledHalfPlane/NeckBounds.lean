/-
Bordered operators that are near others away from necks and in them.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Necks

/-!
# Patched operators

An operator on a half plane without punctures that is near an admissible one away from some points,
and near admissible ones about these points, has their bounds up to a factor.  If they are
invertible and the necks between them are long, it is invertible, too.

## Main definitions

* `ScaledHalfPlane.BorderedOperator.HasBorderIn P O`: the place of the border.
* `ScaledHalfPlane.BorderedOperator.IsPatched P₀ P R x ρ L κ η`: operators near several others.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsNear.eLpNorm_scale_smul_le`,
  `ScaledHalfPlane.BorderedOperator.IsNear.eLpNorm_add_le`: right-hand sides.
* `ScaledHalfPlane.BorderedOperator.IsPatched.isAdmissible`: the bounds.
* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_isPatched`: the inverse.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)

namespace ScaledHalfPlane.BorderedOperator

variable {d N N' : ℕ} {ι U₀ Q₀ : Type*} {U Q : ι → Type*} {P₀ : BorderedOperator d U₀ Q₀}
  {P : ∀ i, BorderedOperator d (U i) (Q i)} {R : BorderedOperator d (U₀ ⊕ Σ i, U i) (Q₀ ⊕ Σ i, Q i)}
  {x ρ : ι → ℝ} {L κ η C C' : ℝ}

/-- Right-hand sides that live where the operators are near. -/
theorem IsNear.eLpNorm_scale_smul_le {U' Q' : Type*} {R : BorderedOperator d U' Q'} {O : Set ℂ}
    (hn : P₀.IsNear R O κ η) (h : P₀.IsAdmissible N C) (hR : IsMarking R.marks)
    (hw : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ) {g : ℂ → Fin d → ℂ}
    (hg : ContinuousOn g (upperHalf \ P₀.marks)) (hO : ∀ z ∈ upperHalf, z ∉ O → g z = 0) :
    eLpNorm (fun z => scale R.marks z • g z) 4 (area R.marks R.weight) ≤ ENNReal.ofReal (κ ^ 3) *
      eLpNorm (fun z => scale P₀.marks z • g z) 4 (area P₀.marks P₀.weight) := by
  have hs (X : Finset ℂ) (z : ℂ) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hg' := aestronglyMeasurable_of_continuousOn hg
  refine hn.eLpNorm_le h hR hw hκ
    ((aestronglyMeasurable_of_continuousOn (continuousOn_scale h.isMarking)).smul hg')
    ((aestronglyMeasurable_of_continuousOn (continuousOn_scale hR)).smul hg') fun z hz => ?_
  by_cases hzO : z ∈ O
  · refine .inr ⟨hzO, ?_⟩
    rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg (hs _ _),
      Real.norm_of_nonneg (hs _ _)]
    exact mul_le_mul_of_nonneg_right (hn.1 z ⟨⟨hzO, hz.1⟩, hz.2⟩).2.1 (norm_nonneg _)
  · exact .inl (by rw [hO z hz.1 hzO, smul_zero])

/-- Right-hand sides near those of an operator, where it is near another one. -/
theorem IsNear.eLpNorm_add_le {U' Q' : Type*} {R : BorderedOperator d U' Q'} {O : Set ℂ}
    (hn : P₀.IsNear R O κ η) (h : P₀.IsAdmissible N C) (hR : IsMarking R.marks)
    (hw : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ) {j : U₀}
    (hO : ∀ z ∈ upperHalf, z ∉ O → P₀.vector j z = 0) {g : ℂ → Fin d → ℂ}
    (hg : ContinuousOn g (upperHalf \ R.marks)) :
    eLpNorm (fun z => scale R.marks z • g z) 4 (area R.marks R.weight) ≤
      ENNReal.ofReal (κ ^ 3 * C) +
        eLpNorm (fun z => scale R.marks z • (g z - P₀.vector j z)) 4 (area R.marks R.weight) := by
  have hP := aestronglyMeasurable_of_continuousOn (h.continuousOn_vector j)
  have hRs := aestronglyMeasurable_of_continuousOn (continuousOn_scale hR)
  have hac := area_absolutelyContinuous R.marks R.weight
  have h₁ := hn.eLpNorm_scale_smul_le h hR hw hκ (h.continuousOn_vector j) hO
  have h₂ : (fun z => scale R.marks z • g z) = (fun z => scale R.marks z • P₀.vector j z) +
      fun z => scale R.marks z • (g z - P₀.vector j z) := by
    ext1 z
    rw [Pi.add_apply, ← smul_add, add_sub_cancel]
  rw [h₂, ENNReal.ofReal_mul (by positivity)]
  exact (MeasureTheory.eLpNorm_add_le ((hRs.smul hP).mono_ac hac) ((hRs.smul
    ((aestronglyMeasurable_of_continuousOn hg).sub hP)).mono_ac hac) (by simp)).trans
      (add_le_add_left (h₁.trans (mul_le_mul_right (h.eLpNorm_vector_le j) _)) _)

/-- The added right-hand sides and equations live in the set `O`. -/
def HasBorderIn {U Q : Type*} (P : BorderedOperator d U Q) (O : Set ℂ) : Prop :=
  (∀ j, ∀ z ∈ upperHalf, z ∉ O → P.vector j z = 0) ∧ ∀ i, ((P.form i).support : Set ℂ) ⊆ O

theorem HasBorderIn.mono {U Q : Type*} {P : BorderedOperator d U Q} {O O' : Set ℂ}
    (h : P.HasBorderIn O) (hO : O ⊆ O') : P.HasBorderIn O' :=
  ⟨fun j z hz hz' => h.1 j z hz fun h' => hz' (hO h'), fun i => (h.2 i).trans hO⟩

/-- The operator `R` has the added unknowns and equations of `P₀` and of all `P i`; it is near `P₀`
away from the marked points `x i` and near `P i` about `x i`, and these parts overlap in the half
annuli between the radii `exp (-L) * ρ i` and `exp L * ρ i`, where nothing is added. -/
structure IsPatched (P₀ : BorderedOperator d U₀ Q₀) (P : ∀ i, BorderedOperator d (U i) (Q i))
    (R : BorderedOperator d (U₀ ⊕ Σ i, U i) (Q₀ ⊕ Σ i, Q i)) (x ρ : ι → ℝ) (L κ η : ℝ) :
    Prop where
  mem : ∀ i, (x i : ℂ) ∈ P₀.marks
  pos : ∀ i, 0 < ρ i
  le_abs_sub : ∀ i j, i ≠ j → Real.exp L * (ρ i + ρ j) ≤ |x i - x j|
  isNear : P₀.IsNear R {z | ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖} κ η
  isNear_piece : ∀ i, (P i).IsNear R {z | ‖z - x i‖ < Real.exp L * ρ i} κ η
  hasBorderIn : P₀.HasBorderIn {z | ∀ i, Real.exp L * ρ i ≤ ‖z - x i‖}
  hasBorderIn_piece : ∀ i, (P i).HasBorderIn {z | ‖z - x i‖ ≤ Real.exp (-L) * ρ i}
  eLpNorm_le : ∀ j, eLpNorm (fun z => scale R.marks z •
    (R.vector j z - j.elim (P₀.vector · z) fun k => (P k.1).vector k.2 z)) 4
      (area R.marks R.weight) ≤ ENNReal.ofReal η
  form_eq : R.form = Sum.elim P₀.form fun k => (P k.1).form k.2

namespace IsPatched

theorem mono {L' η' : ℝ} (h : IsPatched P₀ P R x ρ L κ η) (hL : L' ≤ L) (hη : η ≤ η') :
    IsPatched P₀ P R x ρ L' κ η' := by
  have hρ := h.pos
  have h₁ (i : ι) : Real.exp L' * ρ i ≤ Real.exp L * ρ i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hL) (hρ i).le
  have h₂ (i : ι) : Real.exp (-L) * ρ i ≤ Real.exp (-L') * ρ i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hL)) (hρ i).le
  exact ⟨h.mem, hρ, fun i j hij => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hL)
      (add_pos (hρ i) (hρ j)).le).trans (h.le_abs_sub i j hij),
    h.isNear.mono (fun z hz i => (h₂ i).trans_lt (hz i)) hη,
    fun i => (h.isNear_piece i).mono (fun z hz => lt_of_lt_of_le hz (h₁ i)) hη,
    h.hasBorderIn.mono fun z hz i => (h₁ i).trans (hz i),
    fun i => (h.hasBorderIn_piece i).mono fun z hz => le_trans hz (h₂ i),
    fun j => (h.eLpNorm_le j).trans (ENNReal.ofReal_le_ofReal hη), h.form_eq⟩

/-- On a half plane without punctures the operator is admissible if its parts are. -/
theorem isAdmissible [Finite ι] (hp : IsPatched P₀ P R x ρ L κ η) (hL : 0 < L) (hκ : 1 ≤ κ)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1) (h₀ : P₀.IsAdmissible N C) (h : ∀ i, (P i).IsAdmissible N C)
    (hR : IsMarking R.marks) (hR' : ∀ z ∈ R.marks, z ∉ upperHalf) (hN : R.marks.card ≤ N')
    (hw : IsWeight R.marks C' R.weight) (ht : ContinuousOn R.term upperHalf)
    (hv : ∀ j, ContinuousOn (R.vector j) upperHalf) :
    R.IsAdmissible N' (max C' (κ ^ 3 * (C + 1))) := by
  obtain ⟨-, hρ, -, hn₀, hn, hv₀, hv₁, hvη, hf⟩ := hp
  have hC := h₀.nonneg
  have hs : upperHalf \ (R.marks : Set ℂ) = upperHalf :=
    sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => hR' z hz' hz)
  have hE (i : ι) : Real.exp (-L) * ρ i < Real.exp L * ρ i :=
    mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (hρ i)
  have hO {z : ℂ} (hz : z ∈ upperHalf) (h' : ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖) :
      z ∈ ({z : ℂ | ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖} ∩ upperHalf) \
        (P₀.marks ∪ R.marks : Finset ℂ) :=
    ⟨⟨h', hz⟩, fun hz' => hR' z ((Finset.mem_union.1 hz').elim ((isNear_iff.1 hn₀).1.mem_marks hR
      (isOpen_neckSet (x := x) (ρ := ρ) none) ⟨h', hz⟩) id) hz⟩
  have hI {i : ι} {z : ℂ} (hz : z ∈ upperHalf) (h' : ‖z - x i‖ < Real.exp L * ρ i) :
      z ∈ ({z : ℂ | ‖z - x i‖ < Real.exp L * ρ i} ∩ upperHalf) \
        ((P i).marks ∪ R.marks : Finset ℂ) :=
    ⟨⟨h', hz⟩, fun hz' => hR' z ((Finset.mem_union.1 hz').elim ((isNear_iff.1 (hn i)).1.mem_marks
      hR (isOpen_neckSet (x := x) (ρ := ρ) (some i)) ⟨h', hz⟩) id) hz⟩
  have hκ₁ : κ ≤ κ ^ 3 := le_self_pow₀ hκ (by simp)
  have hκ₂ : κ * (C + η) ≤ max C' (κ ^ 3 * (C + 1)) :=
    (mul_le_mul hκ₁ (by linarith) (by positivity) (by positivity)).trans (le_max_right _ _)
  have hκ₃ : ENNReal.ofReal (κ ^ 3 * C) + ENNReal.ofReal η ≤
      ENNReal.ofReal (max C' (κ ^ 3 * (C + 1))) := by
    rw [← ENNReal.ofReal_add (by positivity) hη₀]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _))
    linarith [one_le_pow₀ hκ (n := 3)]
  have hκ₄ : κ * C ≤ max C' (κ ^ 3 * (C + 1)) := (by nlinarith : κ * C ≤ κ * (C + η)).trans hκ₂
  refine ⟨hR, hN, hw.mono (le_max_left _ _), hs.symm ▸ ht, fun z hz => ?_, fun j => hs.symm ▸ hv j,
    fun j => ?_, fun i z hz => ?_, fun i => ?_⟩
  · by_cases h' : ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖
    · exact (hn₀.norm_term_le h₀ (hO hz.1 h') (by positivity)).trans hκ₂
    · push Not at h'
      obtain ⟨i, hi⟩ := h'
      exact ((hn i).norm_term_le (h i) (hI hz.1 (hi.trans_lt (hE i))) (by positivity)).trans hκ₂
  · refine le_trans ?_ ((add_le_add_right (hvη j) _).trans hκ₃)
    rcases j with j | ⟨i, j⟩
    · exact hn₀.eLpNorm_add_le h₀ hR hw hκ (fun z hz hzO => hv₀.1 j z hz fun h' =>
        hzO fun i => (hE i).trans_le (h' i)) (hs.symm ▸ hv _)
    · exact (hn i).eLpNorm_add_le (h i) hR hw hκ (fun z hz hzO => (hv₁ i).1 j z hz fun h' =>
        hzO (lt_of_le_of_lt h' (hE i))) (hs.symm ▸ hv _)
  · rw [hf] at hz
    rcases i with i | ⟨i, j⟩
    · exact hs.symm ▸ (h₀.form_mem i z hz).1
    · exact hs.symm ▸ ((h i).form_mem j z hz).1
  · rw [hf]
    rcases i with i | ⟨i, j⟩
    · exact (hn₀.sum_form_le h₀ hw (by positivity) fun z hz => ⟨fun i =>
        (hE i).trans_le (hv₀.2 _ hz i), fun h' => hR' z h' (h₀.form_mem _ z hz).1⟩).trans hκ₄
    · exact ((hn i).sum_form_le (h i) hw (by positivity) fun z hz => ⟨lt_of_le_of_lt
        ((hv₁ i).2 _ hz) (hE i), fun h' => hR' z h' ((h i).form_mem _ z hz).1⟩).trans hκ₄

end IsPatched

/-- **Patched operators are invertible** if their parts are and the necks are long.  The bounds do
not depend on the radii of the necks. -/
theorem exists_isInvertible_of_isPatched (ι U₀ Q₀ : Type*) [Fintype ι] [Fintype U₀] [Fintype Q₀]
    (d N n : ℕ) (C M : ℝ) (hκ : 1 ≤ κ) : ∃ L > 0, ∃ η > 0, ∃ C' M' : ℝ, ∀ {u q : ι → ℕ}
      {P₀ : BorderedOperator d U₀ Q₀} {P : ∀ i, BorderedOperator d (Fin (u i)) (Fin (q i))}
      {R : BorderedOperator d (U₀ ⊕ Σ i, Fin (u i)) (Q₀ ⊕ Σ i, Fin (q i))} {x ρ : ι → ℝ},
      (∀ i, u i ≤ n ∧ q i ≤ n) → IsPatched P₀ P R x ρ L κ η → P₀.IsAdmissible N C →
      P₀.IsInvertible M → (∀ i, (P i).IsAdmissible N C ∧ (P i).IsInvertible M) →
      IsMarking R.marks → (∀ z ∈ R.marks, z ∉ upperHalf) → R.marks.card ≤ N →
      IsWeight R.marks 1 R.weight → ContinuousOn R.term upperHalf →
      (∀ j, ContinuousOn (R.vector j) upperHalf) → R.IsAdmissible N C' ∧ R.IsInvertible M' := by
  set C' := max 1 (κ ^ 3 * (C + 1))
  choose Λ η M' hη h using fun t : (ι → Fin (n + 1)) × (ι → Fin (n + 1)) =>
    exists_isInvertible_of_necks (ι := ι) (U₀ := U₀) (Q₀ := Q₀) (U := fun i => Fin (t.1 i))
      (Q := fun i => Fin (t.2 i)) d N (max C C') κ M
  obtain ⟨L, hL⟩ := (finite_range Λ).bddAbove
  obtain ⟨M₁, hM₁⟩ := (finite_range M').bddAbove
  obtain ⟨t₀, ht₀⟩ := Finite.exists_min η
  refine ⟨max L 1, lt_max_of_lt_right one_pos, min (η t₀) 1, lt_min (hη t₀) one_pos, C', M₁,
    fun {u q P₀ P R x ρ} hn hp h₀ hM₀ hP hR hR' hN hw ht hv => ?_⟩
  have hadm : R.IsAdmissible N C' := hp.isAdmissible (lt_max_of_lt_right one_pos) hκ
    (le_min (hη t₀).le zero_le_one) (min_le_right _ _) h₀ (fun i => (hP i).1) hR hR' hN hw ht hv
  let t : (ι → Fin (n + 1)) × (ι → Fin (n + 1)) :=
    (fun i => ⟨u i, Nat.lt_succ_of_le (hn i).1⟩, fun i => ⟨q i, Nat.lt_succ_of_le (hn i).2⟩)
  obtain ⟨hx, hρ, hs, hn₀, hn₁, hv₀, hv₁, hvη, hf⟩ :=
    hp.mono ((hL ⟨t, rfl⟩).trans (le_max_left _ _)) ((min_le_left _ _).trans (ht₀ t))
  refine ⟨hadm, (h t P₀ P R x ρ (h₀.mono le_rfl (le_max_left _ _))
    (fun i => (hP i).1.mono le_rfl (le_max_left _ _)) (hadm.mono le_rfl (le_max_right _ _)) hM₀
    (fun i => (hP i).2) (fun i => ⟨hx i, hρ i⟩) hs hn₀ hn₁ (fun i j z hz hz' => hv₀.1 j z hz
      fun h' => (h' i).not_gt hz') (fun i j z hz hz' => (hv₁ i).1 j z hz (not_le.2 hz'))
    (fun i j z hz => hv₀.2 j hz i) (fun i j z hz => (hv₁ i).2 j hz) hvη hf).mono (hM₁ ⟨t, rfl⟩)⟩

end ScaledHalfPlane.BorderedOperator
