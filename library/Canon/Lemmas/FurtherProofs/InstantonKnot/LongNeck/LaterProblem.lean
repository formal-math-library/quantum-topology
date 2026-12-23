/-
Glued problems on necks whose ends begin later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck

/-!
# Later ends and glued problems

A family of equations on a manifold with a long neck is made of families on the halves.  It is also
made of them if the ends which are joined begin later, so that the neck is shorter.  The
perturbations on the manifold and on its halves may be multiplied with the same functions.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.later`: the shorter neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.smul`: multiples of the perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s₀ s : L → ℝ} {s₀' s' : R → ℝ} {r a : ℝ} {X : LongNeck T' s₀ T'' s₀' T (r + a)}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

omit [FiniteDimensional ℝ E₂] in
/-- The problem on the left half, if the neck begins later there. -/
private theorem IsHalfProblem.later {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ' Φ'}
    {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} (h : X.IsHalfProblem P P' π ϖ) {X' : LongNeck T' s T'' s' T r}
    (ha : 0 ≤ a) (hs : IsLaterTime a s₀ s) (hX : ∀ x, X'.left x = X.left x)
    (hI : F'.toMetricBundle.IsIdentification F.toMetricBundle X'.left) :
    X'.IsHalfProblem P P' π ϖ := by
  have hr : 0 < r := X'.pos
  have h1 {x : L} {b : ℝ} (hb : 0 < b) (hx : s x < b) : s₀ x < b + a := by
    rcases le_or_gt a (s₀ x) with h2 | h2
    · linarith [hs.eq_sub x h2]
    · linarith
  have h2 {x : L} {b : ℝ} (hb : 0 < b) (hx : s₀ x < b + a) : s x < b := by
    rcases le_or_gt a (s₀ x) with h2 | h2
    · linarith [hs.eq_sub x h2]
    · exact (hs.nonpos x h2.le).trans_lt hb
  refine ⟨hI, fun l x hx => ?_, fun l A A' x hA hA' hx hAA' => ?_, fun l A A' hA hA' hAA' =>
    h.condition_eq l hA hA' fun y hy => (congrArg A (hX y)).symm.trans (hAA' y (h2 hr hy))⟩
  · rw [hX]
    exact h.metric_eq l (by linarith [h1 (by linarith) hx])
  · rw [hX]
    refine h.term_eq l hA hA' (by linarith [h1 (by linarith) hx]) fun y hy =>
      (congrArg A (hX y)).symm.trans (hAA' y ?_)
    rcases le_or_gt (s₀ x) a with h3 | h3
    · rw [max_eq_left (hs.nonpos x h3), max_eq_left (hs.nonpos y ?_)]
      exact (le_max_right 0 _).trans (hy.trans_le (max_le ha h3))
    · have h4 : s₀ y = s₀ x := by
        rw [max_eq_right (ha.trans h3.le)] at hy
        rcases max_eq_iff.1 hy with h5 | h5
        · exact absurd h5.1 (ha.trans_lt h3).ne
        · exact h5.1
      rw [hs.eq_sub x h3.le, hs.eq_sub y (h3.le.trans h4.ge), h4]

/-- **Glued problems** on a neck which begins later. -/
theorem IsGluedProblem.later {P : Problem F.theory (Λ' × Λ'') (Φ' × Φ'')}
    {P' : Problem F'.theory Λ' Φ'} {P'' : Problem F''.theory Λ'' Φ''} (h : X.IsGluedProblem P P' P'')
    (hr : 0 < r) (ha : 0 ≤ a) (hs : IsLaterTime a s₀ s) (hs' : IsLaterTime a s₀' s')
    (ht : T'.IsNeckTime s) (ht' : T''.IsNeckTime s') :
    (X.later hr ha hs hs' ht ht').IsGluedProblem P P' P'' :=
  ⟨h.left.later ha hs (fun _ => rfl) (h.left.isIdentification.restrOpen
      (isOpen_lt ht.contMDiff.continuous continuous_const)),
    h.right.later (X := X.swap) (X' := (X.later hr ha hs hs' ht ht').swap) ha hs' (fun _ => rfl)
      (h.right.isIdentification.restrOpen (isOpen_lt ht'.contMDiff.continuous continuous_const))⟩

omit [FiniteDimensional ℝ E₂] in
/-- Multiples of the perturbations on the left half. -/
private theorem IsHalfProblem.smul {X : LongNeck T' s T'' s' T r} {P : Problem F.theory Λ Φ}
    {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} (h : X.IsHalfProblem P P' π ϖ)
    {Λ₁ Λ₁' Φ₁ Φ₁' : Type*} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₁']
    [NormedSpace ℝ Λ₁'] [NormedAddCommGroup Φ₁] [NormedSpace ℝ Φ₁] [NormedAddCommGroup Φ₁']
    [NormedSpace ℝ Φ₁'] [Subsingleton Φ₁'] {Q : Problem F.theory Λ₁ Φ₁}
    {Q' : Problem F'.theory Λ₁' Φ₁'} (π₁ : Λ₁ →L[ℝ] Λ₁') (ϖ₁ : Φ₁ →L[ℝ] Φ₁') {l₀ : Λ}
    {f : Λ₁ → M → ℝ} {f' : Λ₁' → L → ℝ}
    (hQ : ∀ l A, F.IsConnection A → ∀ y, Q.term l A y = f l y • P.term l₀ A y)
    (hQ' : ∀ l A, F'.IsConnection A → ∀ x, Q'.term l A x = f' l x • P'.term (π l₀) A x)
    (hf : ∀ l x, s x < 2 * r → (Q.metric l).toFun (X.left x) = (Q'.metric (π₁ l)).toFun x ∧
      f l (X.left x) = f' (π₁ l) x) : X.IsHalfProblem Q Q' π₁ ϖ₁ where
  isIdentification := h.isIdentification
  metric_eq l x hx := (hf l x hx).1
  term_eq l A A' x hA hA' hx hAA' := by
    rw [hQ l A hA, hQ' _ A' hA', (hf l x hx).2, h.term_eq l₀ hA hA' hx hAA']
  condition_eq _ _ _ _ _ _ := Subsingleton.elim _ _

/-- **Multiples of the perturbations** of a glued problem. -/
theorem IsGluedProblem.smul {X : LongNeck T' s T'' s' T r}
    {P : Problem F.theory (Λ' × Λ'') (Φ' × Φ'')} {P' : Problem F'.theory Λ' Φ'}
    {P'' : Problem F''.theory Λ'' Φ''} (h : X.IsGluedProblem P P' P'') {Λ₁ Λ₂ Φ₁ Φ₂ : Type*}
    [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
    [NormedAddCommGroup Φ₁] [NormedSpace ℝ Φ₁] [NormedAddCommGroup Φ₂] [NormedSpace ℝ Φ₂]
    [Subsingleton Φ₁] [Subsingleton Φ₂] {Q : Problem F.theory (Λ₁ × Λ₂) (Φ₁ × Φ₂)}
    {Q' : Problem F'.theory Λ₁ Φ₁} {Q'' : Problem F''.theory Λ₂ Φ₂} {l₀ : Λ' × Λ''}
    {f : Λ₁ × Λ₂ → M → ℝ} {f' : Λ₁ → L → ℝ} {f'' : Λ₂ → R → ℝ}
    (hQ : ∀ l A, F.IsConnection A → ∀ y, Q.term l A y = f l y • P.term l₀ A y)
    (hQ' : ∀ l A, F'.IsConnection A → ∀ x, Q'.term l A x = f' l x • P'.term l₀.1 A x)
    (hQ'' : ∀ l A, F''.IsConnection A → ∀ x, Q''.term l A x = f'' l x • P''.term l₀.2 A x)
    (hf' : ∀ l x, s x < 2 * r → (Q.metric l).toFun (X.left x) = (Q'.metric l.1).toFun x ∧
      f l (X.left x) = f' l.1 x)
    (hf'' : ∀ l x, s' x < 2 * r → (Q.metric l).toFun (X.right x) = (Q''.metric l.2).toFun x ∧
      f l (X.right x) = f'' l.2 x) : X.IsGluedProblem Q Q' Q'' :=
  ⟨h.left.smul _ _ hQ hQ' hf', h.right.smul _ _ hQ hQ'' hf''⟩

end FurtherProofs.InstantonKnot.LongNeck
