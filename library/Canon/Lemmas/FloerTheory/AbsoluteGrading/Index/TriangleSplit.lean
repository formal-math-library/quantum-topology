/-
The terms of the index of a triangle for families with one more circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleValue
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns

/-!
# One more circle on each family

The terms that make the index of a triangle are additive when a circle is appended to each family:
the increments of the field and the values at the pushes always, the turns at vertices that are
off the further circles and off the others, the pair increments where the further circles are
apart from the pushes of the others and conversely.

## Main results

* `FloerTheory.AbsoluteGrading.edgeTurning_snoc`, `FloerTheory.AbsoluteGrading.pushValues_snoc`,
  `FloerTheory.AbsoluteGrading.cornerTurns_snoc`, `FloerTheory.AbsoluteGrading.edgeBoxes_snoc`.
-/

open Set Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {I : IndexData S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The increments of the field are additive. -/
theorem edgeTurning_snoc (I : IndexData S) (g : Fin d → Circle → S) (e : Circle → S)
    (s t : Fin d → ℝ) (s₀ t₀ : ℝ) :
    edgeTurning I (Fin.snoc g e) (Fin.snoc s s₀) (Fin.snoc t t₀) =
      edgeTurning I g s t + edgeTurning I (fun _ : Fin 1 => e) (fun _ => s₀) (fun _ => t₀) := by
  simp [edgeTurning, Fin.sum_univ_castSucc]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The values at the pushes are additive. -/
theorem pushValues_snoc (I : IndexData S) (a : Fin d → Circle → S) (e : Circle → S) (f : S → ℤ)
    (O : TriangleAngles d) (H : TriangleAngles 1) :
    pushValues I (Fin.snoc a e) f (O.snoc H) =
      pushValues I a f O + pushValues I (fun _ : Fin 1 => e) f H := by
  simp only [pushValues, TriangleAngles.snoc, Fin.sum_univ_one]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Off the further circles the turns at a point are those of the others. -/
theorem turnTerm_snoc_old (V : S → ℂ) (g g' : Fin d → Circle → S) {e e' : Circle → S} {p : S}
    (he : p ∉ range e) (he' : p ∉ range e') :
    Index.turnTerm (Fin.snoc g e) (Fin.snoc g' e') V p = Index.turnTerm g g' V p := by
  classical
  simp only [Index.turnTerm]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨i, s, j, t, h⟩
    induction i using Fin.lastCases with
    | last => exact absurd ⟨s, by simpa using h.1⟩ he
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd ⟨t, by simpa using h.2.1⟩ he'
      | cast j => exact ⟨i, s, j, t, by simpa using h⟩
  · rintro ⟨i, s, j, t, h⟩
    exact ⟨i.castSucc, s, j.castSucc, t, by simpa using h⟩

/-- Off the other circles the turns at a point are those of the further ones. -/
theorem turnTerm_snoc_new (V : S → ℂ) {g g' : Fin d → Circle → S} (e e' : Circle → S) {p : S}
    (hg : p ∉ circleSet g) (hg' : p ∉ circleSet g') :
    Index.turnTerm (Fin.snoc g e) (Fin.snoc g' e') V p =
      Index.turnTerm (fun _ : Fin 1 => e) (fun _ : Fin 1 => e') V p := by
  classical
  simp only [Index.turnTerm]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨i, s, j, t, h⟩
    induction i using Fin.lastCases with
    | cast i => exact (hg (mem_iUnion.2 ⟨i, s, by simpa using h.1⟩)).elim
    | last =>
      induction j using Fin.lastCases with
      | cast j => exact (hg' (mem_iUnion.2 ⟨j, t, by simpa using h.2.1⟩)).elim
      | last => exact ⟨0, s, 0, t, by simpa using h⟩
  · rintro ⟨-, s, -, t, h⟩
    exact ⟨Fin.last d, s, Fin.last d, t, by simpa using h⟩

/-- The turns at the vertices are additive. -/
theorem cornerTurns_snoc (I : IndexData S) {a b c : Fin d → Circle → S} {e₀ e₁ e₂ : Circle → S}
    (O : TriangleAngles d) (H : TriangleAngles 1)
    (hold : ∀ k t, (a k t ∉ range e₀ ∪ range e₁ ∪ range e₂) ∧
      b k t ∉ range e₀ ∪ range e₁ ∪ range e₂)
    (hnew : ∀ t, (e₀ t ∉ circleSet a ∪ circleSet b ∪ circleSet c) ∧
      e₁ t ∉ circleSet a ∪ circleSet b ∪ circleSet c) :
    cornerTurns I (Fin.snoc a e₀) (Fin.snoc b e₁) (Fin.snoc c e₂) (O.snoc H) =
      cornerTurns I a b c O +
        cornerTurns I (fun _ : Fin 1 => e₀) (fun _ => e₁) (fun _ => e₂) H := by
  simp only [mem_union, not_or] at hold hnew
  simp only [cornerTurns, TriangleAngles.snoc, Fin.sum_univ_one]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [turnTerm_snoc_new _ _ _ (hnew _).1.1.1 (hnew _).1.2,
    turnTerm_snoc_new _ _ _ (hnew _).1.1.1 (hnew _).1.1.2,
    turnTerm_snoc_new _ _ _ (hnew _).2.1.2 (hnew _).2.2]
  simp only [turnTerm_snoc_old _ _ _ (hold _ _).1.1.1 (hold _ _).1.2,
    turnTerm_snoc_old _ _ _ (hold _ _).1.1.1 (hold _ _).1.1.2,
    turnTerm_snoc_old _ _ _ (hold _ _).2.1.2 (hold _ _).2.2]
  ring

variable [RiemannSurface S] [Nonempty S]

/-- The sums of pair increments are additive where the further circles are apart from the pushes of
the others and conversely. -/
theorem pushBox_snoc {φ : S → S} (hφ : Continuous φ) {g g' : Fin d → Circle → S}
    {e e' : Circle → S} (hg : ∀ k, Continuous (g k)) (hg' : ∀ k, Continuous (g' k))
    (he : Continuous e) (he' : Continuous e') (h₁ : ∀ k s t, g k s ≠ φ (e' t))
    (h₂ : ∀ k s t, e s ≠ φ (g' k t)) (x x' y y' : Fin d → ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    pushBox φ (Fin.snoc g e) (Fin.snoc g' e') (Fin.snoc x x₀) (Fin.snoc x' x₁) (Fin.snoc y y₀)
        (Fin.snoc y' y₁) =
      pushBox φ g g' x x' y y' + pushBox φ (fun _ : Fin 1 => e) (fun _ : Fin 1 => e')
        (fun _ => x₀) (fun _ => x₁) (fun _ => y₀) (fun _ => y₁) := by
  have hce : Continuous fun t : ℝ => Circle.exp t := Circle.exp.continuous
  simp only [pushBox, Fin.sum_univ_one]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero (s := Finset.univ) (f := fun k =>
      pairIncrement (g k ∘ Circle.exp) ((φ ∘ e') ∘ Circle.exp) (x k) (x' k) y₀ y₁)
      fun k _ => pairIncrement_eq_zero ((hg k).comp hce) ((hφ.comp he').comp hce)
        fun p _ => h₁ k _ _,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun l =>
      pairIncrement (e ∘ Circle.exp) ((φ ∘ g' l) ∘ Circle.exp) x₀ x₁ (y l) (y' l))
      fun l _ => pairIncrement_eq_zero (he.comp hce) ((hφ.comp (hg' l)).comp hce)
        fun p _ => h₂ l _ _]
  simp

/-- The pair increments of the edges are additive. -/
theorem edgeBoxes_snoc (I : IndexData S) (hφ : Continuous (I.push I.time))
    {a b c : Fin d → Circle → S} {e₀ e₁ e₂ : Circle → S} (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) (hc : ∀ k, Continuous (c k)) (h₀ : Continuous e₀)
    (h₁ : Continuous e₁) (h₂ : Continuous e₂)
    (hmix : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, ∀ q ∈ range e₀ ∪ range e₁ ∪ range e₂,
      p ≠ I.push I.time q ∧ q ≠ I.push I.time p)
    (O : TriangleAngles d) (H : TriangleAngles 1) :
    edgeBoxes I (Fin.snoc a e₀) (Fin.snoc b e₁) (Fin.snoc c e₂) (O.snoc H) =
      edgeBoxes I a b c O + edgeBoxes I (fun _ : Fin 1 => e₀) (fun _ => e₁) (fun _ => e₂) H := by
  have h : ∀ {p q : S}, p ∈ circleSet a ∪ circleSet b ∪ circleSet c →
      q ∈ range e₀ ∪ range e₁ ∪ range e₂ → p ≠ I.push I.time q ∧ q ≠ I.push I.time p :=
    fun hp hq => hmix _ hp _ hq
  have hA : ∀ k t, a k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩))
  have hB : ∀ k t, b k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩))
  have hC : ∀ k t, c k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)
  simp only [edgeBoxes, TriangleAngles.snoc]
  rw [pushBox_snoc hφ hc ha h₂ h₀ (fun k s t => (h (hC k s) (Or.inl (Or.inl ⟨t, rfl⟩))).1)
      (fun k s t => (h (hA k t) (Or.inr ⟨s, rfl⟩)).2),
    pushBox_snoc hφ hb ha h₁ h₀ (fun k s t => (h (hB k s) (Or.inl (Or.inl ⟨t, rfl⟩))).1)
      (fun k s t => (h (hA k t) (Or.inl (Or.inr ⟨s, rfl⟩))).2),
    pushBox_snoc hφ hb hc h₁ h₂ (fun k s t => (h (hB k s) (Or.inr ⟨t, rfl⟩)).1)
      (fun k s t => (h (hC k t) (Or.inl (Or.inr ⟨s, rfl⟩))).2)]
  have hfin : ∀ w : Fin 1 → ℝ, (fun _ => w 0) = w := fun w =>
    funext fun i => congrArg w (Subsingleton.elim 0 i)
  simp only [hfin]
  ring

end FloerTheory.AbsoluteGrading

end
