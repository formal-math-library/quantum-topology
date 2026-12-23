/-
Rasmussen's invariant along a movie of plane diagrams.
-/
import Canon.Lemmas.Lee.NumberedMovie
import Canon.Lemmas.Diagram.PlaneCodeBirth
import Canon.Lemmas.Diagram.PlaneCodeChain
import Canon.Lemmas.Diagram.SaddleBridge

/-!
# Rasmussen's invariant along a movie of plane diagrams

A movie of plane diagrams (`Diagram.PlaneMovie`) has numbered components, level by level.  Every
step of such a movie is followed on labelled codes of the plane diagrams
(`Diagram.PlaneDiagram.IsCodeOf`): a chain of Reidemeister moves by a tracked chain, a birth, a
death and a saddle by a step of the same kind between suitable codes
(`KhovanovB.exists_isMovieStep_of_planeStep`).  Hence Rasmussen's invariant decreases at most by
the Euler characteristic along a connected movie between knot diagrams
(`KhovanovB.rasmussenS_add_euler_le_of_planeMovie`); it does not decrease when the Euler
characteristic is zero (`KhovanovB.rasmussenS_le_of_planeMovie`).  At the end of a connected movie
from a knot diagram to a link diagram every canonical class on the oriented state lies at least as
high in the filtration (`KhovanovB.leeCanonical_mem_leeFiltration_of_planeMovie`).
-/

namespace KhovanovB

open Diagram Diagram.PD

/-- Inserting a new value into an injective family gives an injective family. -/
private theorem injective_insertNth {n : ℕ} {α : Type*} (j₀ : Fin (n + 1)) {ℓ : Fin n → α}
    (hℓ : Function.Injective ℓ) {b : α} (hb : b ∉ Set.range ℓ) :
    Function.Injective (Fin.insertNth (α := fun _ => α) j₀ b ℓ) := by
  intro i j hij
  rcases Fin.eq_self_or_eq_succAbove j₀ i with hi | ⟨i', hi⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove j₀ j with hj | ⟨j', hj⟩
  · rw [hi, hj]
  · rw [hi, hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
    exact absurd ⟨j', hij.symm⟩ hb
  · rw [hi, hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
    exact absurd ⟨i', hij⟩ hb
  · rw [hi, hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hij
    rw [hi, hj, hℓ hij]

/-- **One step of a movie of plane diagrams on codes.**  A step of a movie of plane diagrams,
from a given labelled code of its first level and with a given unused label, is followed by a
step of a movie of labelled codes, to some labelled code of its second level, that relates the
labels of related components: the labels of the second level are those of the first, and at most
the given new one. -/
theorem exists_isMovieStep_of_planeStep {L L' : PlaneLevel} (s : PlaneStep L L')
    (ℓ : Fin L.1 → ℕ) (X : LabelledCode ℕ) (b : ℕ) (hℓ : Function.Injective ℓ)
    (hX : L.2.IsCodeOf ℓ X) (hb : b ∉ Set.range ℓ) :
    ∃ (κ : StepKind ℕ) (ℓ' : Fin L'.1 → ℕ) (Y : LabelledCode ℕ), Function.Injective ℓ' ∧
      Set.range ℓ' ⊆ insert b (Set.range ℓ) ∧ L'.2.IsCodeOf ℓ' Y ∧ IsMovieStep κ X Y ∧
      κ.degree = s.euler ∧ ∀ i j, s.Rel i j → κ.Rel (ℓ i) (ℓ' j) := by
  cases s with
  | @chain n D D' h =>
    obtain ⟨Y, hY⟩ := D'.exists_isCodeOf hℓ
    refine ⟨.chain, ℓ, Y, hℓ, Set.subset_insert _ _, hY,
      (IsLabelledStep.chain (hX.trackedChain hℓ h hY)).isMovieStep, rfl, ?_⟩
    rintro i j rfl
    rfl
  | @birth n D₀ D D' D₁ j₀ x r h₀ h h₁ =>
    have hℓ' : Function.Injective (Fin.insertNth (α := fun _ => ℕ) j₀ b ℓ) :=
      injective_insertNth j₀ hℓ hb
    have hins : ∀ i, Fin.insertNth (α := fun _ => ℕ) j₀ b ℓ (j₀.succAbove i) = ℓ i := fun i =>
      Fin.insertNth_apply_succAbove (α := fun _ => ℕ) j₀ b ℓ i
    obtain ⟨X₁, Y₁, hX₁, hY₁, hstep, -⟩ := h.exists_isLabelledStep (ℓ := ℓ) hℓ' hins
    obtain ⟨Y, hY⟩ := D₁.exists_isCodeOf hℓ'
    refine ⟨.birth, Fin.insertNth (α := fun _ => ℕ) j₀ b ℓ, Y, hℓ', ?_, hY,
      ⟨X₁, Y₁, hX.trackedChain hℓ h₀ hX₁, hstep, hY₁.trackedChain hℓ' h₁ hY⟩, rfl, ?_⟩
    · rintro _ ⟨j, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨i, rfl⟩
      · rw [Fin.insertNth_apply_same]
        exact Set.mem_insert _ _
      · rw [hins]
        exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · rintro i j rfl
      exact (hins i).symm
  | @death n D D₁ D₀ D' j₀ x r h₀ h h₁ =>
    have hℓ' : Function.Injective (fun i => ℓ (j₀.succAbove i)) :=
      hℓ.comp Fin.succAbove_right_injective
    obtain ⟨X₁, Y₁, hX₁, hY₁, -, hstep⟩ :=
      h.exists_isLabelledStep (ℓ := fun i => ℓ (j₀.succAbove i)) hℓ fun i => rfl
    obtain ⟨Y, hY⟩ := D₁.exists_isCodeOf hℓ'
    refine ⟨.death, fun i => ℓ (j₀.succAbove i), Y, hℓ', ?_, hY,
      ⟨Y₁, X₁, hX.trackedChain hℓ h₀ hY₁, hstep, hX₁.trackedChain hℓ' h₁ hY⟩, rfl, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    · rintro i j rfl
      rfl
  | @saddle n n' D₀ D D' D₁ x r h₀ h h₁ =>
    obtain ⟨κ, ℓ', X₁, Y₁, hκ, hℓ', hsub, hX₁, hY₁, hstep, hrel⟩ :=
      PlaneDiagram.IsSaddleIn.exists_isLabelledStep h hℓ hb
    obtain ⟨Y, hY⟩ := D₁.exists_isCodeOf hℓ'
    refine ⟨κ, ℓ', Y, hℓ', hsub, hY,
      ⟨X₁, Y₁, hX.trackedChain hℓ h₀ hX₁, hstep, hY₁.trackedChain hℓ' h₁ hY⟩, ?_, hrel⟩
    cases κ <;> first | rfl | exact absurd hκ (by decide)

/-- **Rasmussen's invariant along a movie of plane diagrams.**  Along a connected movie of plane
diagrams, from a knot diagram to a knot diagram, Rasmussen's invariant of some labelled code of
the last level is at least that of any labelled code of the first level plus the Euler
characteristic of the movie. -/
theorem rasmussenS_add_euler_le_of_planeMovie (M : PlaneMovie) (hM : M.IsConnected)
    {D₀ D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) {ℓ₀ : Fin 1 → ℕ} {X₀ : LabelledCode ℕ}
    (hX₀ : D₀.IsCodeOf ℓ₀ X₀) :
    ∃ (ℓ : Fin 1 → ℕ) (X : LabelledCode ℕ), D₁.IsCodeOf ℓ X ∧
      rasmussenS X₀.code X₀.orient + M.euler ≤ rasmussenS X.code X.orient := by
  have aux : ∀ L₀ L₁ : PlaneLevel, M.level 0 = L₀ → M.level (Fin.last M.length) = L₁ →
      L₀.1 = 1 → L₁.1 = 1 → ∀ (ℓ₀ : Fin L₀.1 → ℕ) (X₀ : LabelledCode ℕ),
      Function.Injective ℓ₀ → L₀.2.IsCodeOf ℓ₀ X₀ →
      ∃ (ℓ : Fin L₁.1 → ℕ) (X : LabelledCode ℕ), L₁.2.IsCodeOf ℓ X ∧
        rasmussenS X₀.code X₀.orient + M.euler ≤ rasmussenS X.code X.orient := by
    rintro L₀ L₁ rfl rfl h0' hN' ℓ₀ X₀ hℓ₀ hX₀
    obtain ⟨ℓ, X, -, hX, hle⟩ := rasmussenS_add_le_of_numberedSteps (fun k => (M.level k).1)
      (fun k => (M.step k).Rel) (fun k => (M.step k).euler)
      (fun k ℓ X => (M.level k).2.IsCodeOf ℓ X)
      (fun _ _ _ h => h.isPlanar) (fun _ _ _ h => h.range_label)
      (fun k ℓ X b hℓ hX hb => exists_isMovieStep_of_planeStep (M.step k) ℓ X b hℓ hX hb)
      (fun S hS h i a => (hM.2 S hS i a 0 ⟨0, h0'.symm ▸ one_pos⟩).trans (h _)) h0' hN' hℓ₀ hX₀
    exact ⟨ℓ, X, hX, hle⟩
  exact aux ⟨1, D₀⟩ ⟨1, D₁⟩ h0 hN rfl rfl ℓ₀ X₀ (Function.injective_of_subsingleton ℓ₀) hX₀

/-- **Canonical classes at the end of a movie of plane diagrams.**  Along a connected movie of
plane diagrams from a knot diagram to a diagram `D₁` with components, every canonical class on
the oriented state of any oriented code that presents a diagram related to `D₁` by moves keeping
the numbering lies in the term of the filtration of index `s_min` of the first code plus the Euler
characteristic of the movie. -/
theorem leeCanonical_mem_leeFiltration_of_planeMovie (M : PlaneMovie) (hM : M.IsConnected)
    {D₀ : PlaneDiagram 1} {n : ℕ} (hn : n ≠ 0) {D₁ : PlaneDiagram n} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨n, D₁⟩) {ℓ₀ : Fin 1 → ℕ} {X₀ : LabelledCode ℕ}
    (hX₀ : D₀.IsCodeOf ℓ₀ X₀) {D₂ : PlaneDiagram n}
    (h12 : D₁.NumberedEquivalentWithin Set.univ D₂) {Q : PD} {o : Q.Orientation}
    (hQ : Q.Presents o D₂)
    (x : {x : EnhancedState Q // x.IsAlternating}) (hx : x.1.state = Q.orientedState o) :
    leeCanonical hQ.isPlanar x ∈ leeFiltration Q o (sMin X₀.code X₀.orient + M.euler) := by
  have aux : ∀ L₀ L₁ : PlaneLevel, M.level 0 = L₀ → M.level (Fin.last M.length) = L₁ →
      L₀.1 = 1 → L₁.1 ≠ 0 → ∀ (ℓ₀ : Fin L₀.1 → ℕ) (X₀ : LabelledCode ℕ),
      Function.Injective ℓ₀ → L₀.2.IsCodeOf ℓ₀ X₀ →
      ∃ (ℓ : Fin L₁.1 → ℕ) (X : LabelledCode ℕ), Function.Injective ℓ ∧ L₁.2.IsCodeOf ℓ X ∧
        ∀ (h : X.code.IsPlanar) (x : {x : EnhancedState X.code // x.IsAlternating}),
          x.1.state = X.code.orientedState X.orient →
            leeCanonical h x ∈ leeFiltration X.code X.orient
              (sMin X₀.code X₀.orient + M.euler) := by
    rintro L₀ L₁ rfl rfl h0' hN' ℓ₀ X₀ hℓ₀ hX₀
    exact exists_leeCanonical_mem_of_numberedSteps (fun k => (M.level k).1)
      (fun k => (M.step k).Rel) (fun k => (M.step k).euler)
      (fun k ℓ X => (M.level k).2.IsCodeOf ℓ X)
      (fun _ _ _ h => h.isPlanar) (fun _ _ _ h => h.range_label)
      (fun k ℓ X b hℓ hX hb => exists_isMovieStep_of_planeStep (M.step k) ℓ X b hℓ hX hb)
      (fun S hS h i a => (hM.2 S hS i a 0 ⟨0, h0'.symm ▸ one_pos⟩).trans (h _)) h0' hN' hℓ₀ hX₀
  obtain ⟨ℓ, X, hℓ, hX, hmem⟩ :=
    aux ⟨1, D₀⟩ ⟨n, D₁⟩ h0 hN rfl hn ℓ₀ X₀ (Function.injective_of_subsingleton ℓ₀) hX₀
  obtain ⟨comp, par, hm⟩ := hQ
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  let Z : LabelledCode ℕ := ⟨Q, o, ℓ ∘ e, hℓ.comp e.injective⟩
  have hZ : D₂.IsCodeOf ℓ Z :=
    ⟨comp, par, hm, fun d => congrArg ℓ (he d), e.surjective.range_comp ℓ⟩
  obtain ⟨y, hy⟩ := exists_isAlternating_orientedState hX.isPlanar X.orient
  obtain ⟨Φ, -, hfilt, -, -, c, hc, hΦ⟩ := exists_isMonomialAlong_of_trackedChain
    (hX.trackedChain hℓ h12 hZ) hX.isPlanar
    hZ.isPlanar y x hy hx
  have h1 := (hfilt _ _).1 (hmem hX.isPlanar y hy)
  rw [hΦ] at h1
  have h2 := Submodule.smul_mem _ c⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

/-- **Rasmussen's invariant along a movie of Euler characteristic zero.**  Along a connected
movie of plane diagrams of Euler characteristic zero, from a knot diagram to a knot diagram,
Rasmussen's invariant of some labelled code of the last level is at least that of any labelled
code of the first level. -/
theorem rasmussenS_le_of_planeMovie (M : PlaneMovie) (hM : M.IsConnected) (he : M.euler = 0)
    {D₀ D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) {ℓ₀ : Fin 1 → ℕ} {X₀ : LabelledCode ℕ}
    (hX₀ : D₀.IsCodeOf ℓ₀ X₀) :
    ∃ (ℓ : Fin 1 → ℕ) (X : LabelledCode ℕ), D₁.IsCodeOf ℓ X ∧
      rasmussenS X₀.code X₀.orient ≤ rasmussenS X.code X.orient := by
  obtain ⟨ℓ, X, hX, hle⟩ := rasmussenS_add_euler_le_of_planeMovie M hM h0 hN hX₀
  rw [he, add_zero] at hle
  exact ⟨ℓ, X, hX, hle⟩

end KhovanovB
