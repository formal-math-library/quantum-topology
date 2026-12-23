/-
The lines and folds of a diagram and their ends on its sphere.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.OnePhase
import Canon.Lemmas.DefectTQFT.Gray.Realise.LoopParameter
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The ends of lines on the sphere between two diagrams

Every line and every fold of a diagram is drawn at a point of the square, and where a line is drawn
it is one of the diagram. So the points of a sphere between two diagrams are the ends of their
lines.

## Main definitions and results

* `FurtherTheorems.DefectGray.HasLine X m ε`: the sequence `X` has a line `m` with orientation `ε`.
* `FurtherTheorems.DefectGray.exists_drawing_eq`: where a line or fold is drawn.
* `FurtherTheorems.DefectGray.exists_point_iff_of_chart`: the points of the sphere and their signs.
-/

noncomputable section

namespace FurtherTheorems.DefectGray

open DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.ChartedSphere

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g}

/-- The sequence has a line with the given label and orientation. -/
def HasLine (X : FoldedSequence f g) (m : D.Label 1) (ε : ℤˣ) : Prop :=
  ∃ p ∈ X.gens, FoldedLabel.glyph p.2.2.2 = .line m ε

/-- A mark of a line shows its label and an orientation. -/
theorem exists_line_of_stratum {L : Fin 4 → Type u} {m : L 1} : ∀ {μ : Mark L}, μ.stratum = ⟨1, m⟩ →
    ∃ ε, μ = .line m ε
  | .line _ ε, h => ⟨ε, congrArg (Mark.line · ε) (eq_of_heq (Sigma.mk.inj h).2)⟩

/-- Where a line is drawn, it is one of the sequence. -/
theorem hasLine_of_drawingAt {m : D.Label 1} : ∀ {g : SurfaceWord A.data a b}
    (X : FoldedSequence f g) {τ x : ℝ}, (X.drawingAt FoldedLabel.glyph τ x).stratum = ⟨1, m⟩ →
      ∃ ε, HasLine X m ε ∧ X.drawingAt FoldedLabel.glyph τ x = .line m ε
  | _, .nil, _, _, h => absurd (congrArg Sigma.fst h) (stratum_stackMark_ne_one _ _ _)
  | _, .cons p s, τ, x, h => by
    rw [StepSequence.drawingAt] at h ⊢
    split_ifs at h ⊢
    · obtain ⟨ε, ⟨q, hq, hl⟩, e⟩ := hasLine_of_drawingAt p h
      exact ⟨ε, ⟨q, List.mem_append_left _ hq, hl⟩, e⟩
    · unfold Step.drawing at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢
      · obtain ⟨ε, h⟩ := exists_line_of_stratum h
        exact ⟨ε, ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩, h⟩
      all_goals exact absurd (congrArg Sigma.fst h) (stratum_stackMark_ne_one _ _ _)

/-- Every line and every fold of a sequence is drawn at some time and position. -/
theorem exists_drawingAt_eq : ∀ {g : SurfaceWord A.data a b} (X : FoldedSequence f g) {p},
    p ∈ X.gens → ∃ τ ∈ Set.Icc (0 : ℝ) X.gens.length, ∃ x ∈ Set.Icc (0 : ℝ) 1,
      X.drawingAt FoldedLabel.glyph τ x = FoldedLabel.glyph p.2.2.2
  | _, .cons q s, p, hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨τ, hτ, x, hx, h⟩ := exists_drawingAt_eq q hp
      refine ⟨τ, ⟨hτ.1, hτ.2.trans ?_⟩, x, hx, (if_pos hτ.2).trans h⟩
      simp [StepSequence.gens]
    · obtain rfl := List.mem_singleton.1 hp
      refine ⟨q.gens.length + 1 / 2, ⟨by positivity, ?_⟩, slot (s.left.letters.length + 1 +
        s.right.letters.length) s.left.letters.length, ?_, ?_⟩
      · simp only [StepSequence.gens, List.length_append, List.length_singleton, Nat.cast_add]
        norm_num
      · exact Set.Ioo_subset_Icc_self (slot_mem (by omega))
      · rw [StepSequence.drawingAt, if_neg (by norm_num), add_sub_cancel_left]
        exact if_pos ⟨rfl, rfl⟩

/-- Every line and every fold of a sequence is drawn at a point of the square. -/
theorem exists_drawing_eq {p} (hp : p ∈ X.gens) : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
    X.drawing FoldedLabel.glyph x y = FoldedLabel.glyph p.2.2.2 := by
  obtain ⟨τ, hτ, x, hx, h⟩ := exists_drawingAt_eq X hp
  have hn : (0 : ℝ) < X.gens.length := Nat.cast_pos.2 (List.length_pos_of_mem hp)
  refine ⟨x, hx, 1 - τ / X.gens.length, ⟨sub_nonneg.2 ((div_le_one hn).2 hτ.2),
    sub_le_self _ (div_nonneg hτ.1 hn.le)⟩, ?_⟩
  rw [StepSequence.drawing, sub_sub_cancel, div_mul_cancel₀ _ hn.ne']
  exact h

/-- The points of the sphere are the ends of the lines. A line of `Y` leaves the sphere, so its end
has the sign of the line; a line of `X` enters it, so its end has the opposite sign. -/
theorem exists_point_iff_of_chart {S : StratifiedComplex D.Label 1}
    (φ : S.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q])
    (m : D.Label 1) (ε : ℤˣ) :
    (∃ x : S.Space, S.labelAt x = some ⟨1, m⟩ ∧ S.orient (S.support x.1) = ε) ↔
      HasLine Y m ε ∨ HasLine X m (-ε) := by
  have key : ∀ ε τ : ℤˣ, 0 < ((ε : ℤ) : ℝ) * ((τ : ℤ) : ℝ) → ε = τ := fun ε τ h => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
    all_goals first | rfl | (norm_num at h)
  -- the sign of a point where the line `m` with orientation `σ` is drawn
  have sign : ∀ x σ, sphereMark FoldedLabel.glyph X Y (φ.toHomeomorph x).1 = .line m σ →
      ((φ.toHomeomorph x).1 2 = 1 → S.orient (S.support x.1) = σ) ∧
      ((φ.toHomeomorph x).1 2 = 0 → S.orient (S.support x.1) = -σ) := by
    intro x σ h
    have ho := orient_support φ x (by rw [h]; rfl)
    rw [h] at ho
    refine ⟨fun hz => key _ _ ?_, fun hz => key _ _ ?_⟩ <;>
      simpa [Mark.orientValue, cubeOutward, hz] using ho
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm := Option.some_inj.1 ((φ.labelAt_eq x).symm.trans hx)
    by_cases h1 : (φ.toHomeomorph x).1 2 = 1
    · have e : sphereMark FoldedLabel.glyph X Y (φ.toHomeomorph x).1 = _ := if_pos h1
      obtain ⟨σ, hl, hd⟩ := hasLine_of_drawingAt Y (e ▸ hm)
      exact .inl (((sign x σ (e.trans hd)).1 h1) ▸ hl)
    · by_cases h0 : (φ.toHomeomorph x).1 2 = 0
      · have e : sphereMark FoldedLabel.glyph X Y (φ.toHomeomorph x).1 = _ :=
          (if_neg h1).trans (if_pos h0)
        obtain ⟨σ, hl, hd⟩ := hasLine_of_drawingAt X (e ▸ hm)
        rw [(sign x σ (e.trans hd)).2 h0, neg_neg]
        exact .inr hl
      · simp only [sphereMark, h1, h0, if_false] at hm
        split_ifs at hm <;> exact absurd (congrArg Sigma.fst hm) (stratum_stackMark_ne_one _ _ _)
  · -- a line of a diagram drawn on the face at height `z`
    have point : ∀ (W : FoldedSequence f g) (z : ℝ) (hz : z = 0 ∨ z = 1) {σ : ℤˣ},
        (∀ x y, sphereMark FoldedLabel.glyph X Y ![x, y, z] = W.drawing FoldedLabel.glyph x y) →
        HasLine W m σ → ∃ x, (φ.toHomeomorph x).1 2 = z ∧
          sphereMark FoldedLabel.glyph X Y (φ.toHomeomorph x).1 = .line m σ := by
      rintro W z hz σ hW ⟨p, hp, hl⟩
      obtain ⟨x, hx, y, hy, h⟩ := exists_drawing_eq hp
      let q : cubeBoundary := ⟨![x, y, z], fun i => by
        fin_cases i
        exacts [hx, hy, hz.elim (fun h => by simp [h]) fun h => by simp [h]], 2, hz⟩
      refine ⟨φ.toHomeomorph.symm q, ?_, ?_⟩ <;> rw [Homeomorph.apply_symm_apply]
      · rfl
      · exact (hW x y).trans (h.trans hl)
    rintro (h | h)
    · obtain ⟨x, hz, hx⟩ := point Y 1 (.inr rfl) (fun x y => if_pos rfl) h
      exact ⟨x, (φ.labelAt_eq x).trans (by rw [hx]; rfl), (sign x ε hx).1 hz⟩
    · obtain ⟨x, hz, hx⟩ := point X 0 (.inl rfl) (fun x y => by simp [sphereMark]) h
      exact ⟨x, (φ.labelAt_eq x).trans (by rw [hx]; rfl), by
        rw [(sign x _ hx).2 hz, neg_neg]⟩

/-- The step with the line `l`, which points up, and no surface beside it. -/
def lineStep {a b : A.data.D3} {f g : SurfaceWord A.data a b} (l : LineVertex g f) :
    Step FoldedLabel f g where
  start := a
  finish := b
  left := .id a
  src := f
  tgt := g
  right := .id b
  gen := .inl (.inr l)
  src_eq := (SurfaceWord.comp_id f).symm
  tgt_eq := (SurfaceWord.comp_id g).symm

/-- The lines of a sequence with one more line. -/
theorem hasLine_cons {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X : FoldedSequence f g)
    (l : LineVertex h g) (m : D.Label 1) (ε : ℤˣ) :
    HasLine (StepSequence.cons X (lineStep l)) m ε ↔ HasLine X m ε ∨ l.label = m ∧ 1 = ε := by
  constructor
  · rintro ⟨p, hp, h⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact .inl ⟨p, hp, h⟩
    · obtain rfl := List.mem_singleton.1 hp
      exact .inr (Mark.line.inj h)
  · rintro (⟨p, hp, h⟩ | ⟨rfl, rfl⟩)
    · exact ⟨p, List.mem_append_left _ hp, h⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-- The surfaces of the pictured sphere of the source. -/
inductive Surface
  | α | β | γ

/-- The lines of the pictured sphere of the source, one below and three above. -/
inductive Line
  | x | y₁ | y₂ | y₃
  deriving DecidableEq

/-- The surfaces around the lines of the pictured sphere. -/
def around : Line → List (Surface × ℤˣ)
  | .x => [(.α, 1), (.γ, -1), (.β, -1)]
  | .y₁ => [(.α, 1), (.β, -1)]
  | .y₂ => [(.β, 1), (.β, -1)]
  | .y₃ => [(.β, 1), (.γ, -1), (.β, -1)]

/-- The two diagrams of the pictured sphere of the source, from the surface `α` to the surfaces `β`
and `γ`: `X` has one line, `Y` has three. -/
theorem exists_pictured_diagrams :
    ∃ (A : AdjacencyReading (OnePhase.data around)) (f g : SurfaceWord A.data () ())
      (X Y : FoldedSequence f g),
      f.letters = [(Surface.α, 1)] ∧ g.letters = [(Surface.β, 1), (Surface.γ, 1)] ∧
      (∀ (k : Line) ε, HasLine X k ε ↔ k = .x ∧ ε = 1) ∧
      ∀ (k : Line) ε, HasLine Y k ε ↔ k ≠ .x ∧ ε = 1 := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading around fun k => by
    cases k <;> exact List.cons_ne_nil _ _
  let α : SurfaceWord A.data () () := ⟨[(Surface.α, 1)], rfl, rfl⟩
  let β : SurfaceWord A.data () () := ⟨[(Surface.β, 1)], rfl, rfl⟩
  let βγ : SurfaceWord A.data () () := ⟨[(Surface.β, 1), (Surface.γ, 1)], rfl, rfl, rfl⟩
  have hnil : ∀ (k : Line) ε, ¬ HasLine (A := A) (f := α) .nil k ε := fun k ε ⟨_, hp, _⟩ => by
    cases hp
  refine ⟨A, α, βγ,
    .single (lineStep (A := A) ⟨Line.x, hA .x⟩),
    ((StepSequence.single (lineStep (A := A) (f := α) (g := β) ⟨Line.y₁, hA .y₁⟩)).cons
      (lineStep (A := A) (f := β) (g := β) ⟨Line.y₂, hA .y₂⟩)).cons
      (lineStep (A := A) ⟨Line.y₃, hA .y₃⟩), rfl, rfl, fun k ε => ?_, fun k ε => ?_⟩
  · refine ((hasLine_cons _ _ _ _).trans (or_iff_right (hnil k ε))).trans ?_
    exact and_congr eq_comm eq_comm
  · refine (hasLine_cons _ _ _ _).trans ((or_congr_left ((hasLine_cons _ _ _ _).trans
      (or_congr_left ((hasLine_cons _ _ _ _).trans (or_iff_right (hnil k ε)))))).trans ?_)
    cases k <;> simp [eq_comm] <;> exact fun _ => rfl

end FurtherTheorems.DefectGray

end
