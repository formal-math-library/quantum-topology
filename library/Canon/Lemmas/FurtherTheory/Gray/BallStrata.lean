/-
The strata on the boundary of a ball are those of its sphere.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Marks
import Canon.Lemmas.DefectTQFT.Gray.BottomLines
import Canon.Lemmas.DefectTQFT.Gray.Realise.StackMark

/-!
# Strata of balls and of their boundary

The picture of a ball shows on each face of its box the strata that the sphere has on the
corresponding face of the cube.

## Main results

* `FurtherTheory.exists_stratum_ball`, `FurtherTheory.exists_stratum_sphere`: every point of a face
  of the sphere has its stratum on the same face of the ball, and conversely.
* `FurtherTheory.not_isBall_top`, `FurtherTheory.not_isBall_bottom`: a ball with a surface at the
  top or at the bottom does not fill a sphere that has only bulk there.
-/

noncomputable section

open DefectTQFT DefectTQFT.StratifiedComplex

namespace FurtherTheory

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {M N : DefectObj D} {W : DefectBordism M N}
  {X : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label} {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
  {φ : W.complex.PictureIso X μ n} {ψ : N.complex.PictureIso cubeBoundary ν n'} {size : Fin 3 → ℝ}

/-- A point of a face of the sphere has its stratum on the same face of the box. -/
theorem exists_stratum_ball (h : φ.IsOuterBoundary ψ W.outMap size) {q : Fin 3 → ℝ}
    (hq : q ∈ cubeBoundary) : ∃ r : Fin 3 → ℝ, (μ r).stratum = (ν q).stratum ∧
      ∀ i, (q i = 0 → r i = 0) ∧ (q i = 1 → r i = size i) := by
  obtain ⟨r, hr, hk⟩ := h.exists_sitsAt (ψ.toHomeomorph.symm ⟨q, hq⟩)
  have e := (BottomLines.labelAt_out φ hr).trans (ψ.labelAt_eq _)
  rw [Homeomorph.apply_symm_apply] at e hk
  exact ⟨r, Option.some.inj e, hk⟩

/-- A point of a face of the box has its stratum on the same face of the sphere. -/
theorem exists_stratum_sphere (h : φ.IsOuterBoundary ψ W.outMap size) {r : Fin 3 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc 0 (size i)) (hr' : ∃ i, r i = 0 ∨ r i = size i) :
    ∃ q ∈ cubeBoundary, (μ r).stratum = (ν q).stratum ∧
      ∀ i, (q i = 0 → r i = 0) ∧ (q i = 1 → r i = size i) := by
  obtain ⟨x, hx⟩ := h.exists_point hr hr'
  obtain ⟨r', hx', hk⟩ := h.exists_sitsAt x
  obtain rfl := hx'.unique hx
  exact ⟨_, (ψ.toHomeomorph x).2, Option.some.inj ((BottomLines.labelAt_out φ hx).trans
    (ψ.labelAt_eq x)), hk⟩

/-- A word of surfaces is drawn with a surface. -/
theorem exists_surface {A : AdjacencyReading D} {a b : A.data.D3} (f : SurfaceWord A.data a b)
    (h : f.letters ≠ []) : ∃ x ∈ Set.Icc (0 : ℝ) 1, (f.drawing x).stratum.1 = 2 := by
  have h0 := List.length_pos_iff.2 h
  refine ⟨slot f.letters.length 0, ?_, ?_⟩
  · have : (1 : ℝ) ≤ f.letters.length := by exact_mod_cast h0
    simp only [slot, Nat.cast_zero, zero_add, Set.mem_Icc, sub_nonneg, sub_le_self_iff]
    exact ⟨(div_le_one (by positivity)).2 (by linarith), by positivity⟩
  · have h1 : f.drawing (slot f.letters.length 0) = .surface f.letters[0] :=
      stackMark_evenlySpaced_slot h0
    rw [h1]
    rfl

section Fill

variable {A : AdjacencyReading D} {a b : A.data.D3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {X : StepSequence G (SurfaceWord.id (D := A.data) a) (SurfaceWord.id a)}
  {x : ℝ}

/-- A ball with a surface at the top does not fill a sphere without strata but those at the
bottom. -/
theorem not_isBall_top {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X .nil) n'}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : (μ ![x, 0, 1]).stratum.1 = 2) :
    ¬ W.IsBall μ ![1, 1, 1] ψ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨q, -, e, hk⟩ := exists_stratum_sphere hφ (r := ![x, 0, 1])
    (fun i => by fin_cases i <;> first | exact hx | simp) ⟨2, .inr rfl⟩
  have hs : sphereMark glyph X .nil q = .bulk a := by
    unfold sphereMark
    rw [if_neg fun h => one_ne_zero ((hk 2).1 h)]
    split_ifs <;> rfl
  rw [e, hs] at h
  exact absurd h (show (3 : Fin 4) ≠ 2 by decide)

/-- A ball with a surface at the bottom does not fill a sphere without strata but those at the
top. -/
theorem not_isBall_bottom {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph .nil X) n'}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : (μ ![x, 0, 0]).stratum.1 = 2) :
    ¬ W.IsBall μ ![1, 1, 1] ψ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨q, -, e, hk⟩ := exists_stratum_sphere hφ (r := ![x, 0, 0])
    (fun i => by fin_cases i <;> first | exact hx | simp) ⟨2, .inl rfl⟩
  have hs : sphereMark glyph .nil X q = .bulk a := by
    unfold sphereMark
    rw [if_neg fun h => zero_ne_one ((hk 2).2 h)]
    split_ifs <;> rfl
  rw [e, hs] at h
  exact absurd h (show (3 : Fin 4) ≠ 2 by decide)

end Fill

section Bends

variable {A : AdjacencyReading D} {a b : A.data.D3} {f g : SurfaceWord A.data a b}
  (X : FoldedSequence f g) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)

include hx

/-- The edges of a valley show the surfaces of the target. -/
theorem coevMark_edge {z : ℝ} (hz : z = 0 ∨ z = 1) : coevMark X ![x, 0, z] = g.drawing x := by
  refine (eqOn_coevMark X ⟨fun i => ?_, 2, hz⟩).trans ?_
  · rcases hz with rfl | rfl <;> fin_cases i <;> first | exact hx | simp
  · rcases hz with rfl | rfl
    · exact (if_neg zero_ne_one).trans (if_pos rfl)
    · exact (if_pos rfl).trans (StepSequence.drawing_of_nonpos _ _ le_rfl x)

/-- The top edges of an arch show the surfaces of the source. -/
theorem evMark_edge : evMark X ![x, 0, 1] = f.drawing x :=
  (eqOn_evMark X ⟨fun i => by fin_cases i <;> first | exact hx | simp, 2, .inr rfl⟩).trans
    (if_pos rfl)

end Bends

end FurtherTheory

end
