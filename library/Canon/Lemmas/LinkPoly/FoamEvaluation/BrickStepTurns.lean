/-
The surfaces of a coloured step at a brick and the rotation numbers.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights

/-!
# Euler characteristics of steps and rotation numbers

A step that raises a height by one at a brick changes its rotation number by one less half the
legs, and this is the Euler characteristic of the surface of the height in the step.  So the half
sum of both is this number if the height is raised and zero if it is lowered or kept.  In a closed
stack of steps the rotation numbers cancel, and half the Euler characteristic of a surface is a sum
over the steps.

* `GlFoam.Brick.eulerChar_monochrome_step`: the surface of a pigment in a coloured step.
* `GlFoam.Brick.turning_add_one`: the change of the rotation number.
* `GlFoam.Brick.stepTurn`, `GlFoam.Brick.two_mul_stepTurn`: the half sum.
-/

namespace GlFoam

/-- The triangles of a polygon step that part a pigment from one that is nowhere. -/
theorem parted_polygonPigments_iff {N M n : ℕ} {Γ Γ' : PlaneWeb}
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    {S : Finset (Fin N)} {δ : Fin Γ.numEdges → Finset (Fin M)}
    {δ' : Fin Γ'.numEdges → Finset (Fin M)} {T : Finset (Fin M)} {i : Fin N} {k l : Fin M}
    (h : ∀ e, (k ∈ δ e ↔ i ∈ γ e) ∧ l ∉ δ e) (h' : ∀ e, (k ∈ δ' e ↔ i ∈ γ' e) ∧ l ∉ δ' e)
    (hS : (k ∈ T ↔ i ∈ S) ∧ l ∉ T) (t : Fin (polygonSize Γ Γ' n)) :
    ¬ (k ∈ polygonPigments δ δ' T n t ↔ l ∈ polygonPigments δ δ' T n t) ↔
      i ∈ polygonPigments γ γ' S n t := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, x⟩, rfl⟩ | ⟨⟨e, x⟩, rfl⟩ | ⟨x, rfl⟩
  · rw [polygonPigments_lower, polygonPigments_lower, (h e).1]
    simp [(h e).2]
  · rw [polygonPigments_upper, polygonPigments_upper, (h' e).1]
    simp [(h' e).2]
  · rw [polygonPigments_membrane, polygonPigments_membrane, hS.1]
    simp [hS.2]

namespace Brick

open Finsupp (single)
open Triangulation FoamBetween

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {m : ℕ}

/-- The Euler characteristic of the surface of a pigment in a coloured step. -/
theorem eulerChar_monochrome_step {P : Fin 6 → ℝ × ℝ} {C : ℝ × ℝ} {ε : ℤ}
    (h : IsPolygonStep (web H) (web H') m P C)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (hP : ∀ g u v, (web (g + single p ε)).netFlow u v = (web g).netFlow u v + polygonTurns P u v)
    (hε : ε ≠ 0) (b : HeightFamily H N) (a : HeightFamily H' N)
    (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev) (c : Colouring N h.foam)
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) (i : Fin N) :
    eulerChar (FoamBetween.polygonStep h D).vertex (c.monochrome i) =
      if a.1 i p = b.1 i p then (0 : ℤ) else 1 - (legCount (b.1 i) p / 2 : ℕ) := by
  obtain ⟨hS, hx⟩ := step_moved h D hP hε b a c hb ha
  have ext : ∀ {H : ℤ × ℤ →₀ ℤ} (b : HeightFamily H N),
      IsHeightFamily H (Fin.snoc (α := fun _ => ℤ × ℤ →₀ ℤ) b.1 0) := fun b => by
    refine ⟨by simp [Fin.sum_univ_castSucc, b.2.1], fun x s => ?_⟩
    induction x using Fin.lastCases with
    | last => simp
    | cast x => simpa using b.2.2 x s
  have hmem : ∀ {H : ℤ × ℤ →₀ ℤ} (b : HeightFamily H N) (e : Fin (segments H).card),
      (i.castSucc ∈ familyColouring H (Fin.snoc (α := fun _ => ℤ × ℤ →₀ ℤ) b.1 0) e ↔
        i ∈ familyColouring H b.1 e) ∧
      Fin.last N ∉ familyColouring H (Fin.snoc (α := fun _ => ℤ × ℤ →₀ ℤ) b.1 0) e :=
    fun b e => by simp [familyColouring]
  have hmono : ∀ {K : Foam ((ℝ × ℝ) × ℝ)} (d : Colouring N K) t,
      t ∈ d.monochrome i ↔ i ∈ d.pigments t := fun d t => by simp [Colouring.monochrome]
  have hmap : ∀ T : Finset (Fin N), (i.castSucc ∈ T.map Fin.castSuccEmb ↔ i ∈ T) ∧
      Fin.last N ∉ T.map Fin.castSuccEmb := fun T => by simp
  refine (congrArg _ (Finset.ext fun t => Iff.trans (Iff.trans ?_ (parted_polygonPigments_iff
    (hmem b) (hmem a) (hmap (c.1 h.membraneFacet)) t).symm) (by simp))).trans
      ((eulerChar_pigmentStep h.toFlowStep.isFanTriangulation h.toFlowStep.injective
        h.toFlowStep.three_le (ext b).isColouring ((isPigmentStep_iff (ext b) (ext a) p
          ((c.1 h.membraneFacet).map Fin.castSuccEmb) hP).2 fun x => ?_) i.castSucc
            (Fin.last N)).trans ?_)
  · rw [← hb, ← ha, ← h.pigments_eq D c]
    exact hmono c t
  · induction x using Fin.lastCases with
    | last => simp
    | cast x =>
      simp only [Fin.snoc_castSucc, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx x
  · have e := card_sides_sub_corners hrev (ext b) i.castSucc (Fin.last N)
    rw [Fin.snoc_castSucc, Fin.snoc_last, sub_zero] at e
    have hiff : (i.castSucc ∈ (c.1 h.membraneFacet).map Fin.castSuccEmb ↔
        Fin.last N ∈ (c.1 h.membraneFacet).map Fin.castSuccEmb) ↔ a.1 i p = b.1 i p := by
      simp [hS]
    simp only [hiff]
    split_ifs
    · rfl
    · linarith

/-- Raising a height by one at a brick adds to the rotation number one less half the legs. -/
theorem turning_add_one {g : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}
    (h : ∀ k, g (hexNeighbour p k) = g p ∨ g (hexNeighbour p k) = g p + 1) :
    turning (g + single p 1) - turning g = 1 - (legCount g p / 2 : ℕ) := by
  obtain ⟨i, j⟩ := p
  rw [turning_sub_at_brick (g := g + single (i, j) 1) (g' := g) (i := i) (j := j)
    fun r hr => by simp [Finsupp.single_eq_of_ne hr], legCount_eq]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [hexNeighbour, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  simp only [cornerTurn, Fin.sum_univ_six, hexNeighbour, Matrix.cons_val,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Prod.mk.injEq,
    show j + 1 - 1 = j by ring, show i + 1 - 1 = i by ring, show j + 1 + 1 = j + 2 by ring,
    show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, show i ≠ i - 1 by omega, show i ≠ i + 1 by omega,
    show j ≠ j - 1 by omega, show j ≠ j + 1 by omega, show j ≠ j + 2 by omega,
    show j ≠ j - 2 by omega, false_and, and_false, and_self, if_true, if_false, add_zero]
  generalize g (i - 1, j + 2) = x
  generalize g (i + 1, j - 2) = y
  generalize g (i, j) = c at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;>
    simp [h0, h1, h2, h3, h4, h5] <;> ring

/-- The part of a step in the exponents for one height, or the difference of two heights: one less
half the legs if it is raised at the brick. -/
def stepTurn (p : ℤ × ℤ) (g g' : ℤ × ℤ →₀ ℤ) : ℤ :=
  if g' p = g p + 1 then 1 - (legCount g p / 2 : ℕ) else 0

/-- Twice this part is the Euler characteristic of the surface and the change of the rotation
number. -/
theorem two_mul_stepTurn {g g' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (e : ∀ q, q ≠ p → g' q = g q)
    (hp : (g' p - g p).natAbs ≤ 1) (h : ∀ k, (g p - g (hexNeighbour p k)).natAbs ≤ 1)
    (h' : ∀ k, (g' p - g' (hexNeighbour p k)).natAbs ≤ 1) :
    2 * stepTurn p g g' = (if g' p = g p then (0 : ℤ) else 1 - (legCount g p / 2 : ℕ)) +
      turning g' - turning g := by
  have hne : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have hadd : ∀ {f f' : ℤ × ℤ →₀ ℤ} {δ : ℤ}, (∀ q, q ≠ p → f' q = f q) → f' p = f p + δ →
      f' = f + single p δ := fun e₁ e₂ => by
    ext q
    rcases eq_or_ne q p with rfl | hq
    · simp [e₂]
    · simp [e₁ q hq, hq]
  have hk : ∀ k, _ := fun k => h k
  have hk' : ∀ k, _ := fun k => h' k
  simp only [e _ (hne _)] at hk'
  rw [stepTurn]
  rcases lt_trichotomy (g' p) (g p) with hlt | heq | hgt
  · have h₁ : g p = g' p + 1 := by omega
    have key := turning_add_one (g := g') (p := p) fun k => by
      rw [e _ (hne k)]
      have := hk k
      have := hk' k
      omega
    rw [← hadd (fun q hq => (e q hq).symm) h₁, legCount_congr e] at key
    rw [if_neg (by omega), if_neg hlt.ne]
    linarith
  · rw [if_neg (by omega), if_pos heq, hadd e (δ := 0) (by omega)]
    simp
  · have h₁ : g' p = g p + 1 := by omega
    have key := turning_add_one (g := g) (p := p) fun k => by
      have := hk k
      have := hk' k
      omega
    rw [← hadd e h₁] at key
    rw [if_pos h₁, if_neg hgt.ne']
    linarith

end Brick

end GlFoam
