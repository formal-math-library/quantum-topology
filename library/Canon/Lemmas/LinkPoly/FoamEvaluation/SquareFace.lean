/-
A web with a square face and one of its reductions, as examples of webs.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A square face and its reduction

Two unit squares side by side, one unit apart, are joined by a square between them.  A unit of
flow round the middle square turns two circles of thickness one into a web with a square face
whose sides have thickness two and one in turn.

* `GlFoam.Witness.twoSquares`: the two circles, both anticlockwise.
* `GlFoam.Witness.squareFace`: the web with the square face.
* `GlFoam.Witness.isSquareStep_squareFace`: the step from the one to the other.
-/

namespace GlFoam.Witness

/-- The eight corners of the squares. -/
def facePoint : Fin 8 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1), (2, 0), (3, 0), (3, 1), (2, 1)]

/-- Where the segments of the square face start. -/
def faceTail : Fin 10 → Fin 8 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 2, 4]

/-- Where the segments of the square face end. -/
def faceHead : Fin 10 → Fin 8 :=
  ![1, 2, 3, 0, 5, 6, 7, 4, 7, 1]

/-- The corners differ. -/
theorem facePoint_injective : Function.Injective facePoint := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [facePoint, Prod.ext_iff]

/-- Two different segments of the square face meet at most in a common end. -/
theorem faceSegments_meet (e e' : Fin 10) (h : e ≠ e') :
    segment ℝ (facePoint (faceTail e)) (facePoint (faceHead e)) ∩
        segment ℝ (facePoint (faceTail e')) (facePoint (faceHead e')) ⊆
      ({facePoint (faceTail e), facePoint (faceHead e)} : Set (ℝ × ℝ)) ∩
        {facePoint (faceTail e'), facePoint (faceHead e')} := by
  rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
  fin_cases e <;> fin_cases e' <;>
    first
      | exact absurd rfl h
      | (simp [facePoint, faceTail, faceHead, Prod.ext_iff] at hx hy ⊢
         constructor <;>
           first
             | (left; constructor <;> linarith)
             | (right; constructor <;> linarith))

/-- A point where no segment has an end carries nothing. -/
theorem sum_filter_facePoint {n : ℕ} (f : Fin n → Fin 8) (w : Fin n → ℕ) (p : ℝ × ℝ)
    (hp : ∀ v, facePoint v ≠ p) :
    ∑ e ∈ Finset.univ.filter (fun e => facePoint (f e) = p), w e = 0 :=
  Finset.sum_eq_zero fun _ he => absurd (Finset.mem_filter.1 he).2 (hp _)

/-- The web with a square face: two unit squares, whose facing sides have thickness two, joined by
two segments of thickness one. -/
noncomputable def squareFace : PlaneWeb where
  numEdges := 10
  tail := facePoint ∘ faceTail
  head := facePoint ∘ faceHead
  thickness := ![1, 2, 1, 1, 1, 1, 1, 2, 1, 1]
  thickness_pos e := by fin_cases e <;> decide
  tail_ne_head e h := by
    have := facePoint_injective h
    revert this
    clear h
    revert e
    decide
  meet := faceSegments_meet
  degree p hp := by
    obtain ⟨v, rfl⟩ : ∃ v, facePoint v = p := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨_, rfl⟩
    simp only [Function.comp_apply, facePoint_injective.eq_iff]
    clear hp
    revert v
    decide
  flow p := by
    by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simp only [Function.comp_apply, facePoint_injective.eq_iff]
      revert v
      decide
    · push Not at hp
      simp only [Function.comp_apply, sum_filter_facePoint _ _ _ hp]

/-- Two circles of thickness one: the reduction of the square face. -/
noncomputable def twoSquares : PlaneWeb where
  numEdges := 8
  tail := facePoint ∘ faceTail ∘ Fin.castAdd 2
  head := facePoint ∘ faceHead ∘ Fin.castAdd 2
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  tail_ne_head e := squareFace.tail_ne_head (Fin.castAdd 2 e)
  meet e e' h := faceSegments_meet _ _ fun he => h (Fin.castAdd_injective _ _ he)
  degree p hp := by
    obtain ⟨v, rfl⟩ : ∃ v, facePoint v = p := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨_, rfl⟩
    simp only [Function.comp_apply, facePoint_injective.eq_iff]
    clear hp
    revert v
    decide
  flow p := by
    by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simp only [Function.comp_apply, facePoint_injective.eq_iff]
      revert v
      decide
    · push Not at hp
      simp only [Function.comp_apply, sum_filter_facePoint _ _ _ hp]

/-- The middle square, clockwise. -/
def faceCorner : Fin 4 → Fin 8 :=
  ![1, 2, 7, 4]

/-- Each segment of either web is one of the square face. -/
theorem exists_faceSegment (x : Fin twoSquares.numEdges ⊕ Fin squareFace.numEdges) :
    ∃ e : Fin 10, unionTail twoSquares squareFace x = facePoint (faceTail e) ∧
      unionHead twoSquares squareFace x = facePoint (faceHead e) := by
  rcases x with e | e
  exacts [⟨Fin.castAdd 2 e, rfl, rfl⟩, ⟨e, rfl, rfl⟩]

/-- A segment of the square face is a side of the middle square or meets it at most in a
corner. -/
theorem faceSegment_quad (e : Fin 10) :
    (∃ j, ({facePoint (faceTail e), facePoint (faceHead e)} : Set (ℝ × ℝ)) =
      {(facePoint ∘ faceCorner) j, (facePoint ∘ faceCorner) (j + 1)}) ∨
      convexHull ℝ (Set.range (facePoint ∘ faceCorner)) ∩
          segment ℝ (facePoint (faceTail e)) (facePoint (faceHead e)) ⊆
        Set.range (facePoint ∘ faceCorner) ∩ {facePoint (faceTail e), facePoint (faceHead e)} := by
  have hside : (∃ j, (faceTail e = faceCorner j ∧ faceHead e = faceCorner (j + 1)) ∨
      (faceTail e = faceCorner (j + 1) ∧ faceHead e = faceCorner j)) ∨
        e ∈ ({0, 2, 3, 4, 5, 6} : Finset (Fin 10)) := by
    revert e
    decide
  rcases hside with ⟨j, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ | he
  · exact .inl ⟨j, by simp [h₁, h₂]⟩
  · exact .inl ⟨j, by rw [Set.pair_comm]; simp [h₁, h₂]⟩
  refine .inr fun x hx => ?_
  obtain ⟨hbox, a, b, ha, hb, hab, rfl⟩ := hx
  have box : convexHull ℝ (Set.range (facePoint ∘ faceCorner)) ⊆
      Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 := convexHull_min (by
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [facePoint, faceCorner]) ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := box hbox
  clear hbox box
  fin_cases he <;>
    simp [facePoint, faceTail, faceHead, faceCorner, Prod.ext_iff, Fin.exists_fin_succ]
      at hx₀ hy₀ hx₁ hy₁ ⊢ <;>
    first
      | (exfalso; linarith)
      | (constructor <;>
          first
            | linarith
            | (left; linarith)
            | (right; linarith)
            | (left; constructor <;> linarith)
            | (right; left; constructor <;> linarith)
            | (right; right; left; constructor <;> linarith)
            | (right; constructor <;> linarith))

open Classical in
/-- Webs on segments of the square face that differ by a unit of flow round the middle square
differ by a step there. -/
theorem isSquareStep_of_faceSegments {Γ Γ' : PlaneWeb}
    (hseg : ∀ x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges, ∃ e : Fin 10,
      unionTail Γ Γ' x = facePoint (faceTail e) ∧ unionHead Γ Γ' x = facePoint (faceHead e))
    (hstep : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q +
      ((Finset.univ.filter fun j => (facePoint ∘ faceCorner) j = p ∧
          (facePoint ∘ faceCorner) (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j => (facePoint ∘ faceCorner) j = q ∧
          (facePoint ∘ faceCorner) (j + 1) = p).card) :
    IsSquareStep Γ Γ' (facePoint ∘ faceCorner) := by
  have inj : Function.Injective (facePoint ∘ faceCorner) :=
    facePoint_injective.comp (by decide)
  refine ⟨Or.inr fun j => ?_, hstep, fun x y => ?_, fun x y => ?_, fun x => ?_,
    fun p => ?_⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [det2, facePoint, faceCorner, show (1 : Fin 4) + 2 = 3 from rfl,
      show (2 : Fin 4) + 2 = 0 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
      show (3 : Fin 4) + 2 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl]
  · obtain ⟨e, he, he'⟩ := hseg x
    obtain ⟨f, hf, hf'⟩ := hseg y
    rw [he, he', hf, hf']
    rcases eq_or_ne e f with rfl | hne
    exacts [.inl ⟨rfl, rfl⟩, .inr (faceSegments_meet e f hne)]
  · obtain ⟨e, he, he'⟩ := hseg x
    obtain ⟨f, hf, hf'⟩ := hseg y
    rw [he, he', hf, hf', facePoint_injective.eq_iff, facePoint_injective.eq_iff]
    clear he he' hf hf'
    revert e f
    decide
  · obtain ⟨e, he, he'⟩ := hseg x
    rw [he, he']
    exact faceSegment_quad e
  · by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      refine le_trans (Set.ncard_le_ncard (t := ↑((Finset.univ.filter fun w : Fin 8 =>
          ∃ e, (faceTail e = v ∧ faceHead e = w) ∨ (faceTail e = w ∧ faceHead e = v)).image
            facePoint)) ?_ (Finset.finite_toSet _)) ?_
      · rintro q ⟨x, hx⟩
        obtain ⟨e, he, he'⟩ := hseg x
        rw [he, he'] at hx
        rcases hx with ⟨h₁, rfl⟩ | ⟨rfl, h₂⟩
        · simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
          exact ⟨_, ⟨e, .inl ⟨facePoint_injective h₁, rfl⟩⟩, rfl⟩
        · simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
          exact ⟨_, ⟨e, .inr ⟨rfl, facePoint_injective h₂⟩⟩, rfl⟩
      · rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ facePoint_injective]
        revert v
        decide
    · refine le_of_eq_of_le ?_ (Nat.zero_le 3)
      convert Set.ncard_empty (ℝ × ℝ)
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro q ⟨x, hx⟩
      obtain ⟨e, he, he'⟩ := hseg x
      rw [he, he'] at hx
      rcases hx with ⟨h₁, -⟩ | ⟨-, h₂⟩
      exacts [hp ⟨_, h₁⟩, hp ⟨_, h₂⟩]

open Classical in
/-- The two circles and the square face differ by a unit of flow round the middle square. -/
theorem isSquareStep_squareFace :
    IsSquareStep twoSquares squareFace (facePoint ∘ faceCorner) := by
  refine isSquareStep_of_faceSegments exists_faceSegment fun p q => ?_
  by_cases hp : ∃ v, facePoint v = p
  · by_cases hq : ∃ v, facePoint v = q
    · obtain ⟨v, rfl⟩ := hp
      obtain ⟨w, rfl⟩ := hq
      simp only [PlaneWeb.netFlow, twoSquares, squareFace, Function.comp_apply,
        facePoint_injective.eq_iff]
      revert v w
      decide
    · push Not at hq
      simp [PlaneWeb.netFlow, twoSquares, squareFace, hq]
  · push Not at hp
    simp [PlaneWeb.netFlow, twoSquares, squareFace, hp]

end GlFoam.Witness
