/-
Representations of a conformal net on a circle from two opposite windows.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleWindows

/-!
# A representation on the circle from two opposite windows

The circle of length four is covered by the windows of length two around the points `0`, `1`, `2`
and `3`. Representations of the four windows that agree on the arcs between neighbouring points make
up a representation on the circle as soon as those of the opposite windows around `0` and `2`
commute: by additivity and locality those around `1` and `3` then commute as well.

## Main definitions and results

* `FurtherNotions.ConformalNets.quarter`: the arc between two neighbouring points, with its embeddings
  `quarterLeft` and `quarterRight` into the windows around them.
* `FurtherNotions.ConformalNets.exists_circleRep_of_opposite`: the representation on the circle.
-/

open Set ConformalNet ConformalNet.Net VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.ConformalNets

variable {A : Net} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The arc of the circle from the point `i` to the next one. -/
def quarter (i : Fin 4) : Interval := ⟨(i : ℕ), (i : ℕ) + 1, by linarith⟩

/-- The arc between two neighbouring points as the right half of the window around the first. -/
def quarterLeft (i : Fin 4) : Interval.Emb (quarter i) (window i) :=
  Interval.Emb.incl (by simp [quarter, window]) le_rfl

/-- The arc between two neighbouring points as the left half of the window around the second. From
the last point to the first the coordinate drops by four. -/
def quarterRight (i : Fin 4) : Interval.Emb (quarter i) (window (i + 1)) :=
  Interval.Emb.shift (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1))
    (by simp only [quarter, window]; linarith) (by simp only [quarter, window]; linarith)

/-- Before the last point the coordinate of an arc is that of the window around its end. -/
theorem coe_quarterRight {i : Fin 4} (hi : i ≠ 3) (u : (quarter i).carrier) :
    (quarterRight i u : ℝ) = u := by
  have h : ((i + 1 : Fin 4) : ℕ) = (i : ℕ) + 1 :=
    Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last i) hi)
  show (u : ℝ) + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)) = u
  rw [h, Nat.cast_add, Nat.cast_one, sub_self, add_zero]

/-- From the last point to the first the coordinate drops by four. -/
theorem coe_quarterRight_last (u : (quarter 3).carrier) : (quarterRight 3 u : ℝ) = u - 4 := by
  show (u : ℝ) + (((3 + 1 : Fin 4) : ℕ) - (((3 : Fin 4) : ℕ) + 1)) = u - 4
  norm_num
  ring

/-- The range of the right half of a window. -/
theorem range_quarterLeft (i : Fin 4) : (quarterLeft i).range = Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1) :=
  range_eq_Icc_of_forall_eq _ fun _ => rfl

/-- The range of the left half of a window. -/
theorem range_quarterRight (i : Fin 4) :
    (quarterRight i).range = Icc (((i + 1 : Fin 4) : ℕ) - 1 : ℝ) ((i + 1 : Fin 4) : ℕ) := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨h₁, h₂⟩ : ((i : ℕ) : ℝ) ≤ u ∧ (u : ℝ) ≤ (i : ℕ) + 1 := u.2
    show _ ≤ (u : ℝ) + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)) ∧
      (u : ℝ) + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)) ≤ _
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨t - (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)), ?_⟩, ?_⟩
    · show ((i : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((i : ℕ) : ℝ) + 1
      constructor <;> linarith
    · show t - (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)) + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1)) = t
      ring

/-- The two halves of a window cover it. -/
theorem range_union_range (i : Fin 4) :
    (quarterRight i).range ∪ (quarterLeft (i + 1)).range = (window (i + 1)).carrier := by
  rw [range_quarterRight, range_quarterLeft, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  rfl

/-- The two halves of a window commute. -/
theorem commute_quarters (hA : A.IsConformal) (i : Fin 4) (x : (A.alg (quarter i)).Elements)
    (y : (A.alg (quarter (i + 1))).Elements) :
    Commute (A.map (quarterRight i) x) (A.map (quarterLeft (i + 1)) y) := by
  refine hA.locality _ _ ?_ x y
  rw [range_quarterRight, range_quarterLeft, interior_Icc, interior_Icc]
  exact Set.disjoint_left.2 fun t h h' => (h.2.trans h'.1).false

/-- Representations of the four windows that agree on the arcs between neighbouring points: if those
around `0` and `2` commute, so do those around `1` and `3`. -/
theorem commute_of_opposite (hA : A.IsConformal)
    (ρ : ∀ i : Fin 4, (A.alg (window i)).Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (hn : ∀ i, IsNormalMap fun x => ρ i x)
    (h : ∀ i x, ρ i (A.map (quarterLeft i) x) = ρ (i + 1) (A.map (quarterRight i) x))
    (hc : ∀ x y, Commute (ρ 0 x) (ρ 2 y)) (x : (A.alg (window 1)).Elements)
    (y : (A.alg (window 3)).Elements) : Commute (ρ 1 x) (ρ 3 y) := by
  have hstar : ∀ {i : Fin 4} {J : Interval} (f : Interval.Emb J (window i)),
      ∀ t ∈ range fun z => ρ i (A.map f z), star t ∈ range fun z => ρ i (A.map f z) := by
    rintro i J f _ ⟨z, rfl⟩
    exact ⟨star z, by simp only [A.map_star, StarHomClass.map_star]⟩
  -- what commutes with the two halves of the window around `3` commutes with the window
  have key : ∀ {S : Set (E →L[ℂ] E)}, (∀ t ∈ S, star t ∈ S) →
      (∀ t ∈ S, ∀ u, Commute t (ρ 2 (A.map (quarterLeft 2) u))) →
      (∀ t ∈ S, ∀ u, Commute t (ρ 0 (A.map (quarterRight 3) u))) →
        ∀ w, ∀ t ∈ S, Commute t (ρ 3 w) := fun hS h₂ h₀ =>
    hA.commute_of_pieces (quarterRight 2) (quarterLeft 3) (range_union_range 2) (ρ 3) (hn 3) hS
      (fun u t ht => (h 2 u) ▸ h₂ t ht u) fun u t ht => (h 3 u).symm ▸ h₀ t ht u
  refine (hA.commute_of_pieces (quarterRight 0) (quarterLeft 1) (range_union_range 0) (ρ 1) (hn 1)
    (T := range fun w => ρ 3 w) ?_ ?_ ?_ x _ ⟨y, rfl⟩).symm
  · rintro _ ⟨w, rfl⟩
    exact ⟨star w, StarHomClass.map_star (ρ 3) w⟩
  · rintro z _ ⟨w, rfl⟩
    refine (h 0 z) ▸ (key (hstar (quarterLeft 0)) ?_ ?_ w _ ⟨z, rfl⟩).symm
    · rintro _ ⟨v, rfl⟩ u
      exact hc _ _
    · rintro _ ⟨v, rfl⟩ u
      exact ((commute_quarters hA 3 u v).map (ρ 0)).symm
  · rintro z _ ⟨w, rfl⟩
    refine (h 1 z).symm ▸ (key (hstar (quarterRight 1)) ?_ ?_ w _ ⟨z, rfl⟩).symm
    · rintro _ ⟨v, rfl⟩ u
      exact (commute_quarters hA 1 v u).map (ρ 2)
    · rintro _ ⟨v, rfl⟩ u
      exact (hc _ _).symm

/-- **Two opposite windows give a representation on the circle.** The representations of the other
two windows need only restrict to them. -/
theorem exists_circleRep_of_opposite (hA : A.IsConformal)
    (ρ : ∀ i : Fin 4, (A.alg (window i)).Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (hn : ∀ i, IsNormalMap fun x => ρ i x)
    (h : ∀ i x, ρ i (A.map (quarterLeft i) x) = ρ (i + 1) (A.map (quarterRight i) x))
    (hc : ∀ x y, Commute (ρ 0 x) (ρ 2 y)) :
    ∃ (D : CircleRep A) (U : D.space ≃ₗᵢ[ℂ] E),
      ∀ i x, U.conjStarAlgEquiv (D.act (window i) (window_length i) x) = ρ i x := by
  refine hA.exists_circleRep_of_windows ρ hn (fun i O f g hlo hhi hf hg x => ?_) fun i x y => ?_
  · obtain rfl : O = quarter i := Interval.ext hlo hhi
    rw [A.map_congr (g := quarterLeft i) (fun t => hf t) x,
      A.map_congr (f := g) (g := quarterRight i) (fun t => hg t) x, h]
  · fin_cases i
    · exact hc x y
    · exact commute_of_opposite hA ρ hn h hc x y
    · exact (hc y x).symm
    · exact (commute_of_opposite hA ρ hn h hc y x).symm

end FurtherNotions.ConformalNets
