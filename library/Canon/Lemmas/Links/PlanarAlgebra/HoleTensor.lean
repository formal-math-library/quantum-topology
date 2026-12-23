/-
State sums over tangles with a hole are linear in the tensor at the hole.
-/
import Canon.Lemmas.Links.PlanarAlgebra.StateSum

/-!
# State sums over tangles with a hole

A labelled annular tangle is a tangle with one hole, a box that carries no label. Its state sum is
linear in the tensor that is put into the hole.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {I : Type v} {K : Type w} [DecidableEq I] [CommRing K] [Fintype I]
  {A B C : ∀ k, Holed L k → Matrix (Fin k → I) (Fin k → I) K} {j : ℕ}

omit [Fintype I] in
/-- The tensor of a slice that is not the hole depends only on the tensors of the labels. -/
theorem sliceTensor_congr (h : ∀ (k : ℕ) (l : L k), A k (some l) = B k (some l))
    {g : Slice (Holed L)} (hg : g.hole = []) : sliceTensor A g = sliceTensor B g := by
  rcases g with ⟨i, (_ | _) | ⟨k, _ | l⟩⟩
  · rfl
  · rfl
  · cases hg
  · exact h k l

/-- The state sum of a list of slices without a hole depends only on the tensors of the labels. -/
theorem stateSum_congr (h : ∀ (k : ℕ) (l : L k), A k (some l) = B k (some l))
    {w : List (Slice (Holed L))} (hw : holes w = []) (r r' : List I) :
    stateSum A w r r' = stateSum B w r r' := by
  induction w generalizing r with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    simp only [stateSum, sliceTensor_congr h hw.1, ih hw.2]

/-- The state sum of a tangle with one hole is additive in the tensor at the hole. -/
theorem stateSum_add (hA : ∀ (k : ℕ) (l : L k), A k (some l) = C k (some l))
    (hB : ∀ (k : ℕ) (l : L k), B k (some l) = C k (some l)) (h : C j none = A j none + B j none)
    {w : List (Slice (Holed L))} (hw : holes w = [j]) (r r' : List I) :
    stateSum C w r r' = stateSum A w r r' + stateSum B w r r' := by
  induction w generalizing r with
  | nil => cases hw
  | cons g w ih =>
    rw [holes_cons] at hw
    simp only [stateSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hg : g.hole = []
    · rw [hg, List.nil_append] at hw
      rw [ih hw, sliceTensor_congr hA hg, sliceTensor_congr hB hg]
      split_ifs
      · ring
      · simp
    · rcases g with ⟨i, (_ | _) | ⟨k, _ | l⟩⟩
      · exact absurd rfl hg
      · exact absurd rfl hg
      · obtain ⟨rfl, hw'⟩ := List.cons.inj hw
        have e : sliceTensor C (i, Sum.inr ⟨k, none⟩) x y =
            sliceTensor A (i, Sum.inr ⟨k, none⟩) x y + sliceTensor B (i, Sum.inr ⟨k, none⟩) x y :=
          congrFun (congrFun h x) y
        rw [stateSum_congr hA hw', stateSum_congr hB hw', e]
        split_ifs
        · ring
        · simp
      · exact absurd rfl hg

/-- The state sum of a tangle with one hole is homogeneous in the tensor at the hole. -/
theorem stateSum_smul {c : K} (hA : ∀ (k : ℕ) (l : L k), A k (some l) = C k (some l))
    (h : C j none = c • A j none) {w : List (Slice (Holed L))} (hw : holes w = [j])
    (r r' : List I) : stateSum C w r r' = c * stateSum A w r r' := by
  induction w generalizing r with
  | nil => cases hw
  | cons g w ih =>
    rw [holes_cons] at hw
    simp only [stateSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hg : g.hole = []
    · rw [hg, List.nil_append] at hw
      rw [ih hw, sliceTensor_congr hA hg]
      split_ifs
      · ring
      · simp
    · rcases g with ⟨i, (_ | _) | ⟨k, _ | l⟩⟩
      · exact absurd rfl hg
      · exact absurd rfl hg
      · obtain ⟨rfl, hw'⟩ := List.cons.inj hw
        have e : sliceTensor C (i, Sum.inr ⟨k, none⟩) x y =
            c * sliceTensor A (i, Sum.inr ⟨k, none⟩) x y := congrFun (congrFun h x) y
        rw [stateSum_congr hA hw', e]
        split_ifs
        · ring
        · simp
      · exact absurd rfl hg

end Published.PlanarAlgebra
